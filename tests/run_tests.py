#!/usr/bin/env python3
"""Test suite for the standalone self-hosted Pano repository."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PANO = ROOT / "bin" / "pano"
PANO_BUILD = ROOT / "bin" / "pano-build"
BOOTSTRAP = Path("/data/workspace/Bun/pano/bin/pano")

BANNED_WORDS = re.compile(
    r"\b(sangarh|nirmal|prabodh|raksha|samanvay|palan|nyaya|sutra|pramana|"
    r"antar|setu|pakka|seema|kadam|baki|tulna|yantra|parichay|chalao|chhupa|"
    r"sv_[a-z]+|pl_[a-z]+|bun)\b",
    re.IGNORECASE,
)


def run(cmd: list[str], cwd: Path = ROOT) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, check=False)


def main() -> int:
    assert PANO.exists(), "bin/pano missing — run make build"
    failures = 0

    def check(name: str, ok: bool, detail: str = "") -> None:
        nonlocal failures
        if ok:
            print(f"PASS  {name}")
        else:
            failures += 1
            print(f"FAIL  {name}: {detail}")

    # 1. Self-check every compiler/*.pn module using native bin/pano
    comp_files = sorted((ROOT / "compiler").glob("*.pn"))
    for f in comp_files:
        r = run([str(PANO), "check", str(f)])
        check(f"self-check {f.name}", r.returncode == 0, r.stdout + r.stderr)

    # 2. Error battery (pre-compile catching)
    r = run([str(PANO), "check", str(ROOT / "examples" / "errors_demo.pn"), "--json"])
    data = json.loads(r.stdout) if r.stdout.strip().startswith("{") else {}
    codes = {d["code"] for d in data.get("diagnostics", [])}
    wanted = {"E301", "E303", "E304", "E305", "E306", "E307", "E308", "E309"}
    check("pre-compile error battery", r.returncode == 1 and wanted <= codes, f"codes={sorted(codes)}")

    # 3. Warnings + --strict
    with tempfile.NamedTemporaryFile("w", suffix=".pn", delete=False) as tf:
        tf.write("fn f() -> int {\n    let unused = 1\n    return 5\n    let dead = 2\n}\nprint(f())\n")
        wpath = tf.name
    try:
        rw = run([str(PANO), "check", wpath])
        rs = run([str(PANO), "check", wpath, "--strict"])
        check("warnings + --strict", rw.returncode == 0 and rs.returncode == 1 and "W401" in rw.stdout and "W402" in rw.stdout)
    finally:
        os.unlink(wpath)

    # 4. pano run hello.pn and fib(20)
    rh = run([str(PANO), "run", str(ROOT / "examples" / "hello.pn")])
    check("pano run hello.pn", rh.returncode == 0 and rh.stdout.strip() == "Hello, Pano!", rh.stdout + rh.stderr)

    with tempfile.NamedTemporaryFile("w", suffix=".pn", delete=False) as tf:
        tf.write("fn fib(n: int) -> int {\n  if n <= 1 { return n }\n  return fib(n - 1) + fib(n - 2)\n}\nprint(fib(20))\n")
        fpath = tf.name
    try:
        rf = run([str(PANO), "run", fpath])
        check("pano run fib(20)", rf.returncode == 0 and rf.stdout.strip() == "6765", rf.stdout + rf.stderr)
        if shutil.which("gcc"):
            out_bin = fpath[:-3]
            rb = run([str(PANO_BUILD), fpath, "-o", out_bin])
            rexe = run([out_bin]) if rb.returncode == 0 else rb
            check("pano-build native fib(20)", rb.returncode == 0 and rexe.stdout.strip() == "6765", rexe.stdout + rexe.stderr)
            if os.path.exists(out_bin):
                os.unlink(out_bin)
    finally:
        os.unlink(fpath)

    # 5. fmt idempotence
    rfmt = run([str(PANO), "fmt", str(ROOT / "examples" / "hello.pn")])
    check("pano fmt", rfmt.returncode == 0 and "Hello" in rfmt.stdout, rfmt.stderr)

    # 5b. native_demo.pn (header-free typed C11: strings, bools, floats, arrays, range loops)
    if shutil.which("gcc"):
        nd_bin = "/tmp/pano_native_demo_test"
        rb = run([str(PANO_BUILD), str(ROOT / "examples" / "native_demo.pn"), "-o", nd_bin])
        rn = run([nd_bin]) if rb.returncode == 0 else rb
        check(
            "pano-build native_demo.pn",
            rb.returncode == 0
            and "Hello, Pano!" in rn.stdout
            and "equal true" in rn.stdout
            and "sum_100 5050" in rn.stdout
            and "arr_sum 60" in rn.stdout,
            rn.stdout + rn.stderr,
        )
        if os.path.exists(nd_bin):
            os.unlink(nd_bin)

    # 5c. Batch check all compiler/*.pn files in one single native process
    comp_strs = [str(f) for f in comp_files]
    rbatch = run([str(PANO), "check", "--batch", *comp_strs])
    check("batch check compiler/*.pn", rbatch.returncode == 0 and "0 error(s), 0 warning(s)" in rbatch.stdout, rbatch.stdout + rbatch.stderr)

    # 6. pure-Pano stdlib test suite (tests/test_all.pn) + demos
    if BOOTSTRAP.exists():
        rall = run([str(BOOTSTRAP), "run", str(ROOT / "tests" / "test_all.pn")])
        check("tests/test_all.pn (pure Pano)", rall.returncode == 0 and "0 failed" in rall.stdout, rall.stdout + rall.stderr)
        rstd = run([str(BOOTSTRAP), "run", str(ROOT / "examples" / "std_demo.pn")])
        check("examples/std_demo.pn", rstd.returncode == 0 and "contract_ok=true" in rstd.stdout and "cb_allow=false" in rstd.stdout, rstd.stdout + rstd.stderr)
        ros = run([str(BOOTSTRAP), "run", str(ROOT / "examples" / "os_demo.pn")])
        check("examples/os_demo.pn", ros.returncode == 0 and "PanoOS 1.0" in ros.stdout and "u32=305419896" in ros.stdout, ros.stdout + ros.stderr)

    # 7. Pure-English naming audit across all tracked source/doc files
    bad_hits = []
    for p in ROOT.rglob("*"):
        if not p.is_file() or ".git" in p.parts or p.name == "pano" or p.name == "run_tests.py":
            continue
        if p.suffix not in {".pn", ".md", ".py", ".sh"} and p.name != "Makefile":
            continue
        text = p.read_text(encoding="utf-8", errors="ignore")
        # Ignore the host path of the legacy bootstrap repository in Makefile.
        text = text.replace("/data/workspace/Bun/", "/bootstrap/")
        for m in BANNED_WORDS.finditer(text):
            bad_hits.append(f"{p.relative_to(ROOT)}: {m.group(0)}")
            break
    check("English-only naming audit", len(bad_hits) == 0, "; ".join(bad_hits[:10]))

    print(f"\nTOTAL: {failures} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
