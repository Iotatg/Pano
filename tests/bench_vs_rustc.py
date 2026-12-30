#!/usr/bin/env python3
"""Honest wall-clock benchmark comparing standalone native `bin/pano` vs `rustc`."""

from __future__ import annotations

import os
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PANO = ROOT / "bin" / "pano"
PANO_BUILD = ROOT / "bin" / "pano-build"
FIB_PN = ROOT / "examples" / "fib.pn"

FIB_RS = """fn fib(n: i64) -> i64 {
    if n <= 1 { return n; }
    return fib(n - 1) + fib(n - 2);
}
fn main() {
    let answer: i64 = fib(30);
    println!("{}", answer);
}
"""


def bench(label: str, cmd: list[str], runs: int = 7) -> float:
    times = []
    last = None
    for _ in range(runs):
        t0 = time.perf_counter()
        last = subprocess.run(cmd, capture_output=True, text=True, check=False)
        times.append((time.perf_counter() - t0) * 1000.0)
    times.sort()
    med = times[len(times) // 2]
    print(f"{label:32s} median={med:6.2f} ms  (min={times[0]:5.2f}, max={times[-1]:6.2f})  rc={last.returncode}")
    return med


def main() -> None:
    with tempfile.NamedTemporaryFile("w", suffix=".rs", delete=False) as tf:
        tf.write(FIB_RS)
        rs_path = tf.name
    try:
        t_p_chk = bench("pano check (native)", [str(PANO), "check", str(FIB_PN)], 11)
        t_r_chk = bench("rustc --emit=metadata", ["rustc", "--emit=metadata", "-o", "/tmp/pano_bench_rs.rmeta", rs_path], 7)
        t_p_bld = bench("pano-build (-O0)", [str(PANO_BUILD), str(FIB_PN), "-o", "/tmp/pano_bench_pn"], 7)
        t_r_bld = bench("rustc (-O0)", ["rustc", rs_path, "-o", "/tmp/pano_bench_rs"], 7)
        t_p_rel = bench("pano-build --release (-O3)", [str(PANO_BUILD), str(FIB_PN), "-o", "/tmp/pano_bench_pn_rel", "--release"], 7)
        t_r_rel = bench("rustc -O", ["rustc", "-O", rs_path, "-o", "/tmp/pano_bench_rs_rel"], 7)
        t_p_run = bench("native fib(30) (-O3)", ["/tmp/pano_bench_pn_rel"], 7)
        t_r_run = bench("rustc fib(30) (-O)", ["/tmp/pano_bench_rs_rel"], 7)
        out_p = subprocess.run(["/tmp/pano_bench_pn_rel"], capture_output=True, text=True).stdout.strip()
        out_r = subprocess.run(["/tmp/pano_bench_rs_rel"], capture_output=True, text=True).stdout.strip()
        print(f"\noutputs: pano={out_p} rust={out_r} match={out_p == out_r}")
        print(f"CHECK speedup vs rustc:     {t_r_chk / t_p_chk:.1f}x faster")
        print(f"BUILD (-O0) vs rustc:       {t_r_bld / t_p_bld:.1f}x faster")
        print(f"RELEASE BUILD vs rustc -O:  {t_r_rel / t_p_rel:.2f}x")
        print(f"RUNTIME fib(30) vs rustc:   {t_r_run / t_p_run:.2f}x")
    finally:
        for p in [rs_path, "/tmp/pano_bench_rs.rmeta", "/tmp/pano_bench_pn", "/tmp/pano_bench_rs", "/tmp/pano_bench_pn_rel", "/tmp/pano_bench_rs_rel"]:
            if os.path.exists(p):
                os.unlink(p)


if __name__ == "__main__":
    main()
