#!/usr/bin/env node
// Regenerates compiler/web_runtime.pn from runtime/pano_web.js (pure build step).
const fs = require("fs");
const path = require("path");
const root = path.resolve(__dirname, "..");
const src = fs.readFileSync(path.join(root, "runtime", "pano_web.js"), "utf8");
function esc(s) {
  return s.replace(/\\/g, "\\\\").replace(/"/g, '\\"').replace(/\r/g, "\\r").replace(/\t/g, "\\t").replace(/\n/g, "\\n");
}
const lines = src.split("\n");
const chunks = [];
let cur = "";
for (let i = 0; i < lines.length; i++) {
  const piece = esc(lines[i]) + (i < lines.length - 1 ? "\\n" : "");
  if (cur.length + piece.length > 3600 && cur.length > 0) {
    chunks.push(cur);
    cur = piece;
  } else {
    cur += piece;
  }
}
if (cur.length > 0) chunks.push(cur);
let out = "// compiler/web_runtime.pn — Auto-generated from runtime/pano_web.js by tools/embed_web_runtime.js.\n// Do not edit by hand; run `node tools/embed_web_runtime.js` after changing the JS runtime.\n\nexport fn web_runtime_js() -> string {\n    var s = \"\"\n";
for (const c of chunks) out += '    s = s + "' + c + '"\n';
out += "    return s\n}\n";
fs.writeFileSync(path.join(root, "compiler", "web_runtime.pn"), out);
console.log("wrote compiler/web_runtime.pn (" + out.length + " bytes, " + chunks.length + " chunks)");
