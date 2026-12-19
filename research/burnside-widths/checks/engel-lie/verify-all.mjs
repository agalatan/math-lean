// verify-all.mjs
// Each check runs in a separate Node process. No dependencies or network access.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import {spawnSync} from "node:child_process";
const checks = [
  "targets.mjs",
  "minimal/axes.mjs",
  "rewriting/verify-kernel.mjs",
  "rewriting/verify-index.mjs",
  "rewriting/verify-orbit.mjs",
  "graded.mjs",
  "engelpairs/verify-engel.mjs",
  "engelpairs/verify-engel.mjs --adjacent",
  "engelpairs/verify-four.mjs",
  "recent/engel-check.mjs",
  "recent/engel12-check.mjs",
  "recent/engel11-check.mjs",
  "lie/check.mjs",
  "primitive/burau.mjs",
  "functional/levels.mjs",
  "primitive/spectra.mjs",
];
console.log("Node",process.version);
for (const check of checks) {
  console.log("\n# node "+check);
  const result = spawnSync(process.execPath,check.split(" "), {
    cwd:new URL(".",import.meta.url), stdio:check==="targets.mjs" ? ["ignore","pipe","inherit"] : "inherit"
  });
  if (check==="targets.mjs") {
    assert.equal(result.stdout.toString(),readFileSync(new URL("./targets.json",import.meta.url),"utf8"));
    console.log("The 16 generated words agree with targets.json.");
  }
  if (result.error) throw result.error;
  if (result.status !== 0) process.exit(result.status ?? 1);
}
console.log("\nCompleted all "+checks.length+" verification runs.");
