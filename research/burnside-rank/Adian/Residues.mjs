// Input comes from Tagged.py --words, preserving the original signed spelling.
import assert from "node:assert/strict";
import {resolve} from "node:path";
import {pathToFileURL} from "node:url";
import {readFileSync} from "node:fs";
const {a,h,one,inv,mul} = await import(pathToFileURL(resolve(process.argv[2],"research/burnside-pentagon/collect.mjs")));
const x = {a,b:h,A:inv(a),B:inv(h)};
const data = JSON.parse(readFileSync(0,'utf8'));
assert.equal(Object.keys(data).length,194);
let count=0;
for(const [name,word] of Object.entries(data)) {
  let v=one;
  for(const c of word) v=mul(v,x[c]);
  if (v.every(k=>k===0)) ++count;
  else console.log(name,v.join(""));
}
console.log("HWW zero residues",count,"of",Object.keys(data).length);
assert.equal(count,194);
