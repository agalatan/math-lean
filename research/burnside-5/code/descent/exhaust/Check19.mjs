// Check19.mjs
import assert from "node:assert/strict";
const D="YXXyXYxyxYXyXYxyxxY", v="AbbABabABaaB";
const vb=v.replace(/[Bb]/g,c=>c==="B"?"b":"B");
assert.equal(vb,"ABBAbaBAbaab");
const expanded=[...vb].map(c=>({a:"x",A:"X",b:"Yxy",B:"YXy"})[c]).join("").replaceAll("yY","");
assert.equal(expanded,"X"+D+"xy");assert.equal(D.length,19);
console.log("Length",D.length,"input",D);
