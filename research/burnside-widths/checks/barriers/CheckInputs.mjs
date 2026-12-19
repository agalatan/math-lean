// CheckInputs.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
const file=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const hww=JSON.parse(file("HWW.json"));
assert.deepEqual([...file("tab.h").matchAll(/T\[(\d+)\]\[(\d+)\]=\{([0-9,]+)\};/g)].map(([,j,i,w])=>[[+j,+i],JSON.parse("["+w+"]")]),hww);
for(const source of ["Length.cpp","Radius.cpp"]){
 const data=file(source);
 const word=data.match(/rawtarget="([xyXY]+)"/)[1];
 assert.equal(word.length,100);
 assert(file("Adjusted.lean").includes('"'+word+'"'));
 const roots=data.match(/relstring="([xyXY ]+)"/)[1];
 assert.equal(roots.split(" ").length,31);
 assert(file("Cover.mjs").includes('"'+roots+'"'));
}
console.log("Table, 31 roots and 100 letters agree");
