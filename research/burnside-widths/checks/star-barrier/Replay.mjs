// Replay.mjs
import {readFileSync} from "node:fs"
import assert from 'node:assert/strict';
const inv = w => [...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('');
function reduce(w) {
  const s=[];
  for(const c of w){
    const C=String.fromCharCode(c.charCodeAt(0)^32);
    if(s.at(-1)===C)s.pop();
    else if(s.at(-1)===c&&s.at(-2)===c)s[s.length-1]=s[s.length-2]=C;
    else s.push(c);
  }
  return s.join('');
}
function cyclic(w) {
  let s=reduce(w);
  while (s.length>2 && s.at(-1).toLowerCase()===s[0].toLowerCase()){
    const k=s[1]===s[0]?2:1;
    s=reduce(s.slice(k)+s.slice(0,k));
  }
  return s;
}
const rot=(w,k)=>w.slice(k)+w.slice(0,k);
function canon(w) {
 let s=cyclic(w),z=s;
 for(let t of [s,inv(s)])for(let k=0;k<t.length;k++){let a=rot(t,k);if(a<z)z=a}
 return z;
}
for(let base of ['raw','large','mid'])for(let [n,{u,w}] of (base==='mid'?readFileSync('mid.txt','utf8').trim().split('\n').map((u,i)=>({u,w:'mid'+(i+1)})):JSON.parse(readFileSync('start.json')).slice(0,6)).entries()){
 let lines=readFileSync(base+(n+1),'utf8').trim().split('\n'),l;
 for(let j=0;j<lines.length-1;j+=2){
  let [depth,len,out]=lines[j].split(' '),s=canon(u);
  let steps=lines[j+1].trim().split(' ').slice(1);
  assert.equal(steps.length,+depth);
  for(let t of steps){
    let [i,k,m]=t.slice(1).split(',').map(Number);
    assert(k<=15&&i<s.length&&m<=s.length&&m<=5*k);
    s=rot(s,i);let f=s.slice(0,k).repeat(5);
    assert.equal(s.slice(0,m),f.slice(0,m));
    s=canon(inv(f.slice(m))+s.slice(m))
  }
  assert.equal(s,out);assert.equal(s.length,+len);l=s.length;
 }
 assert.equal(l,(base==='mid'?[84,128,67,50]:[102,104,109,106,42,47])[n]);console.log(w,u.length,l);
}
