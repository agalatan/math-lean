// CheckWords.mjs
import assert from "node:assert/strict";
import {readFileSync,writeFileSync} from "node:fs";
const inv=w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join("");
function free(w){
 let t=[];
 for(let c of w){
    if(t.length&&(t.at(-1).charCodeAt(0)^c.charCodeAt(0))===32)t.pop();
    else t.push(c);
 }
 return t.join("")
}
const subst=(a,b)=>{let o={a,b,A:inv(a),B:inv(b)};return w=>free([...w].map(c=>o[c]).join(""));};
const check=(w,z)=>assert.equal(free(z.map(q=>q.repeat(5)).join("")),w);
const initial=w=>({w,up:z=>z});
const conj=(r,p)=>free(p+r+inv(p));
function cut(st,i,k,j){
  let {w,up}=st, p=w.slice(0,i), t=w.slice(i)+p,r=t.slice(0,k), f=r.repeat(5);
  assert.equal(t.slice(0,j),f.slice(0,j));
  return {w:free(inv(f.slice(j))+t.slice(j)),up:z=>up([r,...z].map(x=>conj(x,p)))}
}
function normalize(st){
 for(;;){
   let {w,up}=st;
   if(w.length<2)return st;
   if(w[0]===inv(w.at(-1))){st={w:w.slice(1,-1),up:z=>up(z.map(x=>conj(x,w[0])))};continue;}
   let ok=false;
   for(let c of "aAbB"){
     let i=(w+w).indexOf(c.repeat(3));
     if(w.length>=3&&i>=0&&i<w.length){st=cut(st,i,1,3);ok=true;break;}
   }
   if(!ok)return st;
 }
}
function successors(st,equal){
 let {w}=st,n=w.length,h=w+w,l=[];
 for(let k=2;5*k<=2*n;k++)for(let i=0;i<n;i++){
   let j=k;
   while(j<k*5&&j<n&&h[i+j]===h[i+j-k])j++;
   if(j*2>5*k||equal&&j*2===5*k)l.push(normalize(cut(st,i,k,j)));
 }
 return l;
}
const proof=new Map();
for(let row of readFileSync(new URL("./Products.txt",import.meta.url),"utf8").trim().split("\n")){
 const [v,...z]=row.split(" ");check(v,z);
 assert(!proof.has(v));assert(v.length===42||z.length+12<=v.length);
 proof.set(v,z);
}
assert.equal(proof.size,192);
const exceptions=new Set([
 "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",
 "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",
 "aabAABaBBabAbbABababABABaBabAbABabbabABBAB",
 "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
]);
const text=readFileSync("Burnside-Descent.tex","utf8");
const vals=[...exceptions];
for(let w of vals)assert(text.includes(w));
let delta="aBAbbAAbbABabABaaBBaaBAb";
for(let [i,b] of ["Bab","BAb"].entries()){
 let g=subst("a",b)(delta);
 while(g[0]===inv(g.at(-1)))g=g.slice(1,-1);
 assert.equal(g.length,42);
 let ok=false;
 for(let a of "aAbB")for(let d of "aAbB")if(a.toLowerCase()!==d.toLowerCase()){
  let st=subst(a,d)(g);if((st+st).includes(vals[i])||(inv(st)+inv(st)).includes(vals[i]))ok=true;
 }
 assert(ok);
}
for(let [i,z] of ["AABaBBabAbbABababABA","AbbABaabABABaBBabAbA"].entries()){
 const h="b"+z+"B"+inv(subst("a","B")(z));
 assert.equal(z.length,20);
 assert((vals[i+2]+vals[i+2]).includes(h));assert(text.includes(z));
}
console.log("Printed representatives, edge expansions and both extra fixed tests verified.");
const s="AABaBabb",t="aabAbABB",p="AABaBa",u=t+inv(s);
assert.equal(free(inv(u)),free(conj("b",p).repeat(5)+conj("Ba","AA").repeat(5)+"AAAAA"));
assert.equal(t+s+s+t+s,free(u+conj(u,s.repeat(3))+s.repeat(5)));
assert(text.includes(t+s+s+t+s));console.log("Seven-factor example verified.");
