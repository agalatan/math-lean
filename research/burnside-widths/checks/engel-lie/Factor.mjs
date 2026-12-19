// Factor.mjs
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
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
const translate=(w,x,y)=>subst(x,y)(w);
function solve(word){
 let s=normalize(initial(free(word)));
 for(;;){
   if(!s.w)return s.up([]);
   let moves=successors(s,false);if(moves.length===0)break;
   s=moves.sort((p,q)=>p.w.length-q.w.length)[0];
 }
 const w=s.w;
 for(let a of "aAbB")for(let b of "aAbB"){
  if(a.toLowerCase()===b.toLowerCase())continue;
  const trans=subst(a,b), inverse="aAbB".split("").map(t=>[trans(t),t]);
  const rev=subst(inverse.find(t=>t[0]==="a")[1],inverse.find(t=>t[0]==="b")[1]);
  for(let i=0;i<w.length;i++){
    const p=w.slice(0,i),t=trans(w.slice(i)+p);
    for(let backwards of [false,true]){
      const r=backwards?inv(t):t;
      if(exceptions.has(r))return {unresolved:r};
      let list=proof.get(r);
      if(!list)continue;
      if(backwards)list=list.map(inv).reverse();
      return s.up(list.map(v=>conj(rev(v),p)));
    }
  }
 }
 return null;
}
function verify(w){
 let roots=solve(w);
 if(Array.isArray(roots)){
   check(free(w),roots);
   if(w.length<=41&&w.length>=5)assert(roots.length<=w.length-4);
 }
 return roots;
}
if(process.argv[2]==="--test"){
 let hits=0,miss=0;
 for(let row of readFileSync("true34","utf8").trim().split("\n")){
   const w=row.split(" ")[1];
   const r=verify(w);
   if(Array.isArray(r))hits++;
   else{assert(exceptions.has(w)&&r.unresolved===w);miss++;}
   for(let z of [w.slice(3)+w.slice(0,3),inv(w),translate(w,"B","a")])
     assert.equal(Array.isArray(verify(z)),Array.isArray(r));
 }
 assert.equal(hits,192);assert.equal(miss,4);
 for(let w of ["","aA","a".repeat(5),"ab".repeat(5),"abA".repeat(5),"aabAB".repeat(5)+"bab".repeat(5)])assert(Array.isArray(verify(w)));
 assert.equal(verify("a"),null);
 console.log({hits,miss});
}else{
 let w=process.argv[2]??"";
 if(!/^[aAbB]*$/.test(w)||w.length>42)throw Error("Use at most 42 letters in a,A,b,B");
 let r=verify(w);
 console.log(JSON.stringify(Array.isArray(r)?{word:w,count:r.length,roots:r}:
   r??{word:w,nonidentityInRestrictedGroup:true},null,2));
}
