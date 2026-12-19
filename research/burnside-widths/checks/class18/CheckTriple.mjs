// CheckTriple.mjs
// Each pair consists of the conjugating letter and the short root.
import assert from "node:assert/strict";
const pairs=[["y","X"],["x","Y"],["y","Xy"],["y","XY"],["y","XXy"],["y","XXY"]];
const V=pairs.map(([h,s])=>{
 const l={x:0,y:0};
 for(const a of s)l[a.toLowerCase()]+=a===a.toLowerCase()?1:-1;
 const val=u=>[...u].reduce((r,a)=>r*l[a],1);
 return w=>Number(w[0]===h)*val(w.slice(1))-Number(w.at(-1)===h)*val(w.slice(0,-1));
});
const triples=[];
for(let i=0;i<6;i++)for(let j=0;j<6;j++)for(let k=0;k<j;k++)triples.push([i,j,k]);
const mod=x=>((x%5)+5)%5;
const rows=[],witness=[];
function add(w){
 const terms=[];
 for(const a of [2,6])for(const b of [2,6])if([2,6].includes(w.length-a-b)){
  const q=[w.slice(0,a),w.slice(a,a+b),w.slice(a+b)];
  terms.push(q.map(u=>V.map(f=>f(u))));
 }
 const row=triples.map(([i,j,k])=>mod(terms.reduce((s,[x,y,z])=>
  s+x[i]*(y[j]*z[k]-y[k]*z[j])-(x[j]*y[k]-x[k]*y[j])*z[i],0)));
 for(let j=0;j<row.length;j++){
  const m=row[j];if(!m)continue;
  if(!rows[j]){
   rows[j]=row.map(v=>mod(v*[0,1,3,2,4][m]));witness.push(w);return;
  }
  for(let k=j;k<row.length;k++)row[k]=mod(row[k]-m*rows[j][k]);
 }
}
const parts=["yx","yxxxxx","yyxxxx","yyyxxx","yyyyxx","yyyyyx"];
for(const d of [6,10,14,18]){
 for(const a of parts)for(const b of parts)for(const c of parts){
  if(a.length+b.length+c.length===d)add(a+b+c);
 }
 console.log("through degree",d,"rank",witness.length);
}
assert.equal(witness.length,70);
