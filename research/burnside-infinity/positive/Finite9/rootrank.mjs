import assert from 'node:assert/strict'
import {coords,h} from '../../../burnside-joint/code/Central.mjs'
const u='bbbaabbbababbbaabbbababbaaabbababb'
const v='ababbaaabbababbbaabbbababbbaa'
const asXY = w => w.replaceAll('a','x').replaceAll('b','y')
const inverse = w => [...w].reverse().join('').toUpperCase()
const defect = asXY(u) + inverse(asXY(v))
const target = Array.from(coords(defect)).map(Number)
let rows=[];
for(let n=1;n<=9;n++){
 for(let i=0;i<2**n;i++){
  const w=[...i.toString(2).padStart(n,'0')].map(x=>'xy'[Number(x)]).join('');
  if(![...w].every((_,j)=>j===0||w<(w.slice(j)+w.slice(0,j))))continue;
  const v=Array.from(coords(w.repeat(5))).map(Number);
  for(let l=0;l<v.length;l++)if(v[l]){
   if(!rows[l]){const k=[0,1,3,2,4][v[l]];rows[l]=[w,v.map(x=>x*k%5)];break}
   const k=5-v[l];rows[l][1].forEach((x,j)=>v[j]=(v[j]+k*x)%5)
  }
 }
 let z=target.slice()
 for(let j=0;j<33;j++)if(rows[j]&&z[j]){
    const k=5-z[j];rows[j][1].forEach((x,l)=>z[l]=(z[l]+k*x)%5)
 }
 assert.equal(rows.filter(Boolean).length,[0,2,3,5,8,11,15,21,27,33][n])
 console.log('length',n,'rank',rows.filter(Boolean).length,'central residual',z.join(''))
 if(rows.filter(Boolean).length===33){console.log(rows.map(r=>r[0]));break}
}

// A bound for the sizes of quotients of class at least six.
// The position in the lower central series follows from the one-letter rules.
const wt=[0,1,1]
for(let j=2;j<=34;j++)for(let i=1;i<j;i++)if(h[i][j].length===1){
 let t=h[i][j][0]
 wt[t]=Math.max(wt[t]||0,wt[i]+wt[j])
}
assert.deepEqual(wt,[0,1,1,2,3,3,4,4,4,5,5,6,6,6,6,7,7,7,7,8,8,8,8,9,9,9,9,9,9,10,10,10,11,11,12])
for(let j=2;j<=34;j++)for(let i=1;i<j;i++)
 for(const v of h[i][j])assert(wt[v]>=wt[i]+wt[j])
for(let j=4;j<=8;j++)for(let i=1;i<=2;i++){
 let row=h[i][j].filter(k=>wt[k]===wt[j]+1)
 assert.deepEqual(row,[[[6],[7]],[[7],[8]],[[],[9,9,9]],[[9],[10,10]],[[10],[]]][j-4][i-1])
}
console.log('Lower central layers, weights and induced brackets verified')
