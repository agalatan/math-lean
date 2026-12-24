// codex-8e3d, #803. Direct simultaneous replay using AdjacentNorms.mjs conventions.
import { readFileSync } from 'node:fs'
import {execFileSync} from "node:child_process"
import {fileURLToPath} from "node:url"
// Exact six-character reflected-wreath tests using the marked HWW collector.
import assert from 'node:assert/strict';
import {a,h,inv,mul,pow,one,first,bracket} from '../../../burnside-pentagon/collect.mjs';

const mod=n=>(n%5+5)%5;
const t=[a,h,inv(h),inv(a),one], I=Array(5).fill(one);
const E=[I,0], X=[t,0], Y=[I,4];
function mm(...gs){
  let [v,d]=E;
  for(const [w,e] of gs){
    v=v.map((u,i)=>mul(u,w[mod(i+d)]));
    d=mod(d+e);
  }
  return [v,d];
}
const pp=(g,n)=>mm(...Array(n).fill(g));
const iv=g=>pp(g,24); // the whole wreath product has exponent dividing 25
const J=([v,d])=>[v.map((_,i)=>v[mod(3-i)]),mod(-d)];

const pairs=Array.from({length:5},(_,r)=>[mm(pp(Y,r),X,pp(Y,r)),Y]);
pairs.push([Y,X]);
const marks=pairs.map(([b,a])=>({a,b,A:iv(a),B:iv(b)}));
const proj=(w,m)=>mm(...[...w].map(c=>m[c]))
const target='AbabAbaBABBabbAbaBBABBaBAbaBBAbbaBBAbbaBABaBBAbbaBBAbbabbAbabABBaBBAbbaBBAbaBABBaBBABBaB'
let neg=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
let br=(x,y)=>neg(x)+neg(y)+x+y
const C=br(br(br('b','a'),'b'),br(br('b','a'),'a'))


const data=JSON.parse(readFileSync(new URL('./norm68.json',import.meta.url)))
const output=execFileSync("python3",[fileURLToPath(new URL("./norm68.py",import.meta.url)),"--inputs"],{encoding:"utf8"})
const {pre,left}=JSON.parse(output.trim().split("\n").at(-1))
const at=(x,y)=>mul(inv(mul(y,x)),x,y)
const pt=(v,w,f)=>v.map((x,i)=>f(x,w[i]))
const times=(v,w)=>pt(v,w,(x,y)=>mul(x,y))
function combine(xs,indices,start=I){
  let ans=start
  for(const [j,n] of indices){
    assert(Number.isInteger(n) && Math.abs(n)<=2)
    if(!n)continue
    const row=n<0?xs[j].map(inv):xs[j]
    ans=times(ans,row)
    if(Math.abs(n)===2)ans=times(ans,row)
  }
  return ans
}

const Z=[[a,h,one,one,one],0]
const other=[]
for(let u=0;u<5;u++){
  const shift=[[pow(mul(a,h),u),one,one,one,one],4]
  for(let r=0;r<5;r++) other.push([mm(pp(shift,r),Z,pp(shift,r)),shift])
  other.push([shift,Z])
}
const plain=other.map(([b,a])=>({a,b,A:iv(a),B:iv(b)}))

for(const [k,m] of marks.concat(plain).entries()){
  if(k<6){
    assert.deepEqual(J(m.a),m.A)
    assert.deepEqual(J(m.b),m.B)
  }
  const base=w=>{
    const [v,s]=proj(w,m)
    assert.equal(s,0)
    return v
  }
  const conj=g=>base(g+C+neg(g))
  const low=data.low.map(conj)
  const high=data.high.map(([g,d])=>{
    const coeff=[...d].map((c,i)=>[i,[0,1,2,-2,-1][c]])
    return combine(low,coeff,conj(g))
  })
  const blocks=low.concat(high)
  const goal=base(target)
  const fifths=ws=>ws.reduce((x,r)=>times(x,pp(proj(r,m),5)[0]),I)
  let result=fifths(pre)
  if(k<6)assert.deepEqual(result,I)
  for(let i=0;i<left.length;i++){
    const p=fifths(left[i])
    const q=combine(blocks,data.right[i])
    result=times(result,pt(p,q,at))
  }
  if(k>=6){
    const err=times(result.map(inv),goal)
    assert(err.every(x=>first(x)<0||first(x)>=9))
    const rows=err.map(x=>''+x[9]+x[10])
    assert(new Set(rows).size>1)
    if(k===6)assert.deepEqual(rows,["14","23","23","14","23"])
    console.log("plain", (k-6)%6, "tilt", Math.floor((k-6)/6), "layer five",rows.join(" "))
    continue
  }
  assert.deepEqual(result,goal)
  const pivots=goal.map(first)
  assert(pivots.includes(-1)&&pivots.some(i=>i>0))
  if(k===0)assert.deepEqual(pivots,[19,-1,19,-1,-1])
  if(k>0){
    const support=goal.filter(x=>first(x)!==-1)
    assert.equal(support.length,1)
    assert(first(support[0])>=11)
    const [u,v,w,z]=support[0].slice(11,15)
    assert.equal(mod(u*z-v*w),3)
  }
  console.log("marking",k,"matched",pivots.join(" "))
}

// Successive graded brackets by the two generators up to weight six.
const starts=[0,1,3,4,6,9,11,15]
for(let k=1;k<=5;k++){
  const i=starts[k], j=starts[k+1], l=starts[k+2]
  for(let n=1;n<5**(j-i);n++){
    const c=one.slice()
    for(let d=i;d<j;d++)c[d]=Math.floor(n/5**(d-i))%5
    const row=[a,h].map(g=>bracket(c,g))
    assert(row.every(u=>first(u)<0||first(u)>=j))
    if(k<5) assert(row.some(u=>first(u)>=j&&first(u)<l))
    else{
      assert.deepEqual([...row[0].slice(j,l)],[c[9],0,c[10],0])
      assert.deepEqual([...row[1].slice(j,l)],[0,c[9],0,c[10]])
    }
  }
}
