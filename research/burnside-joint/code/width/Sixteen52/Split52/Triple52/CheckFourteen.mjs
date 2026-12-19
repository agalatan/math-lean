// CheckFourteen.mjs
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const {roots}=JSON.parse(readFileSync(new URL('./Product-10-15.json',import.meta.url)))
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const comm=(a,b)=>inv(a)+inv(b)+a+b
const d='xYxyXYXy', W=comm(comm(comm('x',d),d),d)
function evalWord(w){
  assert(/^[xXyY]+$/.test(w))
  const v=new Uint8Array(4096);v[1]=1
  for(const c of w){
    const t=Number(c.toLowerCase()==='y')
    if(c===c.toLowerCase()){
      for(let j=2047;j>0;j--)v[2*j+t]=(v[2*j+t]+v[j])%5
    }else{
      for(let j=1;j<=2047;j++)v[2*j+t]=(v[2*j+t]+5-v[j])%5
    }
  }
  return v
}
assert.equal(roots.length,14)
const target=evalWord(W), trial=evalWord(roots.map(r=>r.repeat(5)).join(''))
const mismatch=trial.findIndex((v,i)=>v!==target[i])
assert.equal(mismatch.toString(2).slice(1),'00000000001')
console.log('14 fifth powers match all 2047 coefficients through degree ten modulo 5. First failure at X^10 Y. Product / target',trial[mismatch],target[mismatch])
