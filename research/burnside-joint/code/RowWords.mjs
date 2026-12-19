// research/burnside-joint/code/RowWords.mjs
import assert from 'node:assert/strict'
const flip=w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('')
function red(w){let z='';for(const c of w)z=z.at(-1)===flip(c)?z.slice(0,-1):z.endsWith(c+c)?z.slice(0,-2)+flip(c+c):z+c;return z}
const by=(w,h)=>red(flip(h)+w+h)
const relation='bDDCdAccddBADABadbaCDcACbaBa'
const com=(a,b)=>red(flip(a)+by(a,b))
const subst=(w,dict)=>red([...w].map(t=>t<'a'?flip(dict[t.toLowerCase()]):dict[t]).join(''))
const u='a',v='b',s='s',p='Ba',b=red(flip(p)+'Sb'),q=com(p,u)
const d=by(q,'aaa'),c=by(q,'aa'),w=com(d,flip(c)),T=by(w,flip(b))
const U='abcde',S='fghij',arr=[0,1,2,3,4],pw=(c,n)=>red(c.repeat((n%5+5)%5))
const warp=(r,i=0)=>{let l=i,z='';for(const a of r){
 let c=a.toLowerCase()
 if(c==='b')l=(l+(a==='b'?4:1))%5
 else {let row=c==='a'?U:S;z+=a===c?row[l]:flip(row[l])}
} assert.equal(l,i);return red(z)}
const R=warp(subst(relation,{a:u,b:v,c:by(u,s),d:by(v,s)})),W=warp(w)
assert.equal(R,'JBfAFaaiEJfAbGfeJEafAFAfea')
assert.equal(red(R.replace(/[f-j]/gi,'')),'BaEAbAea')
const second=red(R.replace(/[a-e]/gi,''))
assert.equal([...second].map(c=>String.fromCharCode(c.charCodeAt(0)-5)).join(''),'EdEaBaEa')
assert.equal(W,'eaEEaeAA')
const D=by(v,s),h=by(red(flip(D)+v),flip(s))
assert.equal(warp(h),"gF")
console.log({mixed:R,target:com(W,warp(h))})
for(const r of [1,2,3,4])for(const t of [1,2,3,4]){
  const m=-t,k=r+m
  const a=arr.map(j=>by(pw(u,m),pw(v,k*j))+pw(v,m)+pw(s,m-k)).join('')
  const z=arr.map(j=>pw(U[r*j%5],-t)+pw(S[t*(j+1)%5],-r)).join('')
  assert.equal(warp(a),z)
}
console.log('All sixteen diagonal rewrites verified.')
