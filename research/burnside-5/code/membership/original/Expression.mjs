// Burnside-Membership/Expression.mjs
import assert from 'node:assert/strict'
const flip=w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('')
function red(w){let z='';for(const c of w)z=z.at(-1)===flip(c)?z.slice(0,-1):z.endsWith(c+c)?z.slice(0,-2)+flip(c+c):z+c;return z}
const by=(w,h)=>red(flip(h)+w+h)
const relation='bDDCdAccddBADABadbaCDcACbaBa'
const Z=red(relation.replace(/[aAbB]/g,''))
const P=[]
let H=''
for(const k of relation.match(/[aAbB]+|[cCdD]+/g)){
 if(/[aAbB]/.test(k))P.push([k,flip(H)])
 else H=red(H+k)
}
const fold=L=>red(L.map(([a,h])=>by(a,h)).join(''))
const twist=(L,z)=>L.map(([a,h])=>[a,red(h+z)])

const H4=by('dd','C'),D1=by('d','c'),D4=by('d','C')
const r=red('d'+flip(H4)),f=red(r+flip(D1))
const comm=(a,b)=>red(flip(a)+by(a,b))
const subst=(w,dict)=>red([...w].map(t=>t<'a'?flip(dict[t.toLowerCase()]):dict[t]).join(''))
const u='a',v='b',s='s',p='Ba',b=red(flip(p)+'Sb'),q=comm(p,u)
const d=by(q,'aaa'),c=by(q,'aa'),w=comm(d,flip(c)),T=by(w,flip(b))
assert.equal(d,'abAB');assert.equal(c,by(d,'A'))
assert.equal(red(p+T+flip(p)),by('b'+w+'B',s))
assert.equal(by(w,s),'SvuVuvUUVuvuVUUs'.replace(/u/gi,t=>t==='u'?'a':'A').replace(/v/gi,t=>t==='v'?'b':'B'))
assert.equal(Z,'DDCdccddCD')
assert.equal(red(fold(P)+Z),red(relation))
// Write P=P1 P2. Since P=Z^{-1}, we have P=P2^Z P1.
const Q=twist(P.slice(1),Z)
assert.equal(Q.at(-1)[1],'')
Q.at(-1)[0]+=P[0][0]
assert.equal(fold(Q),red(by(fold(P.slice(1)),Z)+P[0][0]))
const I=twist(Q,r),K=twist(Q,f)
const R=[...twist(I,'ccc'),...twist(K,'c'),...twist(I,'c'),...twist(K,'cccc')]
const Di=i=>by('d','c'.repeat((i%5+5)%5)),hi=i=>red(Di(i)+Di(i))
const G=i=>red(hi(i-1)+hi(i)+Di(i+1))
const F=i=>by(G(i),flip(Di(i+1)))
assert.equal(by(Z,r),G(0))
assert.equal(by(Z,f),F(0))
const norm=red([4,0,1,2,3].map(hi).join(''))
assert.equal(norm,red(G(0)+D1+G(3)+flip(D4)))
assert.equal(norm,red(G(0)+D1+flip(D4)+F(3)))
// Under norm=1, G0^{-1} F3^{-1} becomes D1 D4^{-1}.
const replace=red(D1+flip(D4))
const D=red(by(replace,'ccc')+by(replace,'c'))
assert.equal(D,'cdCD')
const B=red('D'+p),table={a:u,b:v,c:by(u,s),d:by(v,s)}
assert.equal(subst(comm(by(D,B),flip(by(D,'C'+B))),table),T)
const coords=w=>['a','b','c','d'].map(c=>[...w].filter(z=>z===c).length-[...w].filter(z=>z===flip(c)).length)
const area=(w,a,t)=>{let i=0,m=0;for(const z of w){
 if(z===a)i++;if(z===flip(a))i--;if(z===t)m+=i;if(z===flip(t))m-=i
}return m}
console.log('Exponents and signed areas',coords(relation),area(relation,'a','b'),area(relation,'c','d'))
const secondList=[...twist(I,'cccc'),...twist(K,'cc')]
const secondPure=by(replace,'cccc')
assert.equal(red(D+secondPure),flip(by(D,'C')))
assert.equal(subst(comm(by(D,B),by(secondPure,B)),table),T)
const E=new Set([...R,...secondList].map(e=>e[1]))
assert.equal(Math.max(...Array.from(E,h=>h.length)),10)
assert.equal(E.size,27);assert.equal(R.length,24);assert.equal(secondList.length,12)
console.log('First and second blocks [letter word, right conjugator]',R,secondList)
console.log('Distinct conjugators for both operands',E.size)
const {mul,inv,power,bracket}=await import('./Pair.mjs')
const evalAt=(w,dict)=>mul(...[...w].map(c=>c<'a'?inv(dict[c.toLowerCase()]):dict[c]))
const y=[2],x=[1],yy=power(y,2)
const row={a:x,b:mul(inv(y),x,y),s:mul(inv(yy),x,yy)}
const vT=evalAt(T,row),formal=Object.fromEntries(Object.entries(table).map(([k,z])=>[k,evalAt(z,row)]))
assert.deepEqual(evalAt(fold(R),formal),evalAt(D,formal))
assert.deepEqual(evalAt(fold(secondList),formal),evalAt(secondPure,formal))
assert.deepEqual(evalAt(comm(by(fold(R),B),by(fold(secondList),B)),formal),vT)
assert.deepEqual(evalAt(comm(by(fold(R),B),flip(by(fold(R),'C'+B))),formal),vT)
const second=by(flip(d),'bbAA')
const W=comm('aabbAABB',second)
assert.equal(W,'bbaababABBAABBaaBaBAbbAA')
for(const word of [W,'pxPxxppxppXXpXPPxpXXp'])assert.deepEqual(evalAt(word,{...row,x,p:evalAt(p,row)}),vT)
assert(vT.length)
console.log('Finite image of T',vT)
