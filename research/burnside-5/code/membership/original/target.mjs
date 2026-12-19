// Burnside-Membership/target.mjs
import {roots,tail,h,collect,coords,scalar} from './Central.mjs'
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w){let z='';for(const c of w)z=z.at(-1)===inv(c)?z.slice(0,-1):z+c;return z}
const conj=(a,g)=>reduce(inv(g)+a+g),B=(a,t)=>reduce(inv(a)+conj(a,t)),x='x',y='y',p=B(y,x),q=B(p,x),b=B(p,y),c=conj(q,'xx'),d=conj(q,'xxx'),w=reduce(inv(d)+c+d+inv(c)),T=conj(w,inv(b)),rhs=B(q+q+conj(q,inv(p)+x),conj(q,inv(p).repeat(2)+'X'))
const val=w=>collect([...w].map(c=>({x:1,y:2,X:-1,Y:-2})[c]))
export {inv,reduce,conj,B,x,y,p,q,b,c,d,w,T,rhs,val}
