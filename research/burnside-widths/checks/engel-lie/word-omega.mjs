// single/word.mjs
// Each word function receives exactly two elements. mul is binary.
export function words(mul, inv) {
  const product=(...args)=>args.reduce((a,b)=>mul(a,b));
  const sq=u=>mul(u,u);
  const conj=(u,h)=>product(inv(h),u,h);
  const comm=(u,h)=>mul(inv(u),conj(u,h));
  const rho=f=>(x,y)=>f(sq(x),y);
  const sigma=f=>(x,y)=>f(x,sq(y));
  const j=f=>(x,y)=>f(inv(x),y);
  const i=f=>(x,y)=>f(x,inv(y));
  const r=f=>(x,y)=>f(conj(x,y),inv(y));
  const s=f=>(x,y)=>f(y,x);
  const p=h=>f=>(x,y)=>{
    const u=f(x,y), v=h(f)(x,y);
    return mul(sq(mul(u,inv(v))),u);
  };
  const Pi=f=>p(sigma)(p(i)(p(rho)(p(j)(f))));
  const T=(x,y)=>{const c=comm(x,y);return comm(c,conj(c,x))};
  const Ac=(x,y)=>comm(T(x,y),comm(x,y));
  function A1(x,y){
    const c=comm(x,y), q=mul(c,conj(c,x)), t=T(x,y);
    const a0=conj(comm(t,q),inv(x));
    const k=conj(product(inv(q),inv(t),inv(q)),inv(x));
    const w=mul(sq(inv(a0)),k);
    return conj(a0,inv(sq(w))); // w^3 = w^-2
  }
  const star=(x,y)=>mul(A1(x,y),inv(r(A1)(x,y)));
  const H=(x,y)=>comm(star(x,y),y);
  const U=(x,y)=>conj(p(r)(H)(x,y),sq(y));
  const z=p(i)((x,y)=>conj(U(x,y),sq(y)));
  const b=(x,y)=>mul(z(x,y),inv(sq(s(z)(x,y))));
  const L=p(j)((x,y)=>conj(b(x,y),sq(x)));
  function Q(x,y){
    const l=L(x,y);
    return product(conj(l,sq(x)),inv(l),conj(inv(l),inv(x)));
  }
  const M=(x,y)=>conj(comm(Q(x,y),y),x);
  const d=(x,y)=>conj(M(x,y),sq(conj(y,x)));
  const D0=p(j)(d);
  const U1=sigma(D0), V1=p(rho)(D0);
  const F=Pi((x,y)=>product(conj(comm(T(x,y),x),sq(y)),inv(Ac(x,y)),s(Ac)(x,y)));
  const X=(x,y)=>product(rho(L)(x,y),inv(p(sigma)(L)(x,y)),F(x,y));
  const Y=(x,y)=>{const u=U1(x,y);return product(u,V1(x,y),u)};
  const Z=(x,y)=>mul(inv(M(x,y)),j(M)(x,y));
  const omega=(x,y)=>product(X(x,y),Y(x,y),Z(x,y));
  return {T,Ac,A1,star,H,U,z,b,L,Q,M,d,D0,U1,V1,F,X,Y,Z,omega,rho,sigma,j,i};
}
