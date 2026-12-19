// codex-8e3d, #141. Derive each input from the two marked equations.
// Even codes are positive, the next odd codes denote inverses.
import assert from 'node:assert/strict';
const inv=w=>w.slice().reverse().map(x=>x^1);
const cm=(a,b)=>[...inv(a),...inv(b),...a,...b];
const cj=(a,b)=>[...inv(b),...a,...b];
const alphabet='aAbBcCdDeE';
const show=w=>w.map(x=>alphabet[x]).join('');
const shift=(w,i)=>w.map(l=>(l+2*i)%10);
function reduce(v,cyclic=false){
  const w=[];
  for(const a of v){
    if(w.length&&w.at(-1)===(a^1))w.pop();
    else w.push(a);
  }
  if(cyclic)while(w.length&&w[0]===(w.at(-1)^1)){w.pop();w.shift()}
  return w;
}

// In the input words, 0 denotes g, 2 denotes n. Push each n to
// the right using n^5=1 and g_i = n^(-i) g n^i.
const n=[2],m=[2,2,0];
const A=(u,v)=>cm(u,cj([...u,...u],v));
const I=(u,v)=>cm(A(u,v),[...inv(v),...inv(v),...u]);
function rewrite(w){
  let j=0;
  const out=[];
  for(const a of w){
    if(a>=2)j=(j+(a===2?4:1))%5;
    else out.push(2*j+a);
  }
  assert.equal(j,0);
  return reduce(out);
}
const forward=rewrite(I(m,n)), second=rewrite(I(inv(m),inv(n)));
const swapped=rewrite(I(inv(n),inv(m)));
const a=[0],left=rewrite(A(m,n)),right=rewrite(cj(A(inv(m),inv(n)),[2,2]));
assert.deepEqual([a,left,right].map(show),['a','ADAedb','acaBCE']);

function emit(name,extra,sub){
  const seen=new Set(),words=[];
  function add(v){
    const w=reduce(v,true);
    if(!w.length)return;
    const k=[w,inv(w)].flatMap(z=>z.map((_,j)=>show([...z.slice(j),...z.slice(0,j)]))).sort()[0];
    if(!seen.has(k)){seen.add(k);words.push(w)}
  }
  for(const z of [forward,extra])for(let i=0;i<5;i++)add(shift(z,i));
  // Step d=0 includes the literal fifth powers.
  function build(w){
    if(w.length)for(let d=0;d<5;d++)for(let start=0;start<5;start++)
      add([0,1,2,3,4].flatMap(j=>shift(w,start+d*j)));
    if(w.length<3)for(let l=0;l<(w.length?10:2);l++)
      if(w.at(-1)!==(l^1))build([...w,l]);
  }
  build([]);
  assert.equal(words.length,287);
  console.log(name,sub.length,...sub.map(show),words.length,...words.map(show));
}
emit('inverse',second,[a,left,right]);
emit('swapped',swapped,[a,left]);
