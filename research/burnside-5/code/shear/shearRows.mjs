// codex-8e3d, #150. Row generators and norms adapted from pairedInputs.mjs.
// Even codes are positive, the next odd codes denote inverses.
import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';
export {cm,cj,inv,show,parse,reduce,shift,pow};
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

export function relators(extras,len=3){
  const seen=new Set(),words=[];
  function add(v){
    const w=reduce(v,true);
    if(!w.length)return;
    const k=[w,inv(w)].flatMap(z=>z.map((_,j)=>show([...z.slice(j),...z.slice(0,j)]))).sort()[0];
    if(!seen.has(k)){seen.add(k);words.push(w)}
  }
  for(const z of extras.map(parse))for(let i=0;i<5;i++)add(shift(z,i));
  // Step d=0 includes the literal fifth powers.
  function build(w){
    if(w.length)for(let d=0;d<5;d++)for(let start=0;start<5;start++)
      add([0,1,2,3,4].flatMap(j=>shift(w,start+d*j)));
    if(w.length<len)for(let l=0;l<(w.length?10:2);l++)
      if(w.at(-1)!==(l^1))build([...w,l]);
  }
  build([]);
  return words;
}
function emit(name,limit,sub,extras,len=3){
  const words=relators(extras,len);
  console.log(name,limit,sub.length,...sub,words.length,...words.map(show));
}
const parse=s=>[...s].map(x=>alphabet.indexOf(x));

const pow=(w,k)=>Array(Math.abs(k)).fill(k<0?inv(w):w).flat();
// Shorten using only cancellation and the exponent law. A cyclic change
// is allowed only on a complete relator, never on a substitution input.
function shr(w,cyclic=false){
  w=reduce(w,cyclic);
  while(w.length>2){
    let u=cyclic?w.concat(w):w,k=0;
    for(;k<(cyclic?w.length:w.length-2);k++)if(u[k]==u[k+1]&&u[k+1]==u[k+2])break;
    if(k>=(cyclic?w.length:w.length-2))break;
    const h=inv([u[k],u[k]]);
    w=reduce(cyclic?[...h,...u.slice(k+3,k+w.length)]:[...w.slice(0,k),...h,...w.slice(k+3)],cyclic);
  }
  return w;
}
function row(w,cyclic=false){
 let i=0,out=[];
 for(let c of w)if(c<2)out.push(i*2+c);
 else i=(i+(c==2?4:1))%5;
 assert.equal(i,0);return show(shr(out,cyclic))
}

function orbit(j){
 // Substitution m -> t^k m, n -> (t^k m)^(-j) t, where t=m^j n.
 // Wire letters a,b denote t,m before collection. Output letters
 // a,b,c,d,e denote the successive conjugates of t under m.
 const t=[0],m=[2],rels=[];
 for(const k of [0,1,-1,2,-2]){
   const p=shr([...pow(t,k),...m]),nn=shr([...pow(p,-j),...t]);
   const A=cm(p,cj(pow(p,2),nn)),g=[...pow(nn,-2),...p];
   rels.push(row(cm(A,g),true));
 }
 return rels;
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
console.log('triangle 100 1 b 6 aa bbbbb ababab cA dA eA');
emit('pair',100,['a','b','ec'],[],2);
for(const j of [0,-1])emit('D'+j,60000,['a','b'],orbit(j));
if(process.argv[2]==='--full')
  for(const j of [-2,1,2])emit('D'+j,3500000,['a','b'],orbit(j));
}
