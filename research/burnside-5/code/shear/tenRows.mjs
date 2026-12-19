// codex-8e3d, #145. Norm enumeration adapted from pairedInputs.mjs.
// Even codes are positive, the next odd codes denote inverses.
import assert from 'node:assert/strict';
const inv=w=>w.slice().reverse().map(x=>x^1);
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

// Relator and comparison spellings are checked in Ten.lean and TEN.md.
function emit(name,comparison,inner,expected,minLength){
  const seen=new Set(),words=[];
  function add(v){
    const w=reduce(v,true);
    if(!w.length)return;
    const k=[w,inv(w)].flatMap(z=>z.map((_,j)=>show([...z.slice(j),...z.slice(0,j)]))).sort()[0];
    if(!seen.has(k)){seen.add(k);words.push(w)}
  }
  for(let i=0;i<5;i++)add(shift(parse(inner),i));
  // Step d=0 includes the literal fifth powers.
  function build(w){
    if(w.length)for(let d=0;d<5;d++)for(let start=0;start<5;start++)
      add([0,1,2,3,4].flatMap(j=>shift(w,start+d*j)));
    if(w.length<3)for(let l=0;l<(w.length?10:2);l++)
      if(w.at(-1)!==(l^1))build([...w,l]);
  }
  build([]);
  assert.equal(words.length,282);
  console.log(name,15,expected,minLength,words.length,...words.map(show),comparison);
}
const parse=s=>[...s].map(x=>alphabet.indexOf(x));
const swapped='AcDBBCeDB', original='BDEadADAedba';
emit('p','aBcAbC',swapped,129671,6);
emit('cd','ADCacd',original,167505,6);
emit('p2','aBdAbD',swapped,100069,6);
emit('AB','BdCAeCda',swapped,78067,8);
emit('ten','DAedbcaBCE',original,5965,10);
