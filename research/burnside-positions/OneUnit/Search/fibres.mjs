// codex-2f29. Class buckets in the marked finite image. No ordinary-group equality is inferred.
import assert from "node:assert/strict";
import {resolve} from "node:path";
import {pathToFileURL} from "node:url";
const {M:x,N:y,comm,conj,mul,power,key} = await import(pathToFileURL(resolve(process.argv[2],"research/burnside-5/code/shear/alternatingRows.mjs")));
const U=comm(comm(x,y),y), T=conj(U,y);
const groups=new Map();
for(let i=0;i<5;i++) for(let j=0;j<5;j++) for(let k=0;k<5;k++){
  const g=[power(U,i),T,power(U,j),T,power(U,k),T].reduce(mul);
  let group=groups.get(key(g))??[];
  group.push([i,j,k]);
  groups.set(key(g),group);
}
assert.equal(groups.size,25);
for(const a of groups.values()) {
  assert.equal(a.length,5);
  for(const [i,j,k] of a) {
    const d=i-a[0][0];
    assert.equal((k-a[0][2]-d+10)%5,0);
    assert.equal((j-a[0][1]+2*d+15)%5,0);
  }
}
process.stdout.write(JSON.stringify([...groups.values()])+"\n");
