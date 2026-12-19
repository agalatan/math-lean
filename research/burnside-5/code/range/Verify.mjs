// Burnside-Range/Verify.mjs
// Rebuild the cases directly from the definition, then force all 440 coset scans.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'

const equal=assert.deepEqual
const units=[1,2,3,4], inv=w=>[...w].reverse().map(x=>5-Number(x)).join('')
const orient=w=>w<inv(w)?w:inv(w)
const scale=(w,a,b)=>[...w].map((x,i)=>Number(x)*(i%2===0?a:b)%5).join('')
const pairs=units.flatMap(a=>units.map(b=>[a,b]))
const norm=ws=>pairs.map(([a,b])=>ws.map(w=>orient(scale(w,a,b))).sort().join(':')).sort()[0]
function all(n) {
  return n?all(n-1).flatMap(w=>units.map(u=>w+u)):['']
}
const canonical=n=>[...new Set(all(n).map(w=>norm([w])))].sort()
const three=canonical(3),five=canonical(5)
equal([three.length,five.length],[3,36])
const retained='11223 11224 11233 11234 11321 11322 11332'.split(' ')
const viaChange='11122'
// P'=P^-1, C'=C P^2. Then C=C' P'^2 and P=P'^4.
// Equivalently replace old C by C' P'^2 and old P by P'^4.
// C P C P² C² -> C' P' C'² P'² C' P'². The final P'² can be stripped.
const mod=n=>(n%5+5)%5
function prod(...vs) {
  const out=[]
  for(const v of vs)for(const x of v){
    if(out.length&&Math.sign(out.at(-1))===Math.sign(x)){
      const k=mod(Math.abs(out.pop())+Math.abs(x))
      if(k)out.push(Math.sign(x)*k)
    }else out.push(x)
  }
  return out
}
const digits=v=>v.map(Math.abs).join('')
equal(prod([1,-2],[-4],[1,-2],[-3],[1,-2],[1,-2]),[1,-1,2,-2,1,-2])
const singles=[...three,...five.filter(w=>!retained.includes(w)&&w!==viaChange)]
equal(singles.length,31)
assert(singles.includes('11221'))
const exceptions=[...new Set(all(5).filter(w=>retained.includes(norm([w]))).map(orient))]
equal(exceptions.length,112)
const joint=new Set()
for(const [i,w] of exceptions.entries())for(const z of exceptions.slice(0,i))joint.add(norm([w,z]))
equal(joint.size,399)
const cases=[...singles,...joint].sort()
equal(new Set(cases).size,430)

// Explicit row representatives in the alternating C,P alphabet, positive=C.
const rows=[0,1,2,3].flatMap(n=>all(n)).map(w=>[...w].map((x,i)=>Number(x)*(i%2?-1:1)))
equal(rows.length,85)
const counts=new Map()
for(const [i,u] of rows.entries())for(const v of rows.slice(0,i)){
  const w=prod(u,[...v].reverse().map(x=>Math.sign(x)*(5-Math.abs(x))))
  while(w[0]<0)w.shift()
  while(w.at(-1)<0)w.pop()
  assert([1,3,5].includes(w.length))
  const k=orient(digits(w))
  counts.set(k,(counts.get(k)??0)+1)
}
for(const v of exceptions)equal(counts.get(v),5)
equal([...counts.values()].reduce((a,b)=>a+b),3570)
console.log('85 probes. Each of the 112 potential inverse pairs accounts for 5 of the 3570 comparisons.')
console.log('Single scans',singles.length,'Simultaneous scans',joint.size)
// Page 11. The parent comparisons must all be covered by single scans.
const hit=w=>assert(singles.includes(norm([w])),w)
hit('41244')
for(const sign of [1,-1])for(let d=0;d<5;d++){
  const i=mod(sign)
  const w=prod([5-i,-1,i],d?[-mod(-d)]:[],[4])
  while(w.at(-1)<0)w.pop()
  if(w.length>1)hit(digits(w))
}
const direct=['+','-'].flatMap(s=>[0,1,2,3,4].map(d=>'@'+s+d))
cases.push(...direct)
const exe=process.argv[2]||fileURLToPath(new URL('Scan',import.meta.url))
const run=spawnSync(exe,[],{input:cases.join('\n')+'\n',encoding:'utf8'})
if(run.error)throw run.error
assert.equal(run.status,0,run.stderr||String(run.signal))
const records=run.stdout.trim().split('\n')
equal(records.length,440)
equal(records.filter(x=>x.startsWith("@")).map(x=>x.split(" ")[1]),Array(10).fill("1"))
console.log("Direct tests",records.filter(x=>x.startsWith("@")))

const reference=readFileSync(new URL('indices.txt',import.meta.url),'utf8').trim().split('\n').sort()
equal(records.toSorted(),reference)
for(const multi of [false,true]){
  const batch=records.filter(row=>!row.startsWith('@')&&row.includes(':')===multi).map(row=>row.split(' '))
  const histogram={}
  for(const [w,n,size] of batch){
    assert(+n>0&&+size>=+n)
    histogram[n]=(histogram[n]||0)+1
  }
  console.log(multi?'Pairs':'Singles',histogram,'Maximum temporary names',Math.max(...batch.map(x=>+x[2])))
}
console.log('All scans complete.')

const extra=['2','3'].flatMap(s=>[0,1,2,3,4].map(d=>'@'+s+d))
const plus=spawnSync(exe,[],{input:extra.join('\n')+'\n',encoding:'utf8'})
equal(plus.status,0,plus.stderr||String(plus.signal))
equal(plus.stdout.trim().split('\n').map(s=>s.split(' ').map(Number).slice(1)),[
  [1,40],[1,1726],[1,37722],[1,23193],[1,878],
  [1,25],[1,891],[1,22698],[1,38342],[1,844]
])
equal(plus.stdout.trim().split('\n').map(s=>s.split(' ')[0]),extra)
console.log('10 extra direct scans for the two added orbits complete.')
