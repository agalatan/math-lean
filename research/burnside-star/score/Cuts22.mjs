// codex-8e3d · #279. Signed copies of the cut certificate.
// Uses the free-group labeling argument of codex-2f29.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {one, a, h as b, inv, mul, pow, extend, apply, checkImages}
    from '../../burnside-pentagon/collect.mjs'

const read = f => readFileSync(new URL(f, import.meta.url), 'utf8').trim()
const key = x => x.slice(1,19).join('')
const element = s => {
    assert.match(s, /^[0-4]{18}$/)
    const v = one.slice()
    v.set([...s].map(Number),1)
    return v
}
// Match the input of the C++ check, including the omitted (empty) relations.
const source = read('../../burnside-widths/checks/barriers/tab.h')
const table = [...source.matchAll(/T\[(\d+)\]\[(\d+)\]=\{([,\d]+)\};/g)]
    .map(([,j,i,w])=>[[+j,+i],w.split(',').map(Number)])
assert.deepEqual(table, JSON.parse(read('../../burnside-pentagon/hww.json')))
const weights = new Map(read('Cuts22.txt').split('\n').map(line => {
    const [sign,p] = line.split(' ')
    element(p)
    assert.equal(Math.abs(+sign),1)
    return [p,+sign]
}))
assert.equal(weights.size,283)
const lines = readFileSync(process.argv[2],'utf8').split('\n')
    .filter(x => x.startsWith('line ')).map(x => x.slice(5).split(' '))
assert.equal(lines.length,283)
const signed = []
for(const [x,y] of [['a','b'],['b','a']]) for(const u of [x,x.toUpperCase()])
for(const v of [y,y.toUpperCase()]) signed.push([u,v])
const letter = {a,b,A:inv(a),B:inv(b)}
const edge = new Map(), direction = new Map()
const flip = c => c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase()
for(const [i,[u,v]] of signed.entries()) {
    const images = extend(letter[u],letter[v])
    checkImages(images)
    for (let j=19;j<=34;++j) assert.equal(key(images[j]),key(one))
    const transform = s => apply(images,element(s))
    for (const [s,c] of weights) {
        const r=key(transform(s))
        assert(!edge.has(r))
        edge.set(r,(i+1)*c*(i<4?-1:1))
    }
    for (const L of lines) {
        assert.equal(L.length,5)
        const hits=L.filter(p=>weights.has(p))
        assert.equal(hits.length,2)
        assert.equal(weights.get(hits[0])+weights.get(hits[1]),0)
        const [p,q]=L.map(transform), t=mul(q,inv(p))
        const orbit=[0,1,2,3,4].map(j=>key(mul(pow(t,j),p)))
        assert.equal(new Set(orbit).size,5)
        assert.deepEqual(orbit.sort(),L.map(s=>key(transform(s))).sort())
        const id=[1,2,3,4].map(j=>key(pow(t,j))).sort()[0]
        if (direction.has(id)) assert.equal(direction.get(id),i)
        direction.set(id,i)
    }
}
assert.equal(edge.size,2264)
assert.equal(direction.size,2056)
console.log(edge.size,'signed edges and',direction.size,'left directions')

const J = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
const reversed = w => [...w].reverse().map(flip).join('')
const wordComm = (s,t) => reversed(s)+reversed(t)+s+t
const W = wordComm(extend('a','b',wordComm)[34], 'a')
assert.equal(W.length,12286)
const controls = [
    W,
    'aabAABaBBabAbbABababABABaBabAbABabbabABBAB',
    'BAbABaabAABaabABAbaBabABAbaaBAAbaaBAbABaba',
    'aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB',
    'aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB',
    'abAABBaBabABBABBababAbABBaBBabABABBaabAbbABBabb',
    'abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB',
    ...read('../../burnside-infinity/shlepkin/Shlepkin-89.csv').split('\n')
        .slice(1).map(s=>s.split(',')[8])
]
assert.equal(controls.length,96)
for (const [i,[u,v]] of signed.entries()) {
    const sub = {a:u,A:flip(u),b:v,B:flip(v)}
    for (const w of [J,...controls]) {
        let p=one
        const stack=[]
        const step=z=>{
            if(!z) return
            if (stack.at(-1)===-z) stack.pop()
            else stack.push(z)
        }
        for(const c of w){
            const d=sub[c], q=mul(p,letter[d])
            if(d==='a'||d==='A'){
                step(edge.get(key(p)))
                step(-edge.get(key(q)))
            }
            p=q
        }
        assert.equal(key(p),key(one))
        assert.deepEqual(stack,w===J?[i+1]:[])
    }
}
console.log('Eight independent J2 words and',8*controls.length,'controls checked.')
