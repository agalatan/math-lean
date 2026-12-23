// Check the seven shifts separately on the whole fibre, then combine.
const literals=JSON.parse(readFileSync(process.argv[4],"utf8"))
const sx=P[1],sy=P[2],sxy=compose(sx,sy)
const phi=[[sx,sy],[sy,sx],[inv(sx),sxy],[sy,sxy],[sxy,sy],[sx,sxy],[sxy,sx]]
function full(v,w,s){
  const invA=inv(v),invB=inv(w)
  const table={a:v,b:w,A:invA,B:invB}
  const a=id.slice()
  for(const c of s){
    const t=table[c]
    for(let i=0;i<a.length;i++){
      const n=a[i],m=t[(n-n%5)/5]
      a[i]=m-m%5+(m+n)%5
    }
  }
  assert(a[0]<5 && a.every((u,i)=>u===5*i+a[0]),s.slice(0,40))
  return a[0]
}
const coeff=[1,1,-1,-1,-1,-1,-1]
const combo=s=>phi.map(([a,b])=>full(a,b,s))
const beta=v=>(v.reduce((n,a,i)=>n+a*coeff[i],0)+25)%5
const live=[]
for(const [label,s]of Object.entries(literals)){
  const a=combo(s),z=beta(a)
  if(label.startsWith("power_")){
    if(z)live.push([label.slice(6),z])
  }else {
    assert.equal(z,Number(label==='J2'),label)
    if(label==='J2'||label.length<=4)console.log(label,a.join(''),z)
  }
}
assert.deepEqual(live,[['ABabb',3],['ABaBB',1],['ABBab',3],['ABBaB',4]])
console.log("nonzero short classes",JSON.stringify(live))
console.log("verified all seven actions on all 3125 basepoints for",Object.keys(literals).length,"words")
