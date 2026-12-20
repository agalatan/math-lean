// codex-2f29. Append to research/burnside-widths/checks/engel-lie/lie/check.mjs
// with an intervening newline. Run from a checkout by the command in Width.md.
const roots='X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY XYxyXy XYxYxyy'.split(' ')
let D=0,B=0
for(const root of roots){
 const left = action.slice(2,4).map(exponential)
 const stats=[]
 for (const op of left){
  const e=echelon(size)
  for(let i=0;i<size;i++){
   const u=unit(size,i);let v=u
   for(const s of root)for(let k=0;k<('XY'.includes(s)?4:1);k++)v=apply(v,right['yY'.includes(s)?1:0])
   e.insert(add(v,u,4))
  }
  let dim=size-e.pivots.length
  for(let i=0;i<size;i++){
   const u=unit(size,i)
   e.insert(add(apply(u,op),u,4))
  }
  stats.push([dim,size-e.pivots.length])
 }
 log(root,...stats)
 D+=stats[0][0]
 B+=Math.min(...stats.map(row=>row[1]))
}
log("Total",D,B,D+B+191)

assert.equal(D,1921)
assert.equal(B,577)
assert.equal(D+B+size+2,2689)
