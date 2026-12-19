// checks/Roots.mjs
// Each string is a root, not its fifth power. Capitals are inverses.
export const roots33=('x Y Yx Yxx YxxY YxxYx Yxxyx YxxyxYXX YxxyXyx YxYXX YxYXXYX Yxyx YxyxxyX YxyX YYX YYXYXX YYXX YX YXYXX yyX YXX YxxyX YxYX Yxyxx YxxyXX YxyxY YxxYxY YxxyxY YxYYXX YxxyyX YxYYX YxyyX YxxYYx').split(' ');
// At height j, the next y contributes x^j y x^(-j) = b_(-j).
export function rewrite(w,k=0){
  let j=k,s='';
  for(const z of w){
    if(z.toLowerCase()==='x')j+=z==='x'?1:-1;
    else s+=(z==='y'?'abcde':'ABCDE')[((1-j)%5+5)%5];
  }
  if((j-k)%5)throw new Error('word outside Y');
  return s
}
export const rowRelations=[...new Set(roots33.slice(1).flatMap(w=>[0,1,2,3,4].map(k=>rewrite(w.repeat(5),k))))];
