// research/burnside-star/code/circuits/Reverse.mjs
// codex-2127 · research only, task #189
// Exact certificates in <a,b | a^5=b^5=1>. Run with node Reverse.mjs.
import assert from "node:assert/strict";
function normal(word) {
  const runs = [];
  for (const c of word) {
    assert.ok('aAbB'.includes(c));
    const a = c.toLowerCase(), n = c === a ? 1 : -1;
    const k = runs.at(-1)?.[0] === a ? runs.pop()[1] : 0;
    const m = ((k+n+7)%5)-2;
    if (m) runs.push([a,m]);
  }
  return runs.map(([a,m]) => (m>0?a:a.toUpperCase()).repeat(Math.abs(m))).join("");
}
const inv = w => [...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join("");
const pow = (w,n) => (n<0?inv(w):w).repeat(Math.abs(n));
const C="Aba", L="abA";
const v = Array.from({length:5}, (_,i) => normal(pow(C,-i)+pow('b',-i)+L+pow('b',i-1)+pow(C,i+1)));
const reverse = i => normal(Array.from({length:5}, (_,j) => v[(i-j+5)%5]).join(''));
function check(start, count, max, above10, table) {
  const rows = table.trim().split('\n').map(s=>s.split(' '));
  let w="";
  for(const [digits,q] of rows){
    const g = [...digits].map(i=>v[Number(i)]).join('');
    assert.equal(q,normal(q));
    w=normal(w+g+pow(q,5)+inv(g));
  }
  assert.equal(w,reverse(start));
  const t = Array.from({length:start}, (_,i)=>v[start-i]).join('');
  assert.equal(normal(inv(t)+w+t),reverse(0));
  const lengths=rows.map(([,q])=>q.length);
  assert.equal(rows.length,count);
  assert.equal(Math.max(...lengths),max);
  assert.equal(lengths.filter(n=>n>10).length,above10);
  console.log("Reverse pentagon verified in C5*C5",{start,count,max,above10});
}

check(2,22,25,11,`
21043 ABBaa
21043 AAbbABABBaBBabaBBaa
21043 AAbbABa
2104 Abbaa
2104 AABBAbaabbaa
2104 AABBAABABAbbaabbaa
2104 AABBAABBabaBBAbbaabbaa
2104 AABBa
21043 AbaBBababbAbbAbbABa
2104 AbbabbaBaBBABBAbABBABBa
2104 Abbabbabba
2104 ABB
210 Abaa
21 abABAA
21 aabaBBAA
21 aabbABBA
21 abbaBBAbbaBBABBABBabbABBA
21 abbaBBAbbabbabbabbABBA
21 abbaBBAABBA
21 abba
21 ABBAABBAABBabbaabba
2 ABaBabaBBAbbaBBABBAbABBa
`);

check(1,19,26,9,`
10432 ABaa
10432 AAbABBABBaBabbaBaa
10432 AAbABBa
1043 ABBaa
1043 AAbbAbabaBBaa
1043 AAbbABABBABBAbbabaBBaa
1043 AAbba
10432 AbbaBabbabbAbAbABBa
1043 ABBaBBabba
1043 ABBABa
104 Abbaa
104 AABB
104 bbaabbABBABB
104 bbabbaBBAbbaBBaBBabbABBABB
104 bbabbaBBABABBABB
10 Abababba
1 abABBA
1 abbaBBABABBabbABBA
1 abbaBBAbbaBBAbbAAbba
`);

check(3,18,26,11,`
32104 Abbaa
32104 AABB
32104 bbaabbaabbaBBAABB
32104 bbaabbABBaaBBAbbaBBAABB
32104 bbaabbABBABB
32104 bbabbaBBABABBABB
3210 Abababba
321 abABBA
321 aabba
32 ABaBaBaaBBAbAbAba
321 ABBaaBBabbaabba
321 ABBAABBAbbaBBABABBabbaabba
321 ABBAABBAbbabababbaabba
321 ABBAABBAbaabba
32 ABaBabba
32 ABBABBa
3 ABBaBBaaBBAbABBabbAAbbAbba
3 ABBaBBaaBBAbbaBBABAbbABa
`);

check(1,17,28,9,`
10432 ABaa
10432 AAbABBABBabbABBABBAbbabbaBaa
10432 AAbABBABBaBabbaBaa
10432 AAbABBa
10432 AbbaBabbaBaBBABBAbABBa
10432 AbbaBabbabbAbAbABBa
1043 ABBaBBabba
1043 ABBABa
104 Abbaa
104 AABB
104 bbaabbABBABB
104 bbabbaBBAbbaBBaBBabbABBABB
104 bbabbaBBABABBABB
10 Abababba
1 abABBA
1 abbaBBABABBabbABBA
1 abbaBBAbbaBBAbbAAbba
`);
export {normal,inv}
