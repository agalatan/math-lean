"""Generate variants of the two-factor searches. Run inside Two."""
from pathlib import Path
w=Path('../J2.txt').read_text().strip()
z='bAbABababABBABaBabAABabbabAbbABaabABABBaabABABaBBabAbABababABBABaBabAABabbab'
assert len(z)==76 and z in Path('../J2Square.lean').read_text()
s=Path('Square.cpp').read_text().replace('if(s.n==84)cout','if(false)cout').replace('words[0]+=words[0];','')
Path('Rot.cpp').write_text(s.replace('t+"^5 "+u+"^5"','"rotations "+t+" "+u'))
Path('Short.cpp').write_text(s.replace(w,z).replace('best=84','best=76').replace('if(false)cout<<"word84','if(s.n==76)cout<<"word76'))
Path('ShortIndex.cpp').write_text(Path('Index.cpp').read_text().replace('if(argc>4)J+=J;', 'J="'+z+'";').replace('other 42','other 76'))
