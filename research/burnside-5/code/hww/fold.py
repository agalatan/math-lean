# codex-8e3d, #173. Reuse #171's generator-cycle fold and independent audit.
from pathlib import Path
src = (Path(__file__).parent / '../mixed/Pointed.cpp').read_text()

def part(left,right):
    assert src.count(left)==1, left
    start=src.index(left)
    return src[start:src.index(right,start)]

print(part('#include <algorithm>', 'Word wk('))
print(r"""
Word red(const Word& w) {
    Word r;
    for (char c : w) {
        if (!r.empty() && (r.back() ^ c) == 32) r.pop_back();
        else r.push_back(c);
    }
    return r;
}

struct Table {
    std::array<Word,35> g{};
    std::vector<Word> signed_g, targets;
    std::vector<std::pair<int,int>> labels;
    Table() {
        g[1] = "a"; g[2] = "u";
        std::vector<std::vector<int>> tails;
        for (int j=2; j<=34; ++j) for (int i=1; i<j; ++i) {
            int a,b,n;
            check((std::cin>>a>>b>>n) && a==j && b==i && n>=0, "row");
            std::vector<int> line(n);
            for (int& v : line) check((std::cin>>v) && v>j && v<=34, "tail");
            if (n==1) {
                check(!g[j].empty() && !g[i].empty() && g[line[0]].empty(),"definition");
                g[line[0]]=red(comm(g[j],g[i]));
            } else {
                labels.emplace_back(j,i);
                tails.push_back(line);
            }
        }
        check(labels.size()==529, "count");
        for (int v=1;v<=34;v++) {
            check(!g[v].empty(),"generator");
            signed_g.push_back(g[v]); signed_g.push_back(inv(g[v]));
        }
        for (size_t t=0;t<labels.size();t++) {
            auto [j,i]=labels[t];
            Word rhs;
            for (int v:tails[t]) rhs += g[v];
            targets.push_back(red(comm(g[j],g[i])+inv(rhs)));
        }
    }
};
""")
print(part('// All geodesics', '        join(root, act("a", root));')
      .replace('build(int k,', 'build(const Table& data,'))
print("""
        for (const Word& t : data.targets) act(t,find(root));
        for (const Word& x : data.signed_g) {
            fifth(x,find(root));
            for (const Word& y : data.signed_g) if (x+y < inv(x+y))
                fifth(x+y,find(root));
        }
""")
print(part('        Word v;\n        for (int n = 1;', '                if (k && w.back()'))
print(part('                if (w < inv(w))','    Word w = wk(k), twist')
      .replace('Id base, int k,', 'Id base, const Table& data,'))
print(part('    // Independent enumeration', '        if (k) {'))
print(part('    });\n    uint64_t placements', '    if (k) {\n        Id e'))
print(r"""
    std::cout << std::endl;
    for (const Word& x : data.signed_g) {
        verify_fifth(x,base);
        for (const Word& y : data.signed_g) verify_fifth(x+y,base);
    }
    int moved=0;
    for (size_t t=0;t<data.targets.size();t++) {
        if (apply(data.targets[t],base)!=base) ++moved;
        else std::cout << "candidate " << data.labels[t].first << ' ' << data.labels[t].second << std::endl;
    }
    std::cout << "moved=" << moved << " of " << data.targets.size() << std::endl;
    check(moved==529,"recheck candidates");
}
int main(int argc,char** argv) {
    check(argc==3, "usage: search radius budget < table.txt");
    int n=std::stoi(argv[1]), b=std::stoi(argv[2]);
    check(n>=1 && n<=16 && b>=0 && b<=44,"bounds");
    Table data;
    auto [s,p]=Fold().build(data,n,b);
    audit(s,p,data,n,b);
}
""")
