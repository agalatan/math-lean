// Build with -I /path/to/math-lean/research/burnside-schreier/code.
// Only the single-threaded RelatorsT and ScannerT methods are used.
#define main unused_seven_centralizers_main
#include <SevenCentralizers.cpp>
#undef main
#include <set>

static Word power_of_letter(int index, int n) {
    n=(n%5+5)%5;
    return Word(min(n,5-n),2*index+(n>2));
}

template<int m>
static void check_cycle(const string &digits,const string &powers,int expected) {
    assert(digits.size()==m && powers.size()==m);
    RelatorsT<2*m> relators;
    vector<Word> expressions;
    // The abstract generators are r_i. The cycle variables are q_i=r_i^h_i.
    for(int u=0;u<m;u++){
        relators.add(Word{2*u},true);
        for(int v=0;v<u;v++)for(int i=1;i<=2;++i)for(int j=1;j<=4;++j){
            Word word=power_of_letter(u,i), suffix=power_of_letter(v,j);
            word.insert(word.end(),suffix.begin(),suffix.end());
            if(word.size()<=3)relators.add(word,true);
        }
    }
    for(int i=0;i<m;i++){
        int next=(i+1)%m;
        int e=digits[i]-'0', h=powers[i]-'0';
        assert(1<=e && e<=4 && 1<=h && h<=4);
        // p = q_{i+1} conjugated by q_i^{-e_i}.
        expressions.push_back(conj_by(power_of_letter(next,powers[next]-'0'),
                                      power_of_letter(i,-e*h)));
    }
    for(int i=0;i<m;i++)for(int j=0;j<i;j++){
        Word rel=expressions[i], inv=inverse_word(expressions[j]);
        rel.insert(rel.end(),inv.begin(),inv.end());
        relators.add(rel);
    }
    ScannerT<2*m> scan;
    int index=scan.run(relators,500000,{0});
    assert(index==1 && int(scan.nodes.size())-1==expected);
    cout<<digits<<" "<<powers<<" "<<index<<" "<<expected<<'\n';
}

static string representative(string word){
    string best=word;
    for(size_t i=0;i<word.size();i++){
        for(int a=1;a<5;a++){
            string w;
            for(char c:word)w+=char('0'+a*(c-'0')%5);
            best=min(best,w);
        }
        rotate(word.begin(),word.begin()+1,word.end());
    }
    return best;
}
int main(){
    struct Case {string e,h;int count;};
    vector<Case> tests={{"11","11",7},{"12","12",17},{"14","11",17},
                        {"111","111",22537},{"112","112",485183},
                        {"113","112",78009},{"114","111",12848},
                        {"124","121",33104},{"134","121",16729}};
    set<string> covered;
    for(auto test:tests){
        assert(covered.insert(representative(test.e)).second);
        if(test.e.size()==2) check_cycle<2>(test.e,test.h,test.count);
        else check_cycle<3>(test.e,test.h,test.count);
    }
    int total=0;
    for(char a='1';a<='4';a++)for(char b='1';b<='4';b++){
        assert(covered.count(representative(string{a,b})));total++;
        for(char c='1';c<='4';c++){
            assert(covered.count(representative(string{a,b,c})));total++;
        }
    }
    cout<<"Covered "<<total<<" steps of length two or three.\n";
}
