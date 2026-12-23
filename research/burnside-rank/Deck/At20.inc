    set<int> evenLetters;
    for(int k=0;k<16;k++)for(auto z:t){
        if(z.size()!=2)continue;
        if(z[0]!=1&&z[0]!=7&&z[0]!=2&&z[0]!=4)continue;
        z=change(z,k);
        auto it=find(t.begin(),t.end(),z);
        assert(it!=t.end());
        evenLetters.insert(1+k+16*int(it-t.begin()));
    }
    deck(20,ws,evenLetters);
}
