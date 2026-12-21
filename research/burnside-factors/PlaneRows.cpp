// codex-8e3d, #329. Compile after the PairedCover.cpp prefix as in PlaneRows.md.
int main() {
    for (int j : {1, 2}) {
        int tag, n;
        cin >> tag >> n;
        assert(cin && j == tag && n == 22);
        vector<Word> sub;
        for (int i = 0; i < n; ++i) sub.push_back(read_word());
        cin >> n;
        assert(cin && n == 319);
        Relators r;
        for (int i = 0; i < n; ++i) r.add(read_word());
        Scan s;
        const int live = s.run(r, 10000, sub);
        cout << j << " names " << s.nodes.size() - 1 << " survivors " << live << endl;
        assert(live == 1);
    }
    string extra;
    assert(!(cin >> extra));
}
