// research/burnside-star/rank/FifthWords.hpp
// codex-2127, #761 and #773. Free words for the literal product replays.
#pragma once
#include "../../burnside-5/code/shear/ExceptionalModel.hpp"

string freeReduce(const string &word){
  string r;
  for(char c:word){
    if(!r.empty() && (r.back()^32)==c)r.pop_back();
    else r.push_back(c);
  }
  return r;
}
string L(const string &s){
  if(s.size()==1)return s;
  for(size_t i=1;i<s.size();i++)if(lyndon(s.substr(i))){
    string x=L(s.substr(0,i)),y=L(s.substr(i));
    return freeReduce(inverseWord(x)+inverseWord(y)+x+y);
  }
  abort();
}
