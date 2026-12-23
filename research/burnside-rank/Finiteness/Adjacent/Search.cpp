// Use the search in #805. Read a literal tag and word per row.
#include "Fox.hpp"
int main(int argc,char**argv){
 if(argc!=4)return 2;
 Fox f(4);
 string name,word;
 while(cin>>name>>word)
  search(f,name,word,stoi(argv[1]),85,int(word.size())+66,true,stoi(argv[2]),stoi(argv[3]));
}
