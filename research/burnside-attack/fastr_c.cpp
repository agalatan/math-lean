// C interface to fastr.hpp for Python (ctypes); built on demand by pgroup.py.
#include "fastr.hpp"
static FastR* F=nullptr;
static Vec V(const uint8_t* p){ Vec v; memcpy(v.data(),p,34); return v; }
extern "C" {
void fr_init(){ if(!F) F=new FastR(); }
void fr_mul(const uint8_t* a,const uint8_t* b,uint8_t* out){ Vec r=F->mul(V(a),V(b)); memcpy(out,r.data(),34); }
void fr_inv(const uint8_t* a,uint8_t* out){ Vec r=F->inv(V(a)); memcpy(out,r.data(),34); }
void fr_ev(const char* w,uint8_t* out){ Vec r=F->ev(w); memcpy(out,r.data(),34); }
// image of a under the endomorphism with x_i -> table[34*(i-1) ..]
void fr_apply(const uint8_t* table,const uint8_t* a,uint8_t* out){ Vec r; r.fill(0);
  for(int i=0;i<34;i++) for(int k=0;k<a[i];k++) F->mulin(r,V(table+34*i)); memcpy(out,r.data(),34); }
// product of n elements
void fr_prod(const uint8_t* list,int n,uint8_t* out){ Vec r; r.fill(0); for(int i=0;i<n;i++) F->mulin(r,V(list+34*i)); memcpy(out,r.data(),34); }
}
