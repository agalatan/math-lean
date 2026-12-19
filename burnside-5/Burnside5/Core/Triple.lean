-- Burnside5/Core/Triple.lean
import Burnside5.Core.TCheck
import Burnside5.Core.TCover
import Burnside5.Core.TLocal
import Burnside5.Core.Residual

namespace Burnside5

/-!
Three consecutive conjugates of one generator by powers of the other
generate a subgroup of index at most 125. The certificate uses only
fifth powers and the three original subgroup loops. For a generating
pair whose first entry lies in the finite residual, this triple therefore
generates the entire residual.
-/
namespace Burnside.Triple
open TC TC.Validation Subgroup
variable {G : Type*} [Group G]

def triple (x y : G) : Subgroup G := closure ({x, cj x y, cj x (y^2)} : Set G)

private def seeds : List Word := [[0],[3,0,2],[3,3,0,2,2]]

/-- Repeat each y-edge for the two redundant positions of the
four-generator coverage checker. -/
private def expand (l : List Arrow) : List Arrow :=
  l.flatMap fun e =>
    if e.2.1 = 2 then [e,(e.1,4,e.2.2),(e.1,6,e.2.2)] else [e]

private theorem expanded {x y : G} {H : Subgroup G} {r : ℕ → Word} {l : List Arrow}
    (h : ∀ a ∈ l, Sound (localMap x y) H r a) :
    ∀ a ∈ expand l, Sound (localMap x y) H r a := by
  intro a ha
  obtain ⟨⟨u,i,v⟩,hm,he⟩ := List.mem_flatMap.mp ha
  have t := h _ hm
  change a ∈ (if i = 2 then [(u,i,v),(u,4,v),(u,6,v)] else [(u,i,v)]) at he
  split at he
  next hi =>
    subst i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> simpa [Sound,asWord,eval,letter,localMap] using t
  next =>
    obtain rfl := List.mem_singleton.mp he
    exact t

private def check (D : Data) : Bool :=
  fetch D.reps 0 == [] && D.rels.toList.all (allowed (allRels false [])) &&
  D.sub == seeds && cover D.live (expand (edgeList D)) && D.live.length == 125

-- Untrusted output from produce-traces.mjs with the call
-- compute("triple",{alphabet:"xXyY",base:[],subgroup:["x","Yxy","YYxyy"],
-- targets:[],powerLength:5}) and expected live count 125.
private def table := decode false "Y401323023333304330212333322022143330433313200320332113213533300533302533311533312420034203042031420334211342130421314213363330026333020633302163331126333120633312152003052003152003352030052030252030352031152031252031352113052113152113352130052130252130352131152131252131373330020733300217333020073330203733302117333021373331120733311217333120073331203733312117333121362003006200302620030362003116200312620031362030026203003620302062030216203112620311362031206203121621130062113026211303621131162113126211313621300262130036213020621302162131126213113621312062131218333002008333002038333002118333002138333020038333020308333020318333021138333021308333021318333112008333112038333112118333112138333120038333120318333121138333121317200300272003003720030207200311272003113720031207203002172030203720302137203112172031203720312137211300272113003721131139333020031933302031293330211319333021312820300213820302133820311213820312133:3330200312:333021131292030021339203112133`1533333:3030303030:3131313131511111?300300300300300?311311311311311?033033033033033I3313333133331333313333133D03330333033303330333I3030330303303033030330303:0303030303?313313313313313:1313131313?303303303303303I3131331313313133131331313?133133133133133D33133313331333133313D03130313031303130313I3111331113311133111331113I0300303003030030300303003I1330213302133021330213302I1211312113121131211312113D31133113311331133113I0331203312033120331203312I0313303133031330313303133I0331303313033130331303313I1331213312133121331213312I3311333113331133311333113I3033030330303303033030330I0221302213022130221302213I1303313033130331303313033D31113111311131113111I1311213112131121311213112D02130213021302130213I1300213002130021300213002D30203020302030203020D11311131113111311131I3021330213302133021330213I3033130331303313033130331D13021302130213021302I2121221212212122121221212I3120331203312033120331203I2212122121221212212122121I2130221302213022130221302I1220312203122031220312203I1302113021130211302113021I3111131111311113111131111I13333133331333313333133333103302533022k8000200310010200220222418212621111249133003040042500520242<>@18512B213412@E38412G<31312>I026003370073634M2<N608006190070:00:3949U1M02;<KNV171;00;3859S1M12:<JNZ180<0083=0091>00>1<64_1S1T1b193?00:0@00@3>7>c1U1M002;;<KKNV1h1:2A00;1B00B1@64i1W1Z1n1B3<8>_1S1M112::<JJNZ1n1;2C00<3D00=0E00=1F00=3G00G3C34U2\\1`1\\2G0G9>^2U2[1P1M02<KNP1R1`1\\2>3H00?0I00?1J00?3K00K3A:Hm1W1P1M2<JNP1M2:<NP1M12<NP1T1f1h2K0K;Cj2m1X1U1M2<KNP1M02<NV1X1f1h2@2L00A0M00A1N00B2O00C0P100C1Q100D0R100D1S100D3T100T13O34U3R2V2^3E0U100E2V100E3W100W13Q1<HY3U2[1P1M02;<NV1X1U1M2;<KNP1R1`1X2f3W10W1=9h3Y3U2[1P1R1`1X2f3T10T19>`3U3o1\\1`1X2f3h3Y3U2\\1^1V2^3F1X100X11U164c3Y2Z2n3F2Y100F3Z100Z13P1>>W3U2\\1S1M2:<NZ1\\1`1Z2T4Z11Z1?9V4W3U2n1R2_1`1Z2T4H0[100H1\\100H3]100]13L34o2j1b2^4I0^100I2_100I3`100`13N@>S3m1X1U1M2;<NV1X1f1d2f4`10`1=9h4S3m1h1j1c1f1d2f4J1a100a11^164c4e2f2l4J2b100J3c100c13MAHQ3m1W1P1M12:<NZ1\\1S1M2:<JNP1T1f1f2R5]11]1B>`4o2i1X1f1f2R5T5Q3m1X1b1b2^4c11c1?9T5Q3m1W1P1T1f1f2R5L0d100L1e100M0f100M3g100g13b134Q5R5T5`5N1h100h11f164_5Q3R3d5N3i100i13_1CCe4e2h2j2m1W1P1M2:<NP1T1f1h2j2R3h5O0j100O1k100P10l100P13m100m13Y134S4T4V4R6Q11n100n11l164Q6W3X3V6Q13o100o13V1CCe3Y2\\2^2U2n1R2V2^3m3`3U3R2_1`1\\2^2X3Z6R10P200R12Q200R13R200R23k1@>o5U3R2e1b2^4W5`4o2Q2R2V2Z3b6R20R2=9d6o5U3o1\\1^1V2Z3b6S11S200S21P264_6[3\\3h6S12T200S13U200U23j1>>m5U3R2_1`1\\2a2^2U2n1R2V2\\3n6U20U2DCP7m5U3o1\\1S1M02:<KNZ1\\1^1V2\\3n6U12V200U13W200W23n1EHX6Q6W3U2\\1S1T1b1b2^4V5V5V5`4o2i1W1Z1\\1`1Z2n3P4V7W20W2FHX7W6Y3U2[1P1R1^1V2Z3b6f6f6d6o5U3o1[1P1R1`1X2b3V7Q21V2GHU7V7Z7W7c3f3h3Y3_2a2^2U2[1OJNP1R1]1n1R2V2Z3`6V10X200V11Y200X12Z200X13[200[21[2HHe7P4c3f3k3g3Y2Z2T4X4U4n3P4V7[7W7c3Y2\\2a2]2Z2n3d7[23l1ICQ6W3U2\\1S1T1f1h2m2m2j2m1W1Z1\\1`1Z2n3d7Y10\\200Y11]200[10^200[12_200[13`200`23e1@>]5o2j1c1f1h2l2j2m1h1j1b2Z4R8`20`2=9T8]5o2Q2R2e1b2Z4R8\\11a200a21^264o7[4\\4X8\\12b200\\13c200c23d1>>[5o2j1d1V2^3m3`3U3P2j1b2\\4^8c20c2DC`8[5o2Q2R2_1`1X2f3k3h3Y3U2n1R2e1b2\\4^8^12d200^13e200e23h1EHf5_5Q3m1X1b1d1_1`1\\2a2a2a2^2U2n1P2i1X1f1f2l4n4f8e20e2FHh8e5S3m1h1j1c1U1M02;;<KNV1h1j1c1f1d2b4f8_10f200_11g200a12h200a13i200i21i2HHS9n4c4f4k4g4e2f2R5X5S5l4n4f8k8g8c4e2h2m2i2f2l4R9b20h2JHQ9R9T9S9m4R5T5Q3k2l2j2m1W1OKNP1T1Y1h1j1b2\\4\\8i23f1IC_5Q3m1X1b1d1V2^3m3m3`3U3P2i1X1f1f2l4R9b10j200b11k200d10l200d13m200m23b234]8^8`8`9e11n200n21l264_9[5\\5d9e13o200o23_2CCQ8[4^4`4o2i1X1f1h2m2j2m1X1b1b2^4`4\\5h9_20d2KHe8c4f4h4S3m1W1P1M02:<NV1X1b1b2^4W5`4\\5h9j9f13P300P33h234Q9R9X9n9P30m29>b9]8]4^4`4Z5`9b9V9Q9R9U9X9n9g10Q300Q33k249]9Q5g2h2l2j2P3`5T:g11R300R33j259[9Q5l4R9T9X9_5`5X:j28Y2LIa7e3f3k3h3Y3U2\\1S1M02<JNV1X1f1f2R5Y5T5`5X:Z:Y21b112Z9\\:Y22R312Z:\\:R31o1MH\\6e3Y2a1S1M2:312<J=:<NZ1T2X3Z6\\6`7`:k21X264_7`7^:\\9h13S300S33d2NHe8c4e2h2j2m1W1Z1\\1`1\\2a2a2^2U2\\1S1T1f1h2j2R3d5f:S30o2LHj9Q8[4^4W5`4o2i1X1U1M2:<KNP1T1f1d2f4h4d5f:i10T300T33g2OHo8e4f4j4h4S3m1X1U1M02<KNV1X1f1d2f4j4h4h5l:i11U300U33f259m8e4e2h2m2j2R3h5P;f28]2P1Im7U6S6W3U2[1O=:<K=312;3LT1f1d2d4k5P;R;]21_112l8T;]22U312R;T;U31m1GHT6S4[2a1S1M2;312<K=:<NV1l1R3h5j5W;X;g21\\264k7l7V;n8j10V300j13W300W33T234m6n6P7`;T21Z2Q1Hc7o3T4V4W3U2[1P1M12;<NZ1\\1^1V2^3m3`3l5`;b;k11X300X31V364_;m5n5f;k13Y300Y33Q2CCa6[3^3`3U3P2j1b2^4V5`4o2j1d1V2^3`3n5j;l13Z300Z31W3?9b;d;c7P4V7[7X7X6n;Z33Z234c7d7h7n;m11[300[31T364m:P;Z;T<[33\\2R1Ck7l7V;e4e2f2l4R9T9T9T9X9_5Q3R3h5P;Z;T<n13\\300\\31Y3?9l;\\7U7c3f3k3h3V6Z<\\33V2NHU7c3Y2\\2^2U2n1P2j1b2^4V5V5`4o2j1d1_1`1\\2^2X3V6Z<o11]300]31Q364U:X:b:`<]33X2R1C_7`7^:Q5l4n4c4f4k4k4k4h4d5f5_5`5X:b:`<P22^300P23_300_33X3EHh;_;m5U3R2_1S1T1f1h2m2m2m2j2m1W1Z1n1R2V2\\3h6j6h<_30_3=9j<g;j;]<^<]7a6^6h<Q20`300S22a300S23b300b31b3HHS=j6_6b6g6c6[3\\3n6S7o6h6j6h<m<i<_6[3^3m3_3\\3h6R=b33V3IC_;m5U3R2_1S1M2::<NZ1n1R2V2\\3h6R=T20c300V21d300X23e300Y23f300Z21g300\\23h300]23i300^22j300j31a3S1HQ=j6_6`6\\7U7c3Y2a1S1M11LT1f1f2l4P9W9]8X8Z8f=W31o2GHj9Q8n7f=h=Q=R=U=S=j6h<j<g;e6g6d6j;]<[<X6n;R<e;c;i30i3T1Ce=V;e4b4d8m9Q8n7f=h=Q=i6l6d;c7o3R4l7d=_28c3U1IY=m6]3Z3`6\\7U7Q4o3R4l7d=l=l=e=V;e4b4o4P9W9]8]4Z4P8_21T212X=o=`38b2V1D]8]4c2c1f1d2d4W;d=l=e=m7S4[2a1^1V2Z3`6n<b21Q212n<R>d31h264W9T>\\7Z=Y31m2W1CS:P:W9T>\\7U7c3Y2Z2T4X4X4X4V4W3X3V6Z<\\<g23a2X1HY8\\8T>a6b6f6c6[3^3`3l5Q7S7P7`;Q<o;Q6R6T6j7Y<V<n:V33]3Y1Ha<\\6e3Y2\\2`2^2U2n1R2e1b2^4V5`4Z5`9b9T>a6^6h<j<h;^38\\2Z1Dk7S4[2a1S1M0LT1f1d2d4n8Z>Y8\\8T>a6^6f<\\23P212f<^>h38P212a>b=P22\\212b=b>T32l2[1H_9a8c8_8\\8T>m;X>a9a8c8_8X8[>o:m:i5d5i8g8c4d4n8o:e38S2\\1IR=T=S=i6n6P7m5a3l3`3U3P2n2Z5`9b9T>m;]<^<U7c3d3^7\\=S22X212\\=h>a38X212k>P=X20j312h=l>k28j312o>e:X23S212P=l>k23^212f=Q?[32X3]1Hk<m<i<_6`6m;X>a9[5a4_4\\4\\8T>m;k;f;k<m<i<d>k7U6T<Q32n2^1Hf9g>W<V?k<m<j<g;e6c6[3^3l3_3W2_1`1X2d3]6`<d<e:W:f31f3_1H_=`:Y:b5\\9W:X?e9h9k:g:i8j8h8f5Y9S9m4R5X5S5P5_:^=g31d2`1He8o4P9W9T>a6^6d>k7l7d=l=e=V;n8Z>Y8\\8T>\\7U7Q4b7`=^23k300k31k3_1H_?U?]9Q5l4P9Q:R:b9T>m;k;o5U3P2n2a4W5`4\\5U8S8n7^?k33n2EHf9_9[5o2j1d1_1S1M2:::<NZ1n1P2j1b2\\4X8Z8^?a23l300l31l3HHe?Z8o7R8W8S8[4\\4^8c8_8X8Z8^?`?_?o7[4^4V5_4\\4X8d?l33l2IC_9[5o2j1d1_1`1\\2a2a2^2U2n1P2j1b2\\4X8d?P31m300m31\\364\\<X>S:j?m33d3a1HV>W9T>\\7U7c3Y2Z2n3d7f7f7f7f7h7Q6W3X3V6Z<\\<X>S:j?R32n300n31n3S1HQ@b:`<]>_;`;j=k:g:f5n9j?l?[<X6n;P<j=i9d9Y?U:X:P@S31o300o31Z364P<j=k:T@o33g3a1H\\?m9P>d;c7P4c3Y2Z2T4X4X4X4X4V4W3X3V6X6n;P<j=k:T@U32P400P41P4S1H[@Z;T<V?h;\\>b<U:a5Q3m1W1Z1T2X3Z6`<b<X?f9g>m:P;Z@d33Q400Q41Q4HH_@V>W9]8X8[>\\;k7S4n3b7`=\\?e8c4d4n8\\;e>_6`6\\7Z=^@f33R400R43n3EHR@R@R@Q@a:^:\\9d:R?R=T=T=T=V=\\>b<U:X:a:^=Z?Z?Z?b@R41R4b1Hd@Q@a:^=Z?b@d@Q@a:^:Q5R5T5`5X:a:^=b@d@R@Q@a:^=b@g33S400S41S4HHi@\\?m9Q8[4c2d1_1`1Z2R4l7V;e4e2g1b1d1V2\\3l6d;`=h@i33T400T43P4EH\\@\\@\\@[@Y;V;n8\\;e>h<m<m<m<j<W?V<m:P;Y;d=m=m=m=l@T41T4b1Hn@[@Y;d=m=l@n@[@Y;V;e4f4h4h5P;Y;d=l@n@\\@[@Y;d=l@m32U400U41U4S1HSAl?\\<k;f;W?V<m:i5d5f:T@V@o;Q6R6T<V<f>_9`9S:j?RAo32V400V41V4S1HWAV@P<a;m5U3P2i1l1R3h5P;Z;S6W3U2n1P2n2\\5h9k:T@VAQ43W400W43U4EHTATATASAn?V>W9T>a6b6g6g6g6d6j;X>S:j?n?^@`@`@`@ZAW41W4b1H\\ASAn?^@`@ZA\\ASAn?V>Q9R9X9n9j?n?^@ZA\\ATASAn?^@ZAS43X400X43V4EHXAXAXAWAX@\\?m9P>m6n6S7S7S7P7`;j=k:T@X@h@j@j@j@`AX41X4b1HbAWAX@h@j@`AbAWAX@\\?e8f8h8f:T@X@h@`AbAXAWAX@h@`Am30136789:;<=>?@ABCDEFGHIJKLMNOP1Q1R1S1T1U1V1W1X1Y1Z1[1\\1]1^1_1`1a1b1c1d1e1f1g1h1i1j1k1l1m1n1o1P2Q2R2S2T2U2V2W2X2Y2Z2[2\\2]2^2_2`2a2b2c2d2e2g2h2i2k2l2m2n2o2P3Q3R3S3T3U3V3W3X3Y3Z3[3\\3]3_3b3d3f3g3i3k3l3m3n3o3P4Q4R4S4T4U4V4W4X4j70L;3K=R1Q1V1O^1]1U1Y1h1l1[1T2e1S2X2a1c1k1d2g1Q2n2P3k2o1T3V3_2Z3W2b3d3[2R4`2]2Z4c2b4d4g2P5l2i2Z5a4^5U5S3i4l5a3P6W4Y3i3^6`6]3l6l3_3Q4T7^7]6j3g3o3b7j7U6Y4U4n7P8]4\\8W5_4o4d8W;k5j4g4m4P9_:c5Y5S5^9a8]5U8g5Y9T:a5e5i8l:i5^;Q7o5e6Y6i7[;S6W6Y7c:[6k6d>U>m;f6c6i6S?Q>c;R7o6]7_<Z7W7e:e<a7`:e;S<g7e7];Y<m7X;[8U?l9k9V8S8Y8[>V9c9b8_8]?i:j8g8o8o:W>Q:U9S9]9W:g9i?Y>a9e9c?k=i9R:o9c<X?Y:P@j:g:W<f>Q;Z@i;W=Q<a;g;k<]<k;W@o;U<V?m?[<a<]>l<i<U=S=[=o?[?_=a=Y@l=e=a?_?g?e?k?RAS@e@U@VA]@o@a@_@g@c@k@i@QAm@UA]AYAcA_A[AeAaA"

private theorem checked : check table = true := by native_decide

private theorem seed_mem (x y : G) : ∀ w ∈ seeds, eval (localMap x y) w ∈ triple x y := by
  intro w hw
  apply subset_closure
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · simp [eval,letter,localMap]
  · apply Set.mem_insert_of_mem
    apply Set.mem_insert_iff.mpr
    left
    simp [eval,letter,localMap,cj,mul_assoc]
  · apply Set.mem_insert_of_mem
    apply Set.mem_insert_of_mem
    apply Set.mem_singleton_iff.mpr
    simp [eval,letter,localMap,cj,pow_two,mul_assoc]

private theorem of_check {D : Data} (ok : check D = true) {x y : G} (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) :
    (triple x y).FiniteIndex ∧ (triple x y).index ≤ 125 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨hb,hr⟩,hs⟩,hc⟩,hl⟩ := ok
  have hp : Premises D (localMap x y) (triple x y) := by
    refine ⟨hb,fun w hw => allowed_sound h _ (by simp) (hr w ?_),?_⟩
    · simpa using hw
    · rw [hs]
      exact seed_mem x y
  have ht := cover_bound _ _ _ _ _ hb (expanded (edges_sound hp)) hc h
  have eq : closure ({localMap x y 0,localMap x y 1,localMap x y 2,localMap x y 3} : Set G) = ⊤ := by
    change closure ({x,y,y,y} : Set G) = ⊤
    simpa using gen
  rw [eq,hl,relIndex_top_right] at ht
  exact ⟨isFiniteRelIndex_top_iff.mp ht.1,ht.2⟩

theorem index {x y : G} (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    (triple x y).FiniteIndex ∧ (triple x y).index ≤ 125 :=
  of_check checked h gen

theorem residual {x y : G} (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (hx : x ∈ Residual.K G) : triple x y = Residual.K G := by
  have := (index h gen).1
  apply le_antisymm _ (Residual.K_le _)
  apply (closure_le _).mpr
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact hx
  · exact (inferInstance : (Residual.K G).Normal).conj_mem' _ hx _
  · exact (inferInstance : (Residual.K G).Normal).conj_mem' _ hx _

end Burnside.Triple

namespace Burnside.Triple
open Subgroup
variable {G : Type*} [Group G] {x y : G}

private theorem power_recover (h : Five G) (y : G) (j : ℕ) (hj : j % 5 ≠ 0) :
    ∃ k : ℕ, (y^j)^k = y := by
  have r : y^j = y^(j%5) := by
    conv => lhs; arg 2; rw [← Nat.mod_add_div j 5]
    rw [pow_add,pow_mul,h,one_pow,mul_one]
  rw [r]
  have alt : j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
  have t (r k n : ℕ) (e : r*k = 5*n+1) : (y^r)^k = y := by
    rw [← pow_mul,e,pow_add,pow_mul,h,one_pow,one_mul,pow_one]
  rcases alt with e|e|e|e <;> rw [e]
  · exact ⟨1,t 1 1 0 rfl⟩
  · exact ⟨3,t 2 3 1 rfl⟩
  · exact ⟨2,t 3 2 1 rfl⟩
  · exact ⟨4,t 4 4 3 rfl⟩

/-- Each three-element subset of the five positions is an arithmetic
progression with nonzero step, up to reordering and reducing modulo five. -/
theorem affine (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (i j : ℕ) (hj : j % 5 ≠ 0) :
    let A := closure ({cj x (y^i), cj x (y^(i+j)), cj x (y^(i+2*j))} : Set G)
    A.FiniteIndex ∧ A.index ≤ 125 := by
  let L := closure ({cj x (y^i),y^j} : Set G)
  have pair : L = ⊤ := by
    obtain ⟨k,hk⟩ := power_recover h y j hj
    have my : y ∈ L := hk ▸ (L.pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) k)
    have mi := L.pow_mem my i
    have mx : cj x (y^i) ∈ L := subset_closure (Set.mem_insert _ _)
    have mx' : x ∈ L := by
      simpa only [cj,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]
        using L.mul_mem (L.mul_mem mi mx) (L.inv_mem mi)
    apply top_unique
    rw [← gen]
    apply (closure_le _).mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mx'
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact my
  have r := index h pair
  have ident : triple (cj x (y^i)) (y^j) =
      closure ({cj x (y^i), cj x (y^(i+j)), cj x (y^(i+2*j))} : Set G) := by
    simp only [triple,cj,Nat.mul_comm 2 j,pow_add,pow_mul,mul_inv_rev,mul_assoc]
  rw [ident] at r
  exact r

end Burnside.Triple

end Burnside5
