import FivePoly

/-! Bernstein certificates on the two parameter ranges. Each identity is
    verified in the ordered field of reals and each coefficient is nonnegative. -/
namespace Hex5
noncomputable section
set_option maxHeartbeats 1200000

lemma slackZero_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackZero y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackZero y (227/500*y)-y/10000 =
      406272/625*y^0*(1/4-y)^6 +
      274479424/78125*y^1*(1/4-y)^5 +
      76076015263/9765625*y^2*(1/4-y)^4 +
      352810531593/39062500*y^3*(1/4-y)^3 +
      448316590609/78125000*y^4*(1/4-y)^2 +
      293021038957/156250000*y^5*(1/4-y)^1 +
      151219639837/625000000*y^6*(1/4-y)^0 := by
    unfold slackZero gapPoly ca sa den
    ring
  rw [e]
  positivity

lemma slackNegL_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackNegL y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackNegL y (227/500*y)-y/10000 =
      21344/3125*y^1*(1/4-y)^5 +
      693868562/9765625*y^2*(1/4-y)^4 +
      17911683649/78125000*y^3*(1/4-y)^3 +
      51598613617/156250000*y^4*(1/4-y)^2 +
      69599745421/312500000*y^5*(1/4-y)^1 +
      71920723421/1250000000*y^6*(1/4-y)^0 := by
    unfold slackNegL gapPoly sa den
    ring
  rw [e]
  positivity

lemma slackMinusL_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackMinusL y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackMinusL y (227/500*y)-y/10000 =
      16071296/78125*y^1*(1/4-y)^5 +
      1898506042/1953125*y^2*(1/4-y)^4 +
      28587883931/15625000*y^3*(1/4-y)^3 +
      53554405771/31250000*y^4*(1/4-y)^2 +
      49888107347/62500000*y^5*(1/4-y)^1 +
      7388488459/50000000*y^6*(1/4-y)^0 := by
    unfold slackMinusL gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackMinusP_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackMinusP y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackMinusP y (227/500*y)-y/10000 =
      9032828/78125*y^1*(1/4-y)^5 +
      1970410061/3906250*y^2*(1/4-y)^4 +
      67181865429393/78125000000*y^3*(1/4-y)^3 +
      110822300686473/156250000000*y^4*(1/4-y)^2 +
      3479472330933/12500000000*y^5*(1/4-y)^1 +
      50270979049109/1250000000000*y^6*(1/4-y)^0 := by
    unfold slackMinusP gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackPlusP_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackPlusP y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPlusP y (227/500*y)-y/10000 =
      13035708/78125*y^1*(1/4-y)^5 +
      6731114596/9765625*y^2*(1/4-y)^4 +
      84996901245393/78125000000*y^3*(1/4-y)^3 +
      124420798788473/156250000000*y^4*(1/4-y)^2 +
      3143094006093/12500000000*y^5*(1/4-y)^1 +
      25880366037109/1250000000000*y^6*(1/4-y)^0 := by
    unfold slackPlusP gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackPlusP'_00 {y : ℝ} (ha : 9/40 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackPlusP' y (227/500*y) := by
  have ea : 0 ≤ y-9/40 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPlusP' y (227/500*y)-y/10000 =
      1833583332464952509/250000000000*(y-9/40)^0*(1/4-y)^6 +
      7950043850558176337/62500000000*(y-9/40)^1*(1/4-y)^5 +
      1311508839411152007/2500000000*(y-9/40)^2*(1/4-y)^4 +
      304090912075997183/312500000*(y-9/40)^3*(1/4-y)^3 +
      116705435377773719/125000000*(y-9/40)^4*(1/4-y)^2 +
      2840192779146593/6250000*(y-9/40)^5*(1/4-y)^1 +
      111426390997109/1250000*(y-9/40)^6*(1/4-y)^0 := by
    unfold slackPlusP' slackPlusP gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackPlusL_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackPlusL y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPlusL y (227/500*y)-y/10000 =
      40453/3125*y^1*(1/4-y)^2 +
      747723919/31250000*y^2*(1/4-y)^1 +
      27901806189/2500000000*y^3*(1/4-y)^0 := by
    unfold slackPlusL ca sa
    ring
  rw [e]
  positivity

lemma slackPosL_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackPosL y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPosL y (227/500*y)-y/10000 =
      410176/78125*y^1*(1/4-y)^5 +
      616728562/9765625*y^2*(1/4-y)^4 +
      14892376031/78125000*y^3*(1/4-y)^3 +
      38419727909/156250000*y^4*(1/4-y)^2 +
      9142090801/62500000*y^5*(1/4-y)^1 +
      41384857533/1250000000*y^6*(1/4-y)^0 := by
    unfold slackPosL gapPoly sa den
    ring
  rw [e]
  positivity

lemma slackPosL'_00 {y : ℝ} (ha : 9/40 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackPosL' y (227/500*y) := by
  have ea : 0 ≤ y-9/40 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPosL' y (227/500*y)-y/10000 =
      1093505030791521/50000000*(y-9/40)^0*(1/4-y)^6 +
      1951098613048133/12500000*(y-9/40)^1*(1/4-y)^5 +
      1131365371397183/2500000*(y-9/40)^2*(1/4-y)^4 +
      214593708886047/312500*(y-9/40)^3*(1/4-y)^3 +
      72206267899631/125000*(y-9/40)^4*(1/4-y)^2 +
      1601040212057/6250*(y-9/40)^5*(1/4-y)^1 +
      58609748797/1250*(y-9/40)^6*(1/4-y)^0 := by
    unfold slackPosL' gapPoly ca sa den
    ring
  rw [e]
  positivity

lemma slackZero_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackZero y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackZero y (4/125+8/25*y)-y/10000 =
      960899551562500/205891132094649*(y-1/4)^0*(92/125-y)^6 +
      1427570839625000/68630377364883*(y-1/4)^1*(92/125-y)^5 +
      2465525403669500/68630377364883*(y-1/4)^2*(92/125-y)^4 +
      6116287128010448/205891132094649*(y-1/4)^3*(92/125-y)^3 +
      20119524117748256/1715759434122075*(y-1/4)^4*(92/125-y)^2 +
      17478429352098304/8578797170610375*(y-1/4)^5*(92/125-y)^1 +
      732408236785648384/3217048938978890625*(y-1/4)^6*(92/125-y)^0 := by
    unfold slackZero gapPoly ca sa den
    ring
  rw [e]
  positivity

lemma slackNegL_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackNegL y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackNegL y (4/125+8/25*y)-y/10000 =
      266915413281250/205891132094649*(y-1/4)^0*(92/125-y)^6 +
      1520928072312500/68630377364883*(y-1/4)^1*(92/125-y)^5 +
      6558883754114750/68630377364883*(y-1/4)^2*(92/125-y)^4 +
      38645684130678824/205891132094649*(y-1/4)^3*(92/125-y)^3 +
      329307576821214128/1715759434122075*(y-1/4)^4*(92/125-y)^2 +
      857987569167749152/8578797170610375*(y-1/4)^5*(92/125-y)^1 +
      67809367652042824192/3217048938978890625*(y-1/4)^6*(92/125-y)^0 := by
    unfold slackNegL gapPoly sa den
    ring
  rw [e]
  positivity

lemma slackMinusL_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackMinusL y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackMinusL y (4/125+8/25*y)-y/10000 =
      608820886718750/205891132094649*(y-1/4)^0*(92/125-y)^6 +
      2093054341000000/68630377364883*(y-1/4)^1*(92/125-y)^5 +
      7296614516959750/68630377364883*(y-1/4)^2*(92/125-y)^4 +
      37006389932978344/205891132094649*(y-1/4)^3*(92/125-y)^3 +
      277897562601085744/1715759434122075*(y-1/4)^4*(92/125-y)^2 +
      3227983014532390432/42893985853051875*(y-1/4)^5*(92/125-y)^1 +
      45834282183529630208/3217048938978890625*(y-1/4)^6*(92/125-y)^0 := by
    unfold slackMinusL gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackMinusP_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackMinusP y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackMinusP y (4/125+8/25*y)-y/10000 =
      795655492159375/823564528378596*(y-1/4)^0*(92/125-y)^6 +
      1937889946736425/137260754729766*(y-1/4)^1*(92/125-y)^5 +
      73097079469491481/1372607547297660*(y-1/4)^2*(92/125-y)^4 +
      11757680556483822527/128681957559155625*(y-1/4)^3*(92/125-y)^3 +
      87176628433738173194/1072349646326296875*(y-1/4)^4*(92/125-y)^2 +
      196810255970965321396/5361748231631484375*(y-1/4)^5*(92/125-y)^1 +
      13428790224452017316416/2010655586861806640625*(y-1/4)^6*(92/125-y)^0 := by
    unfold slackMinusP gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackPlusP'_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackPlusP' y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPlusP' y (4/125+8/25*y)-y/10000 =
      1047506153096875/823564528378596*(y-1/4)^0*(92/125-y)^6 +
      2770337156805175/137260754729766*(y-1/4)^1*(92/125-y)^5 +
      103159728070584481/1372607547297660*(y-1/4)^2*(92/125-y)^4 +
      15926521386033858527/128681957559155625*(y-1/4)^3*(92/125-y)^3 +
      110458925719102017194/1072349646326296875*(y-1/4)^4*(92/125-y)^2 +
      225402636494227818196/5361748231631484375*(y-1/4)^5*(92/125-y)^1 +
      13176861711642246116416/2010655586861806640625*(y-1/4)^6*(92/125-y)^0 := by
    unfold slackPlusP' slackPlusP gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackPlusL_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackPlusL y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPlusL y (4/125+8/25*y)-y/10000 =
      35252762/23914845*(y-1/4)^0*(92/125-y)^3 +
      4981297972/996451875*(y-1/4)^1*(92/125-y)^2 +
      125881917346/24911296875*(y-1/4)^2*(92/125-y)^1 +
      3021033312736/1868347265625*(y-1/4)^3*(92/125-y)^0 := by
    unfold slackPlusL ca sa
    ring
  rw [e]
  positivity

lemma slackPosL'_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 1/2) :
    y/10000 ≤ slackPosL' y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/2-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPosL' y (4/125+8/25*y)-y/10000 =
      330753506/9765625*(y-1/4)^0*(1/2-y)^6 +
      1604178492/9765625*(y-1/4)^1*(1/2-y)^5 +
      647346066/1953125*(y-1/4)^2*(1/2-y)^4 +
      697802856/1953125*(y-1/4)^3*(1/2-y)^3 +
      425989808/1953125*(y-1/4)^4*(1/2-y)^2 +
      703475136/9765625*(y-1/4)^5*(1/2-y)^1 +
      99240032/9765625*(y-1/4)^6*(1/2-y)^0 := by
    unfold slackPosL' gapPoly ca sa den
    ring
  rw [e]
  positivity

lemma slackPosL'_11 {y : ℝ} (ha : 1/2 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackPosL' y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/2 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPosL' y (4/125+8/25*y)-y/10000 =
      1211426171875/84361067282*(y-1/2)^0*(92/125-y)^6 +
      3011811553125/42180533641*(y-1/2)^1*(92/125-y)^5 +
      13047304631375/84361067282*(y-1/2)^2*(92/125-y)^4 +
      7992333520491/42180533641*(y-1/2)^3*(92/125-y)^3 +
      147079141496256/1054513341025*(y-1/2)^4*(92/125-y)^2 +
      61490458063221/1054513341025*(y-1/2)^5*(92/125-y)^1 +
      7050842673481628/659070838140625*(y-1/2)^6*(92/125-y)^0 := by
    unfold slackPosL' gapPoly ca sa den
    ring
  rw [e]
  positivity

end
end Hex5
