import Main
import Mathlib
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import Conjectures.Cuts.Task405ad22f3ddbf08b772029c0
import Conjectures.Cuts.Task13c79ee6587a766928235438
import Conjectures.Cuts.Taska94d632967570e9e5d4aeac8
import Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
import Conjectures.Cuts.Task37c554ff148b52930367d702
import Conjectures.Cuts.Task205278aa2a17617033c3bd76
import Conjectures.Cuts.Task7009fae2c18e45438884b677
import Conjectures.Cuts.Task67355b135a5a1ae0ca134930
import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838

section

namespace MertensOuterSquare

open Real Finset

noncomputable abbrev M : ℝ :=
  Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
    (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))

noncomputable def sumBelow (n : ℕ) : ℝ :=
  ∑ p ∈ (range n).filter Nat.Prime, 1 / (p : ℝ)

noncomputable def squareSum (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ico a b).filter Nat.Prime, 1 / (p : ℝ)^2

def enclosure : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 10^9 →
    log (log (n : ℝ)) + M - 2.964e-6 / log n ≤ sumBelow n ∧
    sumBelow n ≤ log (log (n : ℝ)) + M + 2 / (√(n : ℝ) * log n)

theorem sumBelow_increment {a b : ℕ} (hab : a ≤ b) :
    sumBelow b - sumBelow a = ∑ p ∈ (Ico a b).filter Nat.Prime, 1 / (p : ℝ) := by
  have hI : range b = range a ∪ Ico a b := by
    ext p
    simp only [mem_union, mem_range, mem_Ico]
    omega
  have hd : Disjoint ((range a).filter Nat.Prime) ((Ico a b).filter Nat.Prime) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have ha := mem_range.mp (mem_filter.mp hp).1
    have hb := (mem_Ico.mp (mem_filter.mp hq).1).1
    omega
  unfold sumBelow
  rw [hI, filter_union, sum_union hd]
  ring

theorem squareSum_union {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    squareSum a c = squareSum a b + squareSum b c := by
  unfold squareSum
  rw [← Ico_union_Ico_eq_Ico ab bc, filter_union]
  exact sum_union ((Ico_disjoint_Ico_consecutive a b c).mono (filter_subset ..) (filter_subset ..))

private theorem logStep {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b-a)/b ≤ log b-log a := by
  have hb : 0 < b := ha.trans_le hab
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  rw [sub_div, div_self hb.ne']
  linarith only [h]

private theorem log_lower {x : ℝ} (hx : 1000000 ≤ x) : (13 : ℝ) ≤ log x := by
  apply (le_log_iff_exp_le (by linarith only [hx])).2
  calc
    exp (13:ℝ) = exp 1 ^ (13:ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.72:ℝ)^13 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [Real.exp_one_lt_d9]) _
    _ ≤ 1000000 := by norm_num
    _ ≤ x := hx

theorem log_upper {b k : ℕ} (hb : 0 < b)
    (hle : (b : ℝ) ≤ (2.7182818283 : ℝ)^k) : log b ≤ k := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  apply (log_le_iff_le_exp hp).2
  calc
    _ ≤ (2.7182818283 : ℝ)^k := hle
    _ ≤ (exp 1)^k := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
    _ = _ := by simp only [← exp_nat_mul, mul_one]

noncomputable def bound (a b k : ℕ) : ℝ :=
  (((b : ℝ)-a)/(b*k) - 2/13000 - 2.964e-6/13)/b

theorem interval_lower {a b k : ℕ} (data : enclosure)
    (ha : 1000000 < a) (hab : a < b) (hb : b ≤ 10^9)
    (hk : 0 < k) (hLogB : log (b:ℝ) ≤ k) :
    bound a b k ≤ squareSum a b := by
  have haR : (1000000 : ℝ) ≤ a := by exact_mod_cast ha.le
  have haq : (0 : ℝ) < a := by linarith only [haR]
  have habR : (a:ℝ) ≤ b := by exact_mod_cast hab.le
  have hbq : (0 : ℝ) < b := haq.trans_le habR
  have hA := log_lower haR
  have hB := hA.trans (Real.log_le_log haq habR)
  have hLogA : 0 < log (a:ℝ) := by linarith only [hA]
  have hLogBPos : 0 < log (b:ℝ) := by linarith only [hB]
  have hstep₁ := logStep haq habR
  have hstep₂ := logStep hLogA (Real.log_le_log haq habR)
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hstep : ((b:ℝ)-a)/(b*k) ≤ log (log (b:ℝ))-log (log (a:ℝ)) := by
    rw [← div_div]
    apply (div_le_div_of_nonneg_left (div_nonneg (sub_nonneg.mpr habR) hbq.le) hLogBPos hLogB).trans
    exact (div_le_div_of_nonneg_right hstep₁ hLogBPos.le).trans hstep₂
  have hSqrt : (1000 : ℝ) ≤ √(a:ℝ) := Real.le_sqrt_of_sq_le
    ((by norm_num : (1000:ℝ)^2 ≤ 1000000).trans haR)
  have hupper : (2 : ℝ)/(√(a:ℝ)*log (a:ℝ)) ≤ 2/13000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by
        calc
          (13000 : ℝ) = 1000 * 13 := by norm_num
          _ ≤ _ := mul_le_mul hSqrt hA (by norm_num) (Real.sqrt_nonneg _))
  have hlower : (2.964e-6 : ℝ)/log (b:ℝ) ≤ 2.964e-6/13 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB
  have hu := (data a ha (hab.le.trans hb)).2
  have hl := (data b (ha.trans hab) hb).1
  have hmass := sumBelow_increment hab.le
  have hsum : ((b:ℝ)-a)/(b*k) - 2/13000 - 2.964e-6/13 ≤
      ∑ p ∈ (Ico a b).filter Nat.Prime, 1 / (p : ℝ) := by
    rw [← hmass]
    linarith only [hstep, hupper, hlower, hu, hl]
  unfold bound squareSum
  apply (div_le_div_of_nonneg_right hsum hbq.le).trans
  rw [sum_div]
  apply sum_le_sum
  intro p hp
  have hPrime := (mem_filter.mp hp).2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hPrime.pos
  have hpb : (p : ℝ) ≤ b := by
    exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).2.le
  have hr := div_le_div_of_nonneg_left (show 0 ≤ (1 : ℝ) / p by positivity) hp0 hpb
  exact hr.trans_eq (by ring)

end MertensOuterSquare

end

section

namespace MertensOuterSquare

abbrev H : ℕ := 8331970

private theorem row0 (data : enclosure) : (99591641307313 / 14396535562545500000000 : ℝ) ≤ squareSum 1000001 1125002 := by
  have hil := interval_lower (a := 1000001) (b := 1125002) (k := 14) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial0 (data : enclosure) : (99591641307313 / 14396535562545500000000 : ℝ) ≤ squareSum 1000001 1125002 := by
  exact row0 data

private theorem row1 (data : enclosure) : (1721262394403 / 300340168947000000000 : ℝ) ≤ squareSum 1125002 1265628 := by
  have hil := interval_lower (a := 1125002) (b := 1265628) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial1 (data : enclosure) : (240402574283263376976889 / 19005968892775424858789400000000 : ℝ) ≤ squareSum 1000001 1265628 := by
  rw [squareSum_union (b := 1125002) (by decide) (by decide)]
  have h := add_le_add (partial0 data) (row1 data)
  norm_num at h ⊢
  exact h

private theorem row2 (data : enclosure) : (12586710852683 / 2470768906398000000000 : ℝ) ≤ squareSum 1265628 1423832 := by
  have hil := interval_lower (a := 1265628) (b := 1423832) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial2 (data : enclosure) : (106820748780201865875717073024533049 / 6020430381568864538636014027717254000000000 : ℝ) ≤ squareSum 1000001 1423832 := by
  rw [squareSum_union (b := 1265628) (by decide) (by decide)]
  have h := add_le_add (partial1 data) (row2 data)
  norm_num at h ⊢
  exact h

private theorem row3 (data : enclosure) : (28320180292981 / 6254141603151000000000 : ℝ) ≤ squareSum 1423832 1601812 := by
  have hil := interval_lower (a := 1423832) (b := 1601812) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial3 (data : enclosure) : (21501840073676219613578846890998720709394636707 / 965451900467797054055687044876207986679576086000000000 : ℝ) ≤ squareSum 1000001 1601812 := by
  rw [squareSum_union (b := 1423832) (by decide) (by decide)]
  have h := add_le_add (partial2 data) (row3 data)
  norm_num at h ⊢
  exact h

private theorem row4 (data : enclosure) : (127440485567303 / 31661609435829750000000 : ℝ) ≤ squareSum 1601812 1802039 := by
  have hil := interval_lower (a := 1601812) (b := 1802039) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial4 (data : enclosure) : (16488626083115913534257714097005675872739106598377312670127 / 627030994906481391482418473047436338944870853399904608561200000000 : ℝ) ≤ squareSum 1000001 1802039 := by
  rw [squareSum_union (b := 1601812) (by decide) (by decide)]
  have h := add_le_add (partial3 data) (row4 data)
  norm_num at h ⊢
  exact h

private theorem row5 (data : enclosure) : (23895050387573 / 6678621563958500000000 : ℝ) ≤ squareSum 1802039 2027294 := by
  have hil := interval_lower (a := 1802039) (b := 2027294) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial5 (data : enclosure) : (96234023797389938785719528896419013941817586157471197511391902505159767 / 3221309787579060767869682279400031355048429908188825764510548686508854000000000 : ℝ) ≤ squareSum 1000001 2027294 := by
  rw [squareSum_union (b := 1802039) (by decide) (by decide)]
  have h := add_le_add (partial4 data) (row5 data)
  norm_num at h ⊢
  exact h

private theorem row6 (data : enclosure) : (80645835495281 / 25357896809875500000000 : ℝ) ≤ squareSum 2027294 2280706 := by
  have hil := interval_lower (a := 2027294) (b := 2280706) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial6 (data : enclosure) : (27693104248838531242464143207759665532190221039315747203800367976507306687319308687 / 837801448062274765126206909773454444803048761647861417517521486577343544327029617200000000 : ℝ) ≤ squareSum 1000001 2280706 := by
  rw [squareSum_union (b := 2027294) (by decide) (by decide)]
  have h := add_le_add (partial5 data) (row6 data)
  norm_num at h ⊢
  exact h

private theorem row7 (data : enclosure) : (36290690747543 / 12837442764948750000000 : ℝ) ≤ squareSum 2280706 2565795 := by
  have hil := interval_lower (a := 2280706) (b := 2565795) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial7 (data : enclosure) : (7329782222938184483264574584109941505107019079233463987812864042035607703231300905916225149389 / 204277837376840173386482575955394538411549869608022635954387418251597160870909673250106349290000000000 : ℝ) ≤ squareSum 1000001 2565795 := by
  rw [squareSum_union (b := 2280706) (by decide) (by decide)]
  have h := add_le_add (partial6 data) (row7 data)
  norm_num at h ⊢
  exact h

private theorem row8 (data : enclosure) : (392567410127 / 156224957070000000000 : ℝ) ≤ squareSum 2565795 2886520 := by
  have hil := interval_lower (a := 2565795) (b := 2886520) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial8 (data : enclosure) : (662741827695037258795171540065164466612356230930320258501898404023266066161860622581004863862901 / 17261477258342994651157777668230838495775963981877912738145736842259960093591867389633986515005000000000 : ℝ) ≤ squareSum 1000001 2886520 := by
  rw [squareSum_union (b := 2565795) (by decide) (by decide)]
  have h := add_le_add (partial7 data) (row8 data)
  norm_num at h ⊢
  exact h

private theorem row9 (data : enclosure) : (9568840715503 / 4283983883114000000000 : ℝ) ≤ squareSum 2886520 3247336 := by
  have hil := interval_lower (a := 2886520) (b := 3247336) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial9 (data : enclosure) : (231103664223878212910324724193255405527934227891189915171342588278114657454336056859208459855156789057736633 / 5688299259498478829151248323925401530281423758897841702910062922273045872091412840594980952441464009778890000000000 : ℝ) ≤ squareSum 1000001 3247336 := by
  rw [squareSum_union (b := 2886520) (by decide) (by decide)]
  have h := add_le_add (partial8 data) (row9 data)
  norm_num at h ⊢
  exact h

private theorem row10 (data : enclosure) : (40311379844393 / 21687680281338500000000 : ℝ) ≤ squareSum 3247336 3653254 := by
  have hil := interval_lower (a := 3247336) (b := 3653254) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial10 (data : enclosure) : (806370088254076905300252795500823917785069311974674345268276211199877157111197239781018167491703485578412858415386767237 / 18979387028396546238741497126922912129375447208377520267084454057274681378023816695400755070211805979085270675442806810000000000 : ℝ) ≤ squareSum 1000001 3653254 := by
  rw [squareSum_union (b := 3247336) (by decide) (by decide)]
  have h := add_le_add (partial9 data) (row10 data)
  norm_num at h ⊢
  exact h

private theorem row11 (data : enclosure) : (6976957860073 / 4222842106980250000000 : ℝ) ≤ squareSum 3653254 4109911 := by
  have hil := interval_lower (a := 3653254) (b := 4109911) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial11 (data : enclosure) : (495443709393345482665936744017217850802108655862311267731660504553821846667973889202378641376153819538801493167925816062197557677 / 11224670663938615210464512722604173819506451814563499969010141478644528723853728179401551958313783240693107269866640715898512410000000000 : ℝ) ≤ squareSum 1000001 4109911 := by
  rw [squareSum_union (b := 3653254) (by decide) (by decide)]
  have h := add_le_add (partial10 data) (row11 data)
  norm_num at h ⊢
  exact h

private theorem row12 (data : enclosure) : (2040759665007 / 1389579055962500000000 : ℝ) ≤ squareSum 4109911 4623650 := by
  have hil := interval_lower (a := 4109911) (b := 4623650) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial12 (data : enclosure) : (60632009982980394462788435737637313807274946149982022440108585885002384662025715463021899148956616878651953331133067208257607178761562901 / 1329432539074007160980764614547954697692054820384329290087109345960658689811069973021000844529389309094752347261200283764706587653602450000000000 : ℝ) ≤ squareSum 1000001 4623650 := by
  rw [squareSum_union (b := 4109911) (by decide) (by decide)]
  have h := add_le_add (partial11 data) (row12 data)
  norm_num at h ⊢
  exact h

private theorem row13 (data : enclosure) : (114792857734213 / 87934324992959250000000 : ℝ) ≤ squareSum 4623650 5201607 := by
  have hil := interval_lower (a := 4623650) (b := 5201607) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial13 (data : enclosure) : (62498509756637079433503754004726726139394556164222934146746850413264615696944233539897257342221226614194294521530184851097903126384354317028209876087 / 1332225104810811881441875309920048524356141156190506002563170200445141690214795532023733665818509172209038301089121003460725204677567035351272348150000000000 : ℝ) ≤ squareSum 1000001 5201607 := by
  rw [squareSum_union (b := 4623650) (by decide) (by decide)]
  have h := add_le_add (partial12 data) (row13 data)
  norm_num at h ⊢
  exact h

private theorem row14 (data : enclosure) : (16142729741909 / 13911485602976000000000 : ℝ) ≤ squareSum 5201607 5851808 := by
  have hil := interval_lower (a := 5201607) (b := 5851808) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial14 (data : enclosure) : (35658083266999885045952794937376770145057314680800733312148292170515649523783046006438103438494360078959425771704384821390525787596292234006792038911560687267 / 741744591591243181177640749624562279684774328599833954702395389316805280153187009556221133977908987117979661087964025467968180450177886194042892426650850400000000000 : ℝ) ≤ squareSum 1000001 5851808 := by
  rw [squareSum_union (b := 5201607) (by decide) (by decide)]
  have h := add_le_add (partial13 data) (row14 data)
  norm_num at h ⊢
  exact h

private theorem row15 (data : enclosure) : (29056948982163 / 28170766904296250000000 : ℝ) ≤ squareSum 5851808 6583285 := by
  have hil := interval_lower (a := 5851808) (b := 6583285) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial15 (data : enclosure) : (63142669952264759869171919587231561953111671022054470683938781674842796620508557897104114220451492852014018575619269259692740760024896842389196770973262957664092679777603 / 1285877784137805042448840834876876650221963617488346918515284677659608491768427829118431243073923622914972265683424927753412952153591174816380752905483891131887413909600000000000 : ℝ) ≤ squareSum 1000001 6583285 := by
  rw [squareSum_union (b := 5851808) (by decide) (by decide)]
  have h := add_le_add (partial14 data) (row15 data)
  norm_num at h ⊢
  exact h

private theorem row16 (data : enclosure) : (40861302720941 / 44567038092213000000000 : ℝ) ≤ squareSum 6583285 7406196 := by
  have hil := interval_lower (a := 6583285) (b := 7406196) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial16 (data : enclosure) : (1500065106439772077702338294403448198440347689461310021073565323058932078584649572552187094781168856094584524046444910572408352186477178829034149379085515526987515550247228205571449 / 29988364305389849645268717385266586550631285987513633037209068658881982573935995872328972850319566263278366705137431847618666944660778797198004730795515097925732831175094643456800000000000 : ℝ) ≤ squareSum 1000001 7406196 := by
  rw [squareSum_union (b := 6583285) (by decide) (by decide)]
  have h := add_le_add (partial15 data) (row16 data)
  norm_num at h ⊢
  exact h

private theorem row17 (data : enclosure) : (183875887384489 / 225620657420733250000000 : ℝ) ≤ squareSum 7406196 8331971 := by
  have hil := interval_lower (a := 7406196) (b := 8331971) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial17 (data : enclosure) : (105833788488217374840982557105646359081107863217943252390680559600542287790835261706551242965553348448523055692205569881043524282940070214094024421962225629791562539625576965369619944859507206209 / 2081844452170617998303818128085053528164771564649572365390180235146893593882630264442956249223328312846958376135229393014372590590970479584671753023815283984737024969402082518739340159006368800000000000 : ℝ) ≤ squareSum 1000001 8331971 := by
  rw [squareSum_union (b := 7406196) (by decide) (by decide)]
  have h := add_le_add (partial16 data) (row17 data)
  norm_num at h ⊢
  exact h

theorem outer_lower (data : enclosure) :
    (5e-8 : ℝ) ≤ squareSum 1000001 (H+1) := by
  calc
    _ ≤ (105833788488217374840982557105646359081107863217943252390680559600542287790835261706551242965553348448523055692205569881043524282940070214094024421962225629791562539625576965369619944859507206209 / 2081844452170617998303818128085053528164771564649572365390180235146893593882630264442956249223328312846958376135229393014372590590970479584671753023815283984737024969402082518739340159006368800000000000 : ℝ) := by norm_num
    _ ≤ _ := partial17 data

end MertensOuterSquare

end

section

open Finset Real

namespace MertensSquareBudget

def scale : ℕ := 10^18

def basis : ℕ :=
  0x3bfd01c99d32f9bf2d7478a137ab39c4e570e9600c1a386143cf5bee514292077e2ca340a92232423c5b7b0e2427b3516a021b0ab4a017e1e72506c07f1cff615d0c48c8de5c25f386cbe1e2813d21eafe9f512ebb987a0b6b33bcfb7c0eb473afd46cebed88592f41b76b8621cacb3f191e5f4c38a974fb911d791d690befc93f8efa7bfbffe5f01a2df53aedb7c4e15e8ae3dcd429d22eb375917a5fe24244405b0a514d0da596270aa98ec86085e894c17a00

set_option maxRecDepth 8192 in
theorem basis_certificate :
    (List.range 1001).all (fun k => decide (k+1 ∣ basis)) = true := by
  decide +kernel

theorem dvd_basis {p : ℕ} (hp : 0 < p) (hcap : p ≤ 1001) : p ∣ basis := by
  have hm : p-1 ∈ List.range 1001 := List.mem_range.mpr (by omega)
  have ht := List.all_eq_true.mp basis_certificate (p-1) hm
  have he : (p-1)+1 ∣ basis := of_decide_eq_true ht
  simpa only [Nat.sub_add_cancel hp] using he

theorem prime_of_coprime {p : ℕ} (hp : 2 ≤ p) (hcap : p ≤ 1000000)
    (h : p.Coprime basis) : p.Prime := by
  by_contra hp'
  have hsmall := Nat.minFac_sq_le_self (by omega : 0 < p) hp'
  have hprime := Nat.minFac_prime (by omega : p ≠ 1)
  have hcap' : p.minFac ≤ 1001 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    norm_num at hh
    omega
  have hd : p.minFac ∣ basis := dvd_basis hprime.pos hcap'
  have hc := Nat.dvd_gcd (Nat.minFac_dvd p) hd
  rw [Nat.coprime_iff_gcd_eq_one.mp h] at hc
  exact hprime.not_dvd_one hc

def charge (p : ℕ) : ℕ :=
  if p.Coprime basis then scale / p^2 else 0

def scan (a : ℕ) : ℕ → ℕ → ℕ
  | 0, total => total
  | len+1, total => scan a len (total + charge (a+len))

theorem scan_sum (a len total : ℕ) :
    scan a len total = total + ∑ p ∈ range len, charge (a+p) := by
  induction len generalizing total with
  | zero => simp [scan]
  | succ len ih =>
    simp only [scan, ih, sum_range_succ]
    omega

theorem scan_Ico {a b total next : ℕ} (_hab : a ≤ b)
    (h : scan a (b-a) total = next) :
    total + ∑ p ∈ Ico a b, charge p = next := by
  rw [scan_sum] at h
  rw [sum_Ico_eq_sum_range]
  simpa only [Nat.add_comm] using h

def BlockSum (a b total : ℕ) : Prop :=
  ∑ p ∈ Ico a b, charge p = total

theorem joinBlock {a b c lo hi : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (lhs : BlockSum a b lo) (rhs : BlockSum b c hi) :
    BlockSum a c (lo + hi) := by
  unfold BlockSum at lhs rhs ⊢
  rw [← Ico_union_Ico_eq_Ico hab hbc, sum_union (Ico_disjoint_Ico_consecutive a b c), lhs, rhs]

def treeScan : ℕ → ℕ → ℕ → ℕ
  | 0, a, len => scan a len 0
  | depth+1, a, len =>
    if len ≤ 1 then scan a len 0
    else treeScan depth a (len/2) +
      treeScan depth (a + len/2) (len - len/2)

theorem treeScan_eq (depth a len : ℕ) :
    treeScan depth a len = ∑ p ∈ Ico a (a+len), charge p := by
  induction depth generalizing a len with
  | zero =>
    have h := scan_Ico (a := a) (b := a+len) (total := 0)
      (by omega) (next := scan a len 0) (by simp)
    simpa [treeScan] using h.symm
  | succ depth ih =>
    rw [treeScan]
    split
    · have h := scan_Ico (a := a) (b := a+len) (total := 0)
        (by omega) (next := scan a len 0) (by simp)
      simpa using h.symm
    · rw [ih, ih]
      have hab : a ≤ a + len / 2 := by omega
      have hbc : a + len / 2 ≤ a + len := by omega
      have heq : a + len/2 + (len - len/2) = a + len := by omega
      rw [heq, ← sum_union (Ico_disjoint_Ico_consecutive a (a+len/2) (a+len))]
      rw [Ico_union_Ico_eq_Ico hab hbc]

theorem checkBlock {a b total : ℕ} (hab : a ≤ b)
    (h : treeScan 11 a (b-a) = total) : BlockSum a b total := by
  rw [treeScan_eq, show a+(b-a)=b by omega] at h
  exact h

abbrev Tail (a total : ℕ) : Prop := BlockSum a 1000001 total

theorem tail_empty : Tail 1000001 0 := by simp [Tail, BlockSum]

noncomputable def realTail (r : ℕ) : ℝ :=
  ∑ p ∈ (Ioc r 1000000).filter Nat.Prime, 1 / (p : ℝ)^2

theorem realTail_lower {r total : ℕ} (hr : 1002 ≤ r) (h : Tail (r+1) total) :
    (total : ℝ) / (scale : ℝ) ≤ realTail r := by
  change ∑ p ∈ Ico (r+1) 1000001, charge p = total at h
  have hInt : Ico (r+1) 1000001 = Ioc r 1000000 := by
    ext p
    simp only [mem_Ico, mem_Ioc]
    omega
  rw [← h, hInt, Nat.cast_sum, sum_div, realTail, sum_filter]
  apply sum_le_sum
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hp
  have hsc : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  by_cases hc : p.Coprime basis
  · have hp2 : 2 ≤ p := by omega
    have hP := prime_of_coprime hp2 h₂ hc
    rw [charge, ite_eq_left hc, ite_eq_left hP]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hP.pos
    have hf : (↑(scale / p^2 : ℕ) : ℝ) * (p : ℝ)^2 ≤ scale := by
      exact_mod_cast Nat.div_mul_le_self scale (p^2)
    apply (div_le_div_iff₀ hsc (sq_pos_of_pos hp0)).2
    simpa only [one_mul] using hf
  · rw [charge, ite_eq_right hc, Nat.cast_zero, zero_div]
    split <;> positivity

theorem realTail_antitone : Antitone realTail := by
  intro a b hab
  unfold realTail
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ fun _ hp =>
      mem_Ioc.mpr ⟨hab.trans_lt (mem_Ioc.mp hp).1, (mem_Ioc.mp hp).2⟩)
    (fun _ _ _ => by positivity)

theorem norm_budget_grid {y : ℝ} {a b total : ℕ} (hy1 : (a : ℝ) ≤ y) (hy2 : y ≤ b)
    (ha : 0 < a) (hb : 1002 ≤ b) (h : Tail (b+1) total)
    (hnum : (1.00089 : ℝ) ≤ 10.36 * (a : ℝ) * ((total : ℝ) / (scale : ℝ) + 5e-8) + 2.964e-6 * a) :
    1.00089 ≤ 10.36 * y * (realTail ⌊y⌋₊ + 5e-8) + 2.964e-6 * y := by
  have hbFloor : ⌊y⌋₊ ≤ b := by
    have h := Nat.floor_mono (show y ≤ (b : ℝ) from hy2)
    simpa only [Nat.floor_natCast] using h
  have hs := (realTail_lower hb h).trans (realTail_antitone hbFloor)
  have hy : 0 ≤ y := (by positivity : (0 : ℝ) ≤ a).trans hy1
  apply hnum.trans
  gcongr

end MertensSquareBudget

end

section

namespace MertensSquareBudget

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_338001 : BlockSum 338001 340049 1296709128 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_340049 : BlockSum 340049 342097 1418447605 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_342097 : BlockSum 342097 344145 1325269241 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_344145 : BlockSum 344145 346193 1376734884 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_346193 : BlockSum 346193 348241 1360535146 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_348241 : BlockSum 348241 350289 1319944372 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_350289 : BlockSum 350289 352337 1320638679 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_352337 : BlockSum 352337 354385 1353350846 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_354385 : BlockSum 354385 356433 1219509999 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_356433 : BlockSum 356433 358481 1228575910 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_358481 : BlockSum 358481 360529 1199775467 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_360529 : BlockSum 360529 362577 1200686922 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_362577 : BlockSum 362577 364625 1217626036 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_364625 : BlockSum 364625 366673 1204287974 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_366673 : BlockSum 366673 368721 1205952061 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_368721 : BlockSum 368721 370769 1053169371 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_370769 : BlockSum 370769 372817 1106599840 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_372817 : BlockSum 372817 374865 1130552978 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_374865 : BlockSum 374865 376913 1210458672 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_376913 : BlockSum 376913 378961 1064076940 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_378961 : BlockSum 378961 381009 1101347839 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_381009 : BlockSum 381009 383057 1055133051 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_383057 : BlockSum 383057 385105 1105022471 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_385105 : BlockSum 385105 387153 1073313287 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_387153 : BlockSum 387153 389201 1008554322 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_389201 : BlockSum 389201 391249 1096633350 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_391249 : BlockSum 391249 393297 1111120008 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_393297 : BlockSum 393297 395345 1061157141 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_395345 : BlockSum 395345 397393 941877193 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_397393 : BlockSum 397393 399441 1020530127 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_399441 : BlockSum 399441 401489 935505670 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_401489 : BlockSum 401489 403537 919737501 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_403537 : BlockSum 403537 405585 941053261 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_405585 : BlockSum 405585 407633 919465825 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_407633 : BlockSum 407633 409681 970251601 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_409681 : BlockSum 409681 411729 990115508 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_411729 : BlockSum 411729 413777 868933384 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_413777 : BlockSum 413777 415825 987985667 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_415825 : BlockSum 415825 417873 874641775 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_417873 : BlockSum 417873 419921 934724512 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_419921 : BlockSum 419921 421969 857949924 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_421969 : BlockSum 421969 424017 927764105 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_424017 : BlockSum 424017 426065 858100805 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_426065 : BlockSum 426065 428113 849633688 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_428113 : BlockSum 428113 430161 884875251 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_430161 : BlockSum 430161 432209 881848020 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_432209 : BlockSum 432209 434257 868528804 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_434257 : BlockSum 434257 436305 886786175 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_436305 : BlockSum 436305 438353 763453663 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_438353 : BlockSum 438353 440401 818314801 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_440401 : BlockSum 440401 442449 805751871 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_442449 : BlockSum 442449 444497 889884760 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_444497 : BlockSum 444497 446545 750788012 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_446545 : BlockSum 446545 448593 698956719 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_448593 : BlockSum 448593 450641 835919717 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_450641 : BlockSum 450641 452689 764893461 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_452689 : BlockSum 452689 454737 699421891 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_454737 : BlockSum 454737 456785 775087285 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_456785 : BlockSum 456785 458833 711002764 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_458833 : BlockSum 458833 460881 700018391 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_460881 : BlockSum 460881 462929 717160860 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_462929 : BlockSum 462929 464977 757076658 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_464977 : BlockSum 464977 467025 690894677 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_467025 : BlockSum 467025 469073 766842868 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_469073 : BlockSum 469073 471121 732973284 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_471121 : BlockSum 471121 473169 690962559 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_473169 : BlockSum 473169 475217 720522743 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_475217 : BlockSum 475217 477265 718920515 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_477265 : BlockSum 477265 479313 699318750 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_479313 : BlockSum 479313 481361 680431492 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_481361 : BlockSum 481361 483409 678992221 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_483409 : BlockSum 483409 485457 605236448 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_485457 : BlockSum 485457 487505 654773145 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_487505 : BlockSum 487505 489553 678805785 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_489553 : BlockSum 489553 491601 664823472 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_491601 : BlockSum 491601 493649 626297633 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_493649 : BlockSum 493649 495697 682384895 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_495697 : BlockSum 495697 497745 636263573 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_497745 : BlockSum 497745 499793 638986198 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_499793 : BlockSum 499793 501841 621972392 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_501841 : BlockSum 501841 503889 565425574 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_503889 : BlockSum 503889 505937 647190272 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_505937 : BlockSum 505937 507985 587487492 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_507985 : BlockSum 507985 510033 590486914 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_510033 : BlockSum 510033 512081 601151036 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_512081 : BlockSum 512081 514129 596198129 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_514129 : BlockSum 514129 516177 542617020 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_516177 : BlockSum 516177 518225 654280940 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_518225 : BlockSum 518225 520273 556393310 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_520273 : BlockSum 520273 522321 614546800 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_522321 : BlockSum 522321 524369 554933357 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_524369 : BlockSum 524369 526417 575938949 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_526417 : BlockSum 526417 528465 557273958 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_528465 : BlockSum 528465 530513 552849970 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_530513 : BlockSum 530513 532561 545080686 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_532561 : BlockSum 532561 534609 537421963 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_534609 : BlockSum 534609 536657 533194210 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_536657 : BlockSum 536657 538705 529312352 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_538705 : BlockSum 538705 540753 525243482 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_540753 : BlockSum 540753 542801 528027140 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_542801 : BlockSum 542801 544849 510657534 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_544849 : BlockSum 544849 546897 496702608 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_546897 : BlockSum 546897 548945 522908503 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_548945 : BlockSum 548945 550993 522376530 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_550993 : BlockSum 550993 553041 492309496 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_553041 : BlockSum 553041 555089 527722865 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_555089 : BlockSum 555089 557137 491334225 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_557137 : BlockSum 557137 559185 462187211 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_559185 : BlockSum 559185 561233 538521937 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_561233 : BlockSum 561233 563281 464836794 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_563281 : BlockSum 563281 565329 461577735 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_565329 : BlockSum 565329 567377 458413776 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_567377 : BlockSum 567377 569425 482885356 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_569425 : BlockSum 569425 571473 507089230 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_571473 : BlockSum 571473 573521 488145377 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_573521 : BlockSum 573521 575569 442295853 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_575569 : BlockSum 575569 577617 493321688 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_577617 : BlockSum 577617 579665 462863896 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_579665 : BlockSum 579665 581713 459610498 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_581713 : BlockSum 581713 583761 456421524 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_583761 : BlockSum 583761 585809 447353364 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_585809 : BlockSum 585809 587857 496523808 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_587857 : BlockSum 587857 589905 432587131 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_589905 : BlockSum 589905 591953 400919020 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_591953 : BlockSum 591953 594001 452214997 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_594001 : BlockSum 594001 596049 449115563 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_596049 : BlockSum 596049 598097 431999451 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_598097 : BlockSum 598097 600145 409532503 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_600145 : BlockSum 600145 602193 434444723 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_602193 : BlockSum 602193 604241 426032773 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_604241 : BlockSum 604241 606289 423145275 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_606289 : BlockSum 606289 608337 409444718 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_608337 : BlockSum 608337 610385 422924414 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_610385 : BlockSum 610385 612433 433354550 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_612433 : BlockSum 612433 614481 387973282 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_614481 : BlockSum 614481 616529 435489933 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_616529 : BlockSum 616529 618577 409099529 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_618577 : BlockSum 618577 620625 390690383 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_620625 : BlockSum 620625 622673 398481036 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_622673 : BlockSum 622673 624721 385536440 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_624721 : BlockSum 624721 626769 370320427 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_626769 : BlockSum 626769 628817 367900276 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_628817 : BlockSum 628817 630865 362987375 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_630865 : BlockSum 630865 632913 403220518 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_632913 : BlockSum 632913 634961 390608730 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_634961 : BlockSum 634961 637009 383196044 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_637009 : BlockSum 637009 639057 334127007 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_639057 : BlockSum 639057 641105 368543387 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_641105 : BlockSum 641105 643153 351638589 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_643153 : BlockSum 643153 645201 385504709 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_645201 : BlockSum 645201 647249 359175687 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_647249 : BlockSum 647249 649297 373624724 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_649297 : BlockSum 649297 651345 357066787 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_651345 : BlockSum 651345 653393 354798287 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_653393 : BlockSum 653393 655441 375943537 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_655441 : BlockSum 655441 657489 334138197 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_657489 : BlockSum 657489 659537 345917911 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_659537 : BlockSum 659537 661585 371309797 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_661585 : BlockSum 661585 663633 341611734 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_663633 : BlockSum 663633 665681 366701102 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_665681 : BlockSum 665681 667729 332937147 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_667729 : BlockSum 667729 669777 315253544 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_669777 : BlockSum 669777 671825 340059293 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_671825 : BlockSum 671825 673873 357857592 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_673873 : BlockSum 673873 675921 327103242 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_675921 : BlockSum 675921 677969 312099135 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_677969 : BlockSum 677969 680017 362189071 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_680017 : BlockSum 680017 682065 338497701 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_682065 : BlockSum 682065 684113 310724918 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_684113 : BlockSum 684113 686161 334450259 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_686161 : BlockSum 686161 688209 328207988 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_688209 : BlockSum 688209 690257 313672862 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_690257 : BlockSum 690257 692305 313848693 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_692305 : BlockSum 692305 694353 318295062 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_694353 : BlockSum 694353 696401 318512790 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_696401 : BlockSum 696401 698449 320740760 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_698449 : BlockSum 698449 700497 288166867 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_700497 : BlockSum 700497 702545 314925266 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_702545 : BlockSum 702545 704593 315122431 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_704593 : BlockSum 704593 706641 313340623 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_706641 : BlockSum 706641 708689 319483314 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_708689 : BlockSum 708689 710737 301734046 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_710737 : BlockSum 710737 712785 304007625 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_712785 : BlockSum 712785 714833 276773808 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_714833 : BlockSum 714833 716881 310299110 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_716881 : BlockSum 716881 718929 263884559 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_718929 : BlockSum 718929 720977 297097348 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_720977 : BlockSum 720977 723025 293566042 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_723025 : BlockSum 723025 725073 314784962 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_725073 : BlockSum 725073 727121 282608169 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_727121 : BlockSum 727121 729169 284807293 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_729169 : BlockSum 729169 731217 281344390 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_731217 : BlockSum 731217 733265 279789944 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_733265 : BlockSum 733265 735313 296735920 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_735313 : BlockSum 735313 737361 276655674 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_737361 : BlockSum 737361 739409 289752460 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_739409 : BlockSum 739409 741457 257195301 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_741457 : BlockSum 741457 743505 268494124 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_743505 : BlockSum 743505 745553 238131444 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_745553 : BlockSum 745553 747601 269116893 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_747601 : BlockSum 747601 749649 267648718 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_749649 : BlockSum 749649 751697 273268214 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_751697 : BlockSum 751697 753745 270048110 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_753745 : BlockSum 753745 755793 279114010 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_755793 : BlockSum 755793 757841 237418059 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_757841 : BlockSum 757841 759889 270878845 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_759889 : BlockSum 759889 761937 278070963 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_761937 : BlockSum 761937 763985 259369730 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_763985 : BlockSum 763985 766033 266548349 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_766033 : BlockSum 766033 768081 256668506 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_768081 : BlockSum 768081 770129 265425932 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_770129 : BlockSum 770129 772177 257283848 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_772177 : BlockSum 772177 774225 255889491 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_774225 : BlockSum 774225 776273 236248746 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_776273 : BlockSum 776273 778321 246587499 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_778321 : BlockSum 778321 780369 243699514 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_780369 : BlockSum 780369 782417 268591160 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_782417 : BlockSum 782417 784465 241087729 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_784465 : BlockSum 784465 786513 239886758 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_786513 : BlockSum 786513 788561 251497141 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_788561 : BlockSum 788561 790609 235776537 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_790609 : BlockSum 790609 792657 252105678 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_792657 : BlockSum 792657 794705 246034891 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_794705 : BlockSum 794705 796753 233717359 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_796753 : BlockSum 796753 798801 246695928 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_798801 : BlockSum 798801 800849 237550958 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_800849 : BlockSum 800849 802897 220850363 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_802897 : BlockSum 802897 804945 233612690 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_804945 : BlockSum 804945 806993 229419743 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_806993 : BlockSum 806993 809041 215974186 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_809041 : BlockSum 809041 811089 242322739 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_811089 : BlockSum 811089 813137 227445492 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_813137 : BlockSum 813137 815185 221774885 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_815185 : BlockSum 815185 817233 229651608 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_817233 : BlockSum 817233 819281 209103253 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_819281 : BlockSum 819281 821329 239285544 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_821329 : BlockSum 821329 823377 233624043 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_823377 : BlockSum 823377 825425 235405405 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_825425 : BlockSum 825425 827473 219624665 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_827473 : BlockSum 827473 829521 206886335 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_829521 : BlockSum 829521 831569 218904096 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_831569 : BlockSum 831569 833617 232281793 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_833617 : BlockSum 833617 835665 200966316 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_835665 : BlockSum 835665 837713 208573993 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_837713 : BlockSum 837713 839761 207538261 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_839761 : BlockSum 839761 841809 207956723 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_841809 : BlockSum 841809 843857 221021641 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_843857 : BlockSum 843857 845905 201749117 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_845905 : BlockSum 845905 847953 210510669 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_847953 : BlockSum 847953 850001 205340799 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_850001 : BlockSum 850001 852049 208503404 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_852049 : BlockSum 852049 854097 199242956 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_854097 : BlockSum 854097 856145 199650940 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_856145 : BlockSum 856145 858193 210970403 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_858193 : BlockSum 858193 860241 193705063 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_860241 : BlockSum 860241 862289 219736586 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_862289 : BlockSum 862289 864337 199907140 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_864337 : BlockSum 864337 866385 204316797 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_866385 : BlockSum 866385 868433 204670477 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_868433 : BlockSum 868433 870481 209006813 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_870481 : BlockSum 870481 872529 189576232 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_872529 : BlockSum 872529 874577 178220750 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_874577 : BlockSum 874577 876625 212613852 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_876625 : BlockSum 876625 878673 188239911 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_878673 : BlockSum 878673 880721 204170989 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_880721 : BlockSum 880721 882769 190374055 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_882769 : BlockSum 882769 884817 186927675 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_884817 : BlockSum 884817 886865 194969449 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_886865 : BlockSum 886865 888913 191538280 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_888913 : BlockSum 888913 890961 178040674 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_890961 : BlockSum 890961 893009 193568084 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_893009 : BlockSum 893009 895057 188924493 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_895057 : BlockSum 895057 897105 184330070 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_897105 : BlockSum 897105 899153 182258548 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_899153 : BlockSum 899153 901201 178929380 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_901201 : BlockSum 901201 903249 173226661 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_903249 : BlockSum 903249 905297 187087471 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_905297 : BlockSum 905297 907345 187464285 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_907345 : BlockSum 907345 909393 203589791 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_909393 : BlockSum 909393 911441 178552907 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_911441 : BlockSum 911441 913489 170557148 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_913489 : BlockSum 913489 915537 159002313 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_915537 : BlockSum 915537 917585 177372637 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_917585 : BlockSum 917585 919633 184889076 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_919633 : BlockSum 919633 921681 174603764 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_921681 : BlockSum 921681 923729 180875396 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_923729 : BlockSum 923729 925777 187096843 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_925777 : BlockSum 925777 927825 168818939 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_927825 : BlockSum 927825 929873 175003129 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_929873 : BlockSum 929873 931921 160400724 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_931921 : BlockSum 931921 933969 171194840 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_933969 : BlockSum 933969 936017 173888112 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_936017 : BlockSum 936017 938065 169680450 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_938065 : BlockSum 938065 940113 158749041 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_940113 : BlockSum 940113 942161 178376968 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_942161 : BlockSum 942161 944209 167494026 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_944209 : BlockSum 944209 946257 160051233 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_946257 : BlockSum 946257 948305 159351553 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_948305 : BlockSum 948305 950353 159768113 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_950353 : BlockSum 950353 952401 169047863 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_952401 : BlockSum 952401 954449 158412618 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_954449 : BlockSum 954449 956497 158836722 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_956497 : BlockSum 956497 958545 153767245 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_958545 : BlockSum 958545 960593 155308072 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_960593 : BlockSum 960593 962641 173031177 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_962641 : BlockSum 962641 964689 161527662 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_964689 : BlockSum 964689 966737 160845411 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_966737 : BlockSum 966737 968785 153740263 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_968785 : BlockSum 968785 970833 156295198 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_970833 : BlockSum 970833 972881 170478500 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_972881 : BlockSum 972881 974929 156020830 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_974929 : BlockSum 974929 976977 150145303 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_976977 : BlockSum 976977 979025 149495385 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_979025 : BlockSum 979025 981073 142632609 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_981073 : BlockSum 981073 983121 148274018 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_983121 : BlockSum 983121 985169 151785624 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_985169 : BlockSum 985169 987217 163472763 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_987217 : BlockSum 987217 989265 132081849 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_989265 : BlockSum 989265 991313 155001375 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_991313 : BlockSum 991313 993361 149286400 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_993361 : BlockSum 993361 995409 148657654 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_995409 : BlockSum 995409 997457 156097779 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_997457 : BlockSum 997457 999505 146446893 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_999505 : BlockSum 999505 1000001 32016084 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_338001 : BlockSum 338001 1000001 148426458187 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_338001 block_340049) (joinBlock (by decide) (by decide) block_342097 (joinBlock (by decide) (by decide) block_344145 block_346193))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_348241 block_350289) (joinBlock (by decide) (by decide) block_352337 (joinBlock (by decide) (by decide) block_354385 block_356433)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_358481 block_360529) (joinBlock (by decide) (by decide) block_362577 (joinBlock (by decide) (by decide) block_364625 block_366673))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_368721 block_370769) (joinBlock (by decide) (by decide) block_372817 (joinBlock (by decide) (by decide) block_374865 block_376913))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_378961 block_381009) (joinBlock (by decide) (by decide) block_383057 (joinBlock (by decide) (by decide) block_385105 block_387153))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_389201 block_391249) (joinBlock (by decide) (by decide) block_393297 (joinBlock (by decide) (by decide) block_395345 block_397393)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_399441 block_401489) (joinBlock (by decide) (by decide) block_403537 (joinBlock (by decide) (by decide) block_405585 block_407633))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_409681 block_411729) (joinBlock (by decide) (by decide) block_413777 (joinBlock (by decide) (by decide) block_415825 block_417873)))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_419921 block_421969) (joinBlock (by decide) (by decide) block_424017 (joinBlock (by decide) (by decide) block_426065 block_428113))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_430161 block_432209) (joinBlock (by decide) (by decide) block_434257 (joinBlock (by decide) (by decide) block_436305 block_438353)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_440401 block_442449) (joinBlock (by decide) (by decide) block_444497 (joinBlock (by decide) (by decide) block_446545 block_448593))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_450641 block_452689) (joinBlock (by decide) (by decide) block_454737 (joinBlock (by decide) (by decide) block_456785 block_458833))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_460881 block_462929) (joinBlock (by decide) (by decide) block_464977 (joinBlock (by decide) (by decide) block_467025 block_469073))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_471121 block_473169) (joinBlock (by decide) (by decide) block_475217 (joinBlock (by decide) (by decide) block_477265 block_479313)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_481361 block_483409) (joinBlock (by decide) (by decide) block_485457 (joinBlock (by decide) (by decide) block_487505 block_489553))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_491601 (joinBlock (by decide) (by decide) block_493649 block_495697)) (joinBlock (by decide) (by decide) block_497745 (joinBlock (by decide) (by decide) block_499793 block_501841))))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_503889 block_505937) (joinBlock (by decide) (by decide) block_507985 (joinBlock (by decide) (by decide) block_510033 block_512081))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_514129 block_516177) (joinBlock (by decide) (by decide) block_518225 (joinBlock (by decide) (by decide) block_520273 block_522321)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_524369 block_526417) (joinBlock (by decide) (by decide) block_528465 (joinBlock (by decide) (by decide) block_530513 block_532561))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_534609 block_536657) (joinBlock (by decide) (by decide) block_538705 (joinBlock (by decide) (by decide) block_540753 block_542801))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_544849 block_546897) (joinBlock (by decide) (by decide) block_548945 (joinBlock (by decide) (by decide) block_550993 block_553041))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_555089 block_557137) (joinBlock (by decide) (by decide) block_559185 (joinBlock (by decide) (by decide) block_561233 block_563281)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_565329 block_567377) (joinBlock (by decide) (by decide) block_569425 (joinBlock (by decide) (by decide) block_571473 block_573521))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_575569 block_577617) (joinBlock (by decide) (by decide) block_579665 (joinBlock (by decide) (by decide) block_581713 block_583761)))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_585809 block_587857) (joinBlock (by decide) (by decide) block_589905 (joinBlock (by decide) (by decide) block_591953 block_594001))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_596049 block_598097) (joinBlock (by decide) (by decide) block_600145 (joinBlock (by decide) (by decide) block_602193 block_604241)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_606289 block_608337) (joinBlock (by decide) (by decide) block_610385 (joinBlock (by decide) (by decide) block_612433 block_614481))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_616529 block_618577) (joinBlock (by decide) (by decide) block_620625 (joinBlock (by decide) (by decide) block_622673 block_624721))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_626769 block_628817) (joinBlock (by decide) (by decide) block_630865 (joinBlock (by decide) (by decide) block_632913 block_634961))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_637009 block_639057) (joinBlock (by decide) (by decide) block_641105 (joinBlock (by decide) (by decide) block_643153 block_645201)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_647249 block_649297) (joinBlock (by decide) (by decide) block_651345 (joinBlock (by decide) (by decide) block_653393 block_655441))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_657489 (joinBlock (by decide) (by decide) block_659537 block_661585)) (joinBlock (by decide) (by decide) block_663633 (joinBlock (by decide) (by decide) block_665681 block_667729)))))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_669777 block_671825) (joinBlock (by decide) (by decide) block_673873 (joinBlock (by decide) (by decide) block_675921 block_677969))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_680017 block_682065) (joinBlock (by decide) (by decide) block_684113 (joinBlock (by decide) (by decide) block_686161 block_688209)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_690257 block_692305) (joinBlock (by decide) (by decide) block_694353 (joinBlock (by decide) (by decide) block_696401 block_698449))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_700497 block_702545) (joinBlock (by decide) (by decide) block_704593 (joinBlock (by decide) (by decide) block_706641 block_708689))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_710737 block_712785) (joinBlock (by decide) (by decide) block_714833 (joinBlock (by decide) (by decide) block_716881 block_718929))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_720977 block_723025) (joinBlock (by decide) (by decide) block_725073 (joinBlock (by decide) (by decide) block_727121 block_729169)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_731217 block_733265) (joinBlock (by decide) (by decide) block_735313 (joinBlock (by decide) (by decide) block_737361 block_739409))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_741457 block_743505) (joinBlock (by decide) (by decide) block_745553 (joinBlock (by decide) (by decide) block_747601 block_749649)))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_751697 block_753745) (joinBlock (by decide) (by decide) block_755793 (joinBlock (by decide) (by decide) block_757841 block_759889))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_761937 block_763985) (joinBlock (by decide) (by decide) block_766033 (joinBlock (by decide) (by decide) block_768081 block_770129)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_772177 block_774225) (joinBlock (by decide) (by decide) block_776273 (joinBlock (by decide) (by decide) block_778321 block_780369))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_782417 block_784465) (joinBlock (by decide) (by decide) block_786513 (joinBlock (by decide) (by decide) block_788561 block_790609))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_792657 block_794705) (joinBlock (by decide) (by decide) block_796753 (joinBlock (by decide) (by decide) block_798801 block_800849))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_802897 block_804945) (joinBlock (by decide) (by decide) block_806993 (joinBlock (by decide) (by decide) block_809041 block_811089)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_813137 block_815185) (joinBlock (by decide) (by decide) block_817233 (joinBlock (by decide) (by decide) block_819281 block_821329))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_823377 (joinBlock (by decide) (by decide) block_825425 block_827473)) (joinBlock (by decide) (by decide) block_829521 (joinBlock (by decide) (by decide) block_831569 block_833617))))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_835665 block_837713) (joinBlock (by decide) (by decide) block_839761 (joinBlock (by decide) (by decide) block_841809 block_843857))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_845905 block_847953) (joinBlock (by decide) (by decide) block_850001 (joinBlock (by decide) (by decide) block_852049 block_854097)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_856145 block_858193) (joinBlock (by decide) (by decide) block_860241 (joinBlock (by decide) (by decide) block_862289 block_864337))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_866385 block_868433) (joinBlock (by decide) (by decide) block_870481 (joinBlock (by decide) (by decide) block_872529 block_874577))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_876625 block_878673) (joinBlock (by decide) (by decide) block_880721 (joinBlock (by decide) (by decide) block_882769 block_884817))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_886865 block_888913) (joinBlock (by decide) (by decide) block_890961 (joinBlock (by decide) (by decide) block_893009 block_895057)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_897105 block_899153) (joinBlock (by decide) (by decide) block_901201 (joinBlock (by decide) (by decide) block_903249 block_905297))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_907345 block_909393) (joinBlock (by decide) (by decide) block_911441 (joinBlock (by decide) (by decide) block_913489 block_915537)))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_917585 block_919633) (joinBlock (by decide) (by decide) block_921681 (joinBlock (by decide) (by decide) block_923729 block_925777))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_927825 block_929873) (joinBlock (by decide) (by decide) block_931921 (joinBlock (by decide) (by decide) block_933969 block_936017)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_938065 block_940113) (joinBlock (by decide) (by decide) block_942161 (joinBlock (by decide) (by decide) block_944209 block_946257))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_948305 block_950353) (joinBlock (by decide) (by decide) block_952401 (joinBlock (by decide) (by decide) block_954449 block_956497))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_958545 block_960593) (joinBlock (by decide) (by decide) block_962641 (joinBlock (by decide) (by decide) block_964689 block_966737))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_968785 block_970833) (joinBlock (by decide) (by decide) block_972881 (joinBlock (by decide) (by decide) block_974929 block_976977)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_979025 block_981073) (joinBlock (by decide) (by decide) block_983121 (joinBlock (by decide) (by decide) block_985169 block_987217))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_989265 (joinBlock (by decide) (by decide) block_991313 block_993361)) (joinBlock (by decide) (by decide) block_995409 (joinBlock (by decide) (by decide) block_997457 block_999505)))))))))

theorem tail_338001 : Tail 338001 148426458187 :=
  joinBlock (by decide) (by decide) segment_338001 tail_empty

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_276347 : BlockSum 276347 278395 2053924358 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_278395 : BlockSum 278395 280443 2011266475 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_280443 : BlockSum 280443 282491 2234436000 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_282491 : BlockSum 282491 284539 1952784128 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_284539 : BlockSum 284539 286587 1975116389 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_286587 : BlockSum 286587 288635 1777397649 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_288635 : BlockSum 288635 290683 2109625492 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_290683 : BlockSum 290683 292731 1868271103 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_292731 : BlockSum 292731 294779 1738061144 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_294779 : BlockSum 294779 296827 1885584290 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_296827 : BlockSum 296827 298875 1746936156 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_298875 : BlockSum 298875 300923 1778362908 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_300923 : BlockSum 300923 302971 1733238314 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_302971 : BlockSum 302971 305019 1926301417 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_305019 : BlockSum 305019 307067 1761771728 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_307067 : BlockSum 307067 309115 1654039507 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_309115 : BlockSum 309115 311163 1632456315 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_311163 : BlockSum 311163 313211 1641560047 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_313211 : BlockSum 313211 315259 1681576568 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_315259 : BlockSum 315259 317307 1649430319 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_317307 : BlockSum 317307 319355 1707333099 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_319355 : BlockSum 319355 321403 1646724809 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_321403 : BlockSum 321403 323451 1529541627 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_323451 : BlockSum 323451 325499 1576342114 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_325499 : BlockSum 325499 327547 1528771632 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_327547 : BlockSum 327547 329595 1473084683 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_329595 : BlockSum 329595 331643 1537057786 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_331643 : BlockSum 331643 333691 1427633289 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_333691 : BlockSum 333691 335739 1428116948 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_335739 : BlockSum 335739 337787 1437187812 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_337787 : BlockSum 337787 338001 166414395 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_276347 : BlockSum 276347 338001 52270348501 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_276347 (joinBlock (by decide) (by decide) block_278395 block_280443)) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_282491 block_284539) (joinBlock (by decide) (by decide) block_286587 block_288635))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_290683 block_292731) (joinBlock (by decide) (by decide) block_294779 block_296827)) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_298875 block_300923) (joinBlock (by decide) (by decide) block_302971 block_305019)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_307067 block_309115) (joinBlock (by decide) (by decide) block_311163 block_313211)) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_315259 block_317307) (joinBlock (by decide) (by decide) block_319355 block_321403))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_323451 block_325499) (joinBlock (by decide) (by decide) block_327547 block_329595)) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_331643 block_333691) (joinBlock (by decide) (by decide) block_335739 block_337787)))))

theorem tail_276347 : Tail 276347 200696806688 :=
  joinBlock (by decide) (by decide) segment_276347 tail_338001

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_179981 : BlockSum 179981 182029 4761463266 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_182029 : BlockSum 182029 184077 5224203234 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_184077 : BlockSum 184077 186125 5221857219 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_186125 : BlockSum 186125 188173 4654947430 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_188173 : BlockSum 188173 190221 4749917284 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_190221 : BlockSum 190221 192269 4619983263 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_192269 : BlockSum 192269 194317 4577753809 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_194317 : BlockSum 194317 196365 4297023609 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_196365 : BlockSum 196365 198413 4336805543 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_198413 : BlockSum 198413 200461 4198893743 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_200461 : BlockSum 200461 202509 4014240913 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_202509 : BlockSum 202509 204557 3910813640 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_204557 : BlockSum 204557 206605 4092434733 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_206605 : BlockSum 206605 208653 3988381021 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_208653 : BlockSum 208653 210701 3957632933 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_210701 : BlockSum 210701 212749 3571321409 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_212749 : BlockSum 212749 214797 3763021437 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_214797 : BlockSum 214797 216845 3284041189 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_216845 : BlockSum 216845 218893 3517922382 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_218893 : BlockSum 218893 220941 3659226084 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_220941 : BlockSum 220941 222989 3267186863 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_222989 : BlockSum 222989 225037 3288907634 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_225037 : BlockSum 225037 227085 3191277946 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_227085 : BlockSum 227085 229133 3306033375 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_229133 : BlockSum 229133 231181 3343051114 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_231181 : BlockSum 231181 233229 2894173037 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_233229 : BlockSum 233229 235277 3024449278 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_235277 : BlockSum 235277 237325 2774777883 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_237325 : BlockSum 237325 239373 2798157445 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_239373 : BlockSum 239373 241421 2890051185 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_241421 : BlockSum 241421 243469 2825439714 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_243469 : BlockSum 243469 245517 2827876056 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_245517 : BlockSum 245517 247565 2731649962 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_247565 : BlockSum 247565 249613 2880749668 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_249613 : BlockSum 249613 251661 2577457078 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_251661 : BlockSum 251661 253709 2458678292 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_253709 : BlockSum 253709 255757 2604390595 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_255757 : BlockSum 255757 257805 2366353384 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_257805 : BlockSum 257805 259853 2522788570 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_259853 : BlockSum 259853 261901 2247931340 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_261901 : BlockSum 261901 263949 2386531077 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_263949 : BlockSum 263949 265997 2307477535 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_265997 : BlockSum 265997 268045 2580081692 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_268045 : BlockSum 268045 270093 2168240192 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_270093 : BlockSum 270093 272141 2231941343 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_272141 : BlockSum 272141 274189 2171707288 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_274189 : BlockSum 274189 276237 2191206506 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_276237 : BlockSum 276237 276347 131000839 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_179981 : BlockSum 179981 276347 157391451032 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_179981 (joinBlock (by decide) (by decide) block_182029 block_184077)) (joinBlock (by decide) (by decide) block_186125 (joinBlock (by decide) (by decide) block_188173 block_190221))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_192269 (joinBlock (by decide) (by decide) block_194317 block_196365)) (joinBlock (by decide) (by decide) block_198413 (joinBlock (by decide) (by decide) block_200461 block_202509)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_204557 (joinBlock (by decide) (by decide) block_206605 block_208653)) (joinBlock (by decide) (by decide) block_210701 (joinBlock (by decide) (by decide) block_212749 block_214797))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_216845 (joinBlock (by decide) (by decide) block_218893 block_220941)) (joinBlock (by decide) (by decide) block_222989 (joinBlock (by decide) (by decide) block_225037 block_227085))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_229133 (joinBlock (by decide) (by decide) block_231181 block_233229)) (joinBlock (by decide) (by decide) block_235277 (joinBlock (by decide) (by decide) block_237325 block_239373))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_241421 (joinBlock (by decide) (by decide) block_243469 block_245517)) (joinBlock (by decide) (by decide) block_247565 (joinBlock (by decide) (by decide) block_249613 block_251661)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_253709 (joinBlock (by decide) (by decide) block_255757 block_257805)) (joinBlock (by decide) (by decide) block_259853 (joinBlock (by decide) (by decide) block_261901 block_263949))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_265997 (joinBlock (by decide) (by decide) block_268045 block_270093)) (joinBlock (by decide) (by decide) block_272141 (joinBlock (by decide) (by decide) block_274189 block_276237))))))

theorem tail_179981 : Tail 179981 358088257720 :=
  joinBlock (by decide) (by decide) segment_179981 tail_276347

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_139177 : BlockSum 139177 141225 9107491557 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_141225 : BlockSum 141225 143273 8307964513 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_143273 : BlockSum 143273 145321 7877515904 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_145321 : BlockSum 145321 147369 8219231349 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_147369 : BlockSum 147369 149417 7943519158 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_149417 : BlockSum 149417 151465 7689415448 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_151465 : BlockSum 151465 153513 7744297817 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_153513 : BlockSum 153513 155561 6991737796 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_155561 : BlockSum 155561 157609 6974105897 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_157609 : BlockSum 157609 159657 6437000678 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_159657 : BlockSum 159657 161705 6664886410 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_161705 : BlockSum 161705 163753 6382383187 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_163753 : BlockSum 163753 165801 6115167665 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_165801 : BlockSum 165801 167849 5964300718 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_167849 : BlockSum 167849 169897 5678971962 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_169897 : BlockSum 169897 171945 6059599351 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_171945 : BlockSum 171945 173993 5615758977 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_173993 : BlockSum 173993 176041 5289791497 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_176041 : BlockSum 176041 178089 5459300603 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_178089 : BlockSum 178089 179981 5427576359 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_139177 : BlockSum 139177 179981 135950016846 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_139177 block_141225) (joinBlock (by decide) (by decide) block_143273 (joinBlock (by decide) (by decide) block_145321 block_147369))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_149417 block_151465) (joinBlock (by decide) (by decide) block_153513 (joinBlock (by decide) (by decide) block_155561 block_157609)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_159657 block_161705) (joinBlock (by decide) (by decide) block_163753 (joinBlock (by decide) (by decide) block_165801 block_167849))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_169897 block_171945) (joinBlock (by decide) (by decide) block_173993 (joinBlock (by decide) (by decide) block_176041 block_178089)))))

theorem tail_139177 : Tail 139177 494038274566 :=
  joinBlock (by decide) (by decide) segment_139177 tail_179981

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_116381 : BlockSum 116381 118429 12695379991 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_118429 : BlockSum 118429 120477 11983621862 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_120477 : BlockSum 120477 122525 12601541862 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_122525 : BlockSum 122525 124573 11396483811 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_124573 : BlockSum 124573 126621 11029871855 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_126621 : BlockSum 126621 128669 10611376340 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_128669 : BlockSum 128669 130717 10699973047 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_130717 : BlockSum 130717 132765 9842058537 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_132765 : BlockSum 132765 134813 9163578248 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_134813 : BlockSum 134813 136861 10024534160 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_136861 : BlockSum 136861 138909 9151447228 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_138909 : BlockSum 138909 139177 827649323 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_116381 : BlockSum 116381 139177 120027516264 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_116381 (joinBlock (by decide) (by decide) block_118429 block_120477)) (joinBlock (by decide) (by decide) block_122525 (joinBlock (by decide) (by decide) block_124573 block_126621))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_128669 (joinBlock (by decide) (by decide) block_130717 block_132765)) (joinBlock (by decide) (by decide) block_134813 (joinBlock (by decide) (by decide) block_136861 block_138909))))

theorem tail_116381 : Tail 116381 614065790830 :=
  joinBlock (by decide) (by decide) segment_116381 tail_139177

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_101681 : BlockSum 101681 103729 16608005577 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_103729 : BlockSum 103729 105777 16309793601 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_105777 : BlockSum 105777 107825 14649978461 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_107825 : BlockSum 107825 109873 15618090704 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_109873 : BlockSum 109873 111921 13978429366 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_111921 : BlockSum 111921 113969 13486014666 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_113969 : BlockSum 113969 116017 13529273215 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_116017 : BlockSum 116017 116381 2073724334 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_101681 : BlockSum 101681 116381 106253309924 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_101681 block_103729) (joinBlock (by decide) (by decide) block_105777 block_107825)) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_109873 block_111921) (joinBlock (by decide) (by decide) block_113969 block_116017)))

theorem tail_101681 : Tail 101681 720319100754 :=
  joinBlock (by decide) (by decide) segment_101681 tail_116381

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_91457 : BlockSum 91457 93505 21966237376 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_93505 : BlockSum 93505 95553 20125549249 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_95553 : BlockSum 95553 97601 18766966346 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_97601 : BlockSum 97601 99649 17880725315 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_99649 : BlockSum 99649 101681 17365994757 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_91457 : BlockSum 91457 101681 96105473043 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_91457 block_93505) (joinBlock (by decide) (by decide) block_95553 (joinBlock (by decide) (by decide) block_97601 block_99649)))

theorem tail_91457 : Tail 91457 816424573797 :=
  joinBlock (by decide) (by decide) segment_91457 tail_101681

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_83833 : BlockSum 83833 85881 24864164064 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_85881 : BlockSum 85881 87929 23955771384 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_87929 : BlockSum 87929 89977 21966795865 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_89977 : BlockSum 89977 91457 16170297972 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_83833 : BlockSum 83833 91457 86957029285 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_83833 block_85881) (joinBlock (by decide) (by decide) block_87929 block_89977))

theorem tail_83833 : Tail 83833 903381603082 :=
  joinBlock (by decide) (by decide) segment_83833 tail_91457

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_77951 : BlockSum 77951 79999 28685646752 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_79999 : BlockSum 79999 82047 28778376629 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_82047 : BlockSum 82047 83833 21961940853 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_77951 : BlockSum 77951 83833 79425964234 :=
  (joinBlock (by decide) (by decide) block_77951 (joinBlock (by decide) (by decide) block_79999 block_82047))

theorem tail_77951 : Tail 77951 982807567316 :=
  joinBlock (by decide) (by decide) segment_77951 tail_83833

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_73259 : BlockSum 73259 75307 33177218995 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_75307 : BlockSum 75307 77355 31080956381 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_77355 : BlockSum 77355 77951 9457227343 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_73259 : BlockSum 73259 77951 73715402719 :=
  (joinBlock (by decide) (by decide) block_73259 (joinBlock (by decide) (by decide) block_75307 block_77355))

theorem tail_73259 : Tail 73259 1056522970035 :=
  joinBlock (by decide) (by decide) segment_73259 tail_77951

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_69383 : BlockSum 69383 71431 38085538257 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_71431 : BlockSum 71431 73259 30785290774 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_69383 : BlockSum 69383 73259 68870829031 :=
  (joinBlock (by decide) (by decide) block_69383 block_71431)

theorem tail_69383 : Tail 69383 1125393799066 :=
  joinBlock (by decide) (by decide) segment_69383 tail_73259

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_66107 : BlockSum 66107 68155 41019745816 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_68155 : BlockSum 68155 69383 21352669048 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_66107 : BlockSum 66107 69383 62372414864 :=
  (joinBlock (by decide) (by decide) block_66107 block_68155)

theorem tail_66107 : Tail 66107 1187766213930 :=
  joinBlock (by decide) (by decide) segment_66107 tail_69383

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_63409 : BlockSum 63409 65457 44360501637 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_65457 : BlockSum 65457 66107 14330353586 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_63409 : BlockSum 63409 66107 58690855223 :=
  (joinBlock (by decide) (by decide) block_63409 block_65457)

theorem tail_63409 : Tail 63409 1246457069153 :=
  joinBlock (by decide) (by decide) segment_63409 tail_66107

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_61057 : BlockSum 61057 63105 45921861904 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_63105 : BlockSum 63105 63409 6493263157 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_61057 : BlockSum 61057 63409 52415125061 :=
  (joinBlock (by decide) (by decide) block_61057 block_63105)

theorem tail_61057 : Tail 61057 1298872194214 :=
  joinBlock (by decide) (by decide) segment_61057 tail_63409

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_59093 : BlockSum 59093 61057 49091587334 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_59093 : BlockSum 59093 61057 49091587334 :=
  block_59093

theorem tail_59093 : Tail 59093 1347963781548 :=
  joinBlock (by decide) (by decide) segment_59093 tail_61057

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_57373 : BlockSum 57373 59093 46299103679 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_57373 : BlockSum 57373 59093 46299103679 :=
  block_57373

theorem tail_57373 : Tail 57373 1394262885227 :=
  joinBlock (by decide) (by decide) segment_57373 tail_59093

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_55837 : BlockSum 55837 57373 46800467042 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_55837 : BlockSum 55837 57373 46800467042 :=
  block_55837

theorem tail_55837 : Tail 55837 1441063352269 :=
  joinBlock (by decide) (by decide) segment_55837 tail_57373

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_54371 : BlockSum 54371 55837 45140185474 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_54371 : BlockSum 54371 55837 45140185474 :=
  block_54371

theorem tail_54371 : Tail 54371 1486203537743 :=
  joinBlock (by decide) (by decide) segment_54371 tail_55837

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_53017 : BlockSum 53017 54371 42003454237 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_53017 : BlockSum 53017 54371 42003454237 :=
  block_53017

theorem tail_53017 : Tail 53017 1528206991980 :=
  joinBlock (by decide) (by decide) segment_53017 tail_54371

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_51829 : BlockSum 51829 53017 38940824637 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_51829 : BlockSum 51829 53017 38940824637 :=
  block_51829

theorem tail_51829 : Tail 51829 1567147816617 :=
  joinBlock (by decide) (by decide) segment_51829 tail_53017

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_50767 : BlockSum 50767 51829 38748256975 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_50767 : BlockSum 50767 51829 38748256975 :=
  block_50767

theorem tail_50767 : Tail 50767 1605896073592 :=
  joinBlock (by decide) (by decide) segment_50767 tail_51829

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_49757 : BlockSum 49757 50767 36074334425 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_49757 : BlockSum 49757 50767 36074334425 :=
  block_49757

theorem tail_49757 : Tail 49757 1641970408017 :=
  joinBlock (by decide) (by decide) segment_49757 tail_50767

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_48847 : BlockSum 48847 49757 35802370464 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_48847 : BlockSum 48847 49757 35802370464 :=
  block_48847

theorem tail_48847 : Tail 48847 1677772778481 :=
  joinBlock (by decide) (by decide) segment_48847 tail_49757

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_47981 : BlockSum 47981 48847 32820690083 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_47981 : BlockSum 47981 48847 32820690083 :=
  block_47981

theorem tail_47981 : Tail 47981 1710593468564 :=
  joinBlock (by decide) (by decide) segment_47981 tail_48847

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_47207 : BlockSum 47207 47981 33987708834 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_47207 : BlockSum 47207 47981 33987708834 :=
  block_47207

theorem tail_47207 : Tail 47207 1744581177398 :=
  joinBlock (by decide) (by decide) segment_47207 tail_47981

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_46441 : BlockSum 46441 47207 31969826219 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_46441 : BlockSum 46441 47207 31969826219 :=
  block_46441

theorem tail_46441 : Tail 46441 1776551003617 :=
  joinBlock (by decide) (by decide) segment_46441 tail_47207

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_45737 : BlockSum 45737 46441 28738050825 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_45737 : BlockSum 45737 46441 28738050825 :=
  block_45737

theorem tail_45737 : Tail 45737 1805289054442 :=
  joinBlock (by decide) (by decide) segment_45737 tail_46441

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_45127 : BlockSum 45127 45737 26180319973 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_45127 : BlockSum 45127 45737 26180319973 :=
  block_45127

theorem tail_45127 : Tail 45127 1831469374415 :=
  joinBlock (by decide) (by decide) segment_45127 tail_45737

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_44579 : BlockSum 44579 45127 24877719335 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_44579 : BlockSum 44579 45127 24877719335 :=
  block_44579

theorem tail_44579 : Tail 44579 1856347093750 :=
  joinBlock (by decide) (by decide) segment_44579 tail_45127

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_44071 : BlockSum 44071 44579 23935622936 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_44071 : BlockSum 44071 44579 23935622936 :=
  block_44071

theorem tail_44071 : Tail 44071 1880282716686 :=
  joinBlock (by decide) (by decide) segment_44071 tail_44579

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_43591 : BlockSum 43591 44071 23947798037 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_43591 : BlockSum 43591 44071 23947798037 :=
  block_43591

theorem tail_43591 : Tail 43591 1904230514723 :=
  joinBlock (by decide) (by decide) segment_43591 tail_44071

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_43133 : BlockSum 43133 43591 18615666264 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_43133 : BlockSum 43133 43591 18615666264 :=
  block_43133

theorem tail_43133 : Tail 43133 1922846180987 :=
  joinBlock (by decide) (by decide) segment_43133 tail_43591

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_42773 : BlockSum 42773 43133 17896905026 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_42773 : BlockSum 42773 43133 17896905026 :=
  block_42773

theorem tail_42773 : Tail 42773 1940743086013 :=
  joinBlock (by decide) (by decide) segment_42773 tail_43133

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_42437 : BlockSum 42437 42773 19839053892 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_42437 : BlockSum 42437 42773 19839053892 :=
  block_42437

theorem tail_42437 : Tail 42437 1960582139905 :=
  joinBlock (by decide) (by decide) segment_42437 tail_42773

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_42071 : BlockSum 42071 42437 21283406748 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_42071 : BlockSum 42071 42437 21283406748 :=
  block_42071

theorem tail_42071 : Tail 42071 1981865546653 :=
  joinBlock (by decide) (by decide) segment_42071 tail_42437

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_41681 : BlockSum 41681 42071 21661307922 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_41681 : BlockSum 41681 42071 21661307922 :=
  block_41681

theorem tail_41681 : Tail 41681 2003526854575 :=
  joinBlock (by decide) (by decide) segment_41681 tail_42071

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_41299 : BlockSum 41299 41681 21475319596 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_41299 : BlockSum 41299 41681 21475319596 :=
  block_41299

theorem tail_41299 : Tail 41299 2025002174171 :=
  joinBlock (by decide) (by decide) segment_41299 tail_41681

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_40927 : BlockSum 40927 41299 23067943068 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_40927 : BlockSum 40927 41299 23067943068 :=
  block_40927

theorem tail_40927 : Tail 40927 2048070117239 :=
  joinBlock (by decide) (by decide) segment_40927 tail_41299

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_40531 : BlockSum 40531 40927 21092032085 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_40531 : BlockSum 40531 40927 21092032085 :=
  block_40531

theorem tail_40531 : Tail 40531 2069162149324 :=
  joinBlock (by decide) (by decide) segment_40531 tail_40927

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_40169 : BlockSum 40169 40531 18420203374 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_40169 : BlockSum 40169 40531 18420203374 :=
  block_40169

theorem tail_40169 : Tail 40169 2087582352698 :=
  joinBlock (by decide) (by decide) segment_40169 tail_40531

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_39869 : BlockSum 39869 40169 17481978261 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_39869 : BlockSum 39869 40169 17481978261 :=
  block_39869

theorem tail_39869 : Tail 39869 2105064330959 :=
  joinBlock (by decide) (by decide) segment_39869 tail_40169

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_39581 : BlockSum 39581 39869 17730612944 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_39581 : BlockSum 39581 39869 17730612944 :=
  block_39581

theorem tail_39581 : Tail 39581 2122794943903 :=
  joinBlock (by decide) (by decide) segment_39581 tail_39869

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_39301 : BlockSum 39301 39581 17367724324 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_39301 : BlockSum 39301 39581 17367724324 :=
  block_39301

theorem tail_39301 : Tail 39301 2140162668227 :=
  joinBlock (by decide) (by decide) segment_39301 tail_39581

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_39019 : BlockSum 39019 39301 18921024743 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_39019 : BlockSum 39019 39301 18921024743 :=
  block_39019

theorem tail_39019 : Tail 39019 2159083692970 :=
  joinBlock (by decide) (by decide) segment_39019 tail_39301

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_38729 : BlockSum 38729 39019 17216532774 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_38729 : BlockSum 38729 39019 17216532774 :=
  block_38729

theorem tail_38729 : Tail 38729 2176300225744 :=
  joinBlock (by decide) (by decide) segment_38729 tail_39019

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_38459 : BlockSum 38459 38729 16762869107 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_38459 : BlockSum 38459 38729 16762869107 :=
  block_38459

theorem tail_38459 : Tail 38459 2193063094851 :=
  joinBlock (by decide) (by decide) segment_38459 tail_38729

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_38201 : BlockSum 38201 38459 16342474543 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_38201 : BlockSum 38201 38459 16342474543 :=
  block_38201

theorem tail_38201 : Tail 38201 2209405569394 :=
  joinBlock (by decide) (by decide) segment_38201 tail_38459

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_37963 : BlockSum 37963 38201 14483278863 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_37963 : BlockSum 37963 38201 14483278863 :=
  block_37963

theorem tail_37963 : Tail 37963 2223888848257 :=
  joinBlock (by decide) (by decide) segment_37963 tail_38201

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_37747 : BlockSum 37747 37963 11865435606 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_37747 : BlockSum 37747 37963 11865435606 :=
  block_37747

theorem tail_37747 : Tail 37747 2235754283863 :=
  joinBlock (by decide) (by decide) segment_37747 tail_37963

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_37567 : BlockSum 37567 37747 12004401972 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_37567 : BlockSum 37567 37747 12004401972 :=
  block_37567

theorem tail_37567 : Tail 37567 2247758685835 :=
  joinBlock (by decide) (by decide) segment_37567 tail_37747

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_37397 : BlockSum 37397 37567 12807500243 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_37397 : BlockSum 37397 37567 12807500243 :=
  block_37397

theorem tail_37397 : Tail 37397 2260566186078 :=
  joinBlock (by decide) (by decide) segment_37397 tail_37567

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_37217 : BlockSum 37217 37397 12213511855 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_37217 : BlockSum 37217 37397 12213511855 :=
  block_37217

theorem tail_37217 : Tail 37217 2272779697933 :=
  joinBlock (by decide) (by decide) segment_37217 tail_37397

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_37039 : BlockSum 37039 37217 10883550604 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_37039 : BlockSum 37039 37217 10883550604 :=
  block_37039

theorem tail_37039 : Tail 37039 2283663248537 :=
  joinBlock (by decide) (by decide) segment_37039 tail_37217

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_36887 : BlockSum 36887 37039 12449642905 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_36887 : BlockSum 36887 37039 12449642905 :=
  block_36887

theorem tail_36887 : Tail 36887 2296112891442 :=
  joinBlock (by decide) (by decide) segment_36887 tail_37039

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_36713 : BlockSum 36713 36887 13295830120 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_36713 : BlockSum 36713 36887 13295830120 :=
  block_36713

theorem tail_36713 : Tail 36713 2309408721562 :=
  joinBlock (by decide) (by decide) segment_36713 tail_36887

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_36529 : BlockSum 36529 36713 14914890386 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_36529 : BlockSum 36529 36713 14914890386 :=
  block_36529

theorem tail_36529 : Tail 36529 2324323611948 :=
  joinBlock (by decide) (by decide) segment_36529 tail_36713

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_36319 : BlockSum 36319 36529 13561838065 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_36319 : BlockSum 36319 36529 13561838065 :=
  block_36319

theorem tail_36319 : Tail 36319 2337885450013 :=
  joinBlock (by decide) (by decide) segment_36319 tail_36529

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_36131 : BlockSum 36131 36319 13713800058 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_36131 : BlockSum 36131 36319 13713800058 :=
  block_36131

theorem tail_36131 : Tail 36131 2351599250071 :=
  joinBlock (by decide) (by decide) segment_36131 tail_36319

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_35951 : BlockSum 35951 36131 14638439826 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_35951 : BlockSum 35951 36131 14638439826 :=
  block_35951

theorem tail_35951 : Tail 35951 2366237689897 :=
  joinBlock (by decide) (by decide) segment_35951 tail_36131

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_35759 : BlockSum 35759 35951 14006656357 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_35759 : BlockSum 35759 35951 14006656357 :=
  block_35759

theorem tail_35759 : Tail 35759 2380244346254 :=
  joinBlock (by decide) (by decide) segment_35759 tail_35951

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_35573 : BlockSum 35573 35759 9438438672 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_35573 : BlockSum 35573 35759 9438438672 :=
  block_35573

theorem tail_35573 : Tail 35573 2389682784926 :=
  joinBlock (by decide) (by decide) segment_35573 tail_35759

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_35449 : BlockSum 35449 35573 9513992275 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_35449 : BlockSum 35449 35573 9513992275 :=
  block_35449

theorem tail_35449 : Tail 35449 2399196777201 :=
  joinBlock (by decide) (by decide) segment_35449 tail_35573

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_35327 : BlockSum 35327 35449 9580785187 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_35327 : BlockSum 35327 35449 9580785187 :=
  block_35327

theorem tail_35327 : Tail 35327 2408777562388 :=
  joinBlock (by decide) (by decide) segment_35327 tail_35449

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_35201 : BlockSum 35201 35327 9647183330 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_35201 : BlockSum 35201 35327 9647183330 :=
  block_35201

theorem tail_35201 : Tail 35201 2418424745718 :=
  joinBlock (by decide) (by decide) segment_35201 tail_35327

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_35083 : BlockSum 35083 35201 9725969553 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_35083 : BlockSum 35083 35201 9725969553 :=
  block_35083

theorem tail_35083 : Tail 35083 2428150715271 :=
  joinBlock (by decide) (by decide) segment_35083 tail_35201

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_34961 : BlockSum 34961 35083 8150813170 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_34961 : BlockSum 34961 35083 8150813170 :=
  block_34961

theorem tail_34961 : Tail 34961 2436301528441 :=
  joinBlock (by decide) (by decide) segment_34961 tail_35083

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_34849 : BlockSum 34849 34961 7389260674 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_34849 : BlockSum 34849 34961 7389260674 :=
  block_34849

theorem tail_34849 : Tail 34849 2443690789115 :=
  joinBlock (by decide) (by decide) segment_34849 tail_34961

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_34763 : BlockSum 34763 34849 5775378928 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_34763 : BlockSum 34763 34849 5775378928 :=
  block_34763

theorem tail_34763 : Tail 34763 2449466168043 :=
  joinBlock (by decide) (by decide) segment_34763 tail_34849

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_34693 : BlockSum 34693 34763 6632174830 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_34693 : BlockSum 34693 34763 6632174830 :=
  block_34693

theorem tail_34693 : Tail 34693 2456098342873 :=
  joinBlock (by decide) (by decide) segment_34693 tail_34763

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_34603 : BlockSum 34603 34693 8330954020 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_34603 : BlockSum 34603 34693 8330954020 :=
  block_34603

theorem tail_34603 : Tail 34603 2464429296893 :=
  joinBlock (by decide) (by decide) segment_34603 tail_34693

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_34501 : BlockSum 34501 34603 8380422950 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_34501 : BlockSum 34501 34603 8380422950 :=
  block_34501

theorem tail_34501 : Tail 34501 2472809719843 :=
  joinBlock (by decide) (by decide) segment_34501 tail_34603

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_34403 : BlockSum 34403 34501 8423184440 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_34403 : BlockSum 34403 34501 8423184440 :=
  block_34403

theorem tail_34403 : Tail 34403 2481232904283 :=
  joinBlock (by decide) (by decide) segment_34403 tail_34501

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_34301 : BlockSum 34301 34403 9328637239 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_34301 : BlockSum 34301 34403 9328637239 :=
  block_34301

theorem tail_34301 : Tail 34301 2490561541522 :=
  joinBlock (by decide) (by decide) segment_34301 tail_34403

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_34183 : BlockSum 34183 34301 10232251191 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_34183 : BlockSum 34183 34301 10232251191 :=
  block_34183

theorem tail_34183 : Tail 34183 2500793792713 :=
  joinBlock (by decide) (by decide) segment_34183 tail_34301

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_34057 : BlockSum 34057 34183 8586184626 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_34057 : BlockSum 34057 34183 8586184626 :=
  block_34057

theorem tail_34057 : Tail 34057 2509379977339 :=
  joinBlock (by decide) (by decide) segment_34057 tail_34183

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_33961 : BlockSum 33961 34057 6052986408 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_33961 : BlockSum 33961 34057 6052986408 :=
  block_33961

theorem tail_33961 : Tail 33961 2515432963747 :=
  joinBlock (by decide) (by decide) segment_33961 tail_34057

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_33889 : BlockSum 33889 33961 6084734695 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_33889 : BlockSum 33889 33961 6084734695 :=
  block_33889

theorem tail_33889 : Tail 33889 2521517698442 :=
  joinBlock (by decide) (by decide) segment_33889 tail_33961

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_33811 : BlockSum 33811 33889 6111270031 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_33811 : BlockSum 33811 33889 6111270031 :=
  block_33811

theorem tail_33811 : Tail 33811 2527628968473 :=
  joinBlock (by decide) (by decide) segment_33811 tail_33889

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_33739 : BlockSum 33739 33811 8768660678 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_33739 : BlockSum 33739 33811 8768660678 :=
  block_33739

theorem tail_33739 : Tail 33739 2536397629151 :=
  joinBlock (by decide) (by decide) segment_33739 tail_33811

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_33641 : BlockSum 33641 33739 5288165589 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_33641 : BlockSum 33641 33739 5288165589 :=
  block_33641

theorem tail_33641 : Tail 33641 2541685794740 :=
  joinBlock (by decide) (by decide) segment_33641 tail_33739

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_33581 : BlockSum 33581 33641 9738481799 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_33581 : BlockSum 33581 33641 9738481799 :=
  block_33581

theorem tail_33581 : Tail 33581 2551424276539 :=
  joinBlock (by decide) (by decide) segment_33581 tail_33641

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_33461 : BlockSum 33461 33581 11571636159 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_33461 : BlockSum 33461 33581 11571636159 :=
  block_33461

theorem tail_33461 : Tail 33461 2562995912698 :=
  joinBlock (by decide) (by decide) segment_33461 tail_33581

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_33331 : BlockSum 33331 33461 11666329736 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_33331 : BlockSum 33331 33461 11666329736 :=
  block_33331

theorem tail_33331 : Tail 33331 2574662242434 :=
  joinBlock (by decide) (by decide) segment_33331 tail_33461

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_33199 : BlockSum 33199 33331 9940666470 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_33199 : BlockSum 33199 33331 9940666470 :=
  block_33199

theorem tail_33199 : Tail 33199 2584602908904 :=
  joinBlock (by decide) (by decide) segment_33199 tail_33331

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_33083 : BlockSum 33083 33199 10016706858 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_33083 : BlockSum 33083 33199 10016706858 :=
  block_33083

theorem tail_33083 : Tail 33083 2594619615762 :=
  joinBlock (by decide) (by decide) segment_33083 tail_33199

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_32971 : BlockSum 32971 33083 11921968980 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_32971 : BlockSum 32971 33083 11921968980 :=
  block_32971

theorem tail_32971 : Tail 32971 2606541584742 :=
  joinBlock (by decide) (by decide) segment_32971 tail_33083

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_32839 : BlockSum 32839 32971 11080023078 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_32839 : BlockSum 32839 32971 11080023078 :=
  block_32839

theorem tail_32839 : Tail 32839 2617621607820 :=
  joinBlock (by decide) (by decide) segment_32839 tail_32971

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_32717 : BlockSum 32717 32839 11167048833 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_32717 : BlockSum 32717 32839 11167048833 :=
  block_32717

theorem tail_32717 : Tail 32717 2628788656653 :=
  joinBlock (by decide) (by decide) segment_32717 tail_32839

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_32587 : BlockSum 32587 32717 11258922013 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_32587 : BlockSum 32587 32717 11258922013 :=
  block_32587

theorem tail_32587 : Tail 32587 2640047578666 :=
  joinBlock (by decide) (by decide) segment_32587 tail_32717

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_32467 : BlockSum 32467 32587 13231794072 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_32467 : BlockSum 32467 32587 13231794072 :=
  block_32467

theorem tail_32467 : Tail 32467 2653279372738 :=
  joinBlock (by decide) (by decide) segment_32467 tail_32587

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_32327 : BlockSum 32327 32467 15253281733 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_32327 : BlockSum 32327 32467 15253281733 :=
  block_32327

theorem tail_32327 : Tail 32327 2668532654471 :=
  joinBlock (by decide) (by decide) segment_32327 tail_32467

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_32159 : BlockSum 32159 32327 17312638231 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_32159 : BlockSum 32159 32327 17312638231 :=
  block_32159

theorem tail_32159 : Tail 32159 2685845292702 :=
  joinBlock (by decide) (by decide) segment_32159 tail_32327

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_31973 : BlockSum 31973 32159 19459569196 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_31973 : BlockSum 31973 32159 19459569196 :=
  block_31973

theorem tail_31973 : Tail 31973 2705304861898 :=
  joinBlock (by decide) (by decide) segment_31973 tail_32159

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem block_31769 : BlockSum 31769 31973 13796274703 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem segment_31769 : BlockSum 31769 31973 13796274703 :=
  block_31769

theorem tail_31769 : Tail 31769 2719101136601 :=
  joinBlock (by decide) (by decide) segment_31769 tail_31973

end MertensSquareBudget

end

section

open Finset Real

namespace MertensSquareBudget

theorem normalized_budget {y : ℝ} (hy : 31622 ≤ y) :
    1.00089 ≤ 10.36 * y * (realTail ⌊y⌋₊ + 5e-8) + 2.964e-6 * y := by
  by_cases hyLast : y ≤ 338000
  · by_cases hy37962 : y ≤ 37962
    · by_cases hy34402 : y ≤ 34402
      · by_cases hy33198 : y ≤ 33198
        · by_cases hy32466 : y ≤ 32466
          · by_cases hy31972 : y ≤ 31972
            · by_cases hy31768 : y ≤ 31768
              · exact norm_budget_grid hy hy31768 (by decide) (by decide)
                  tail_31769 (by norm_num [scale])
              · exact norm_budget_grid (le_of_not_ge hy31768) hy31972 (by decide) (by decide)
                  tail_31973 (by norm_num [scale])
            · by_cases hy32158 : y ≤ 32158
              · exact norm_budget_grid (le_of_not_ge hy31972) hy32158 (by decide) (by decide)
                  tail_32159 (by norm_num [scale])
              · by_cases hy32326 : y ≤ 32326
                · exact norm_budget_grid (le_of_not_ge hy32158) hy32326 (by decide) (by decide)
                    tail_32327 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy32326) hy32466 (by decide) (by decide)
                    tail_32467 (by norm_num [scale])
          · by_cases hy32838 : y ≤ 32838
            · by_cases hy32586 : y ≤ 32586
              · exact norm_budget_grid (le_of_not_ge hy32466) hy32586 (by decide) (by decide)
                  tail_32587 (by norm_num [scale])
              · by_cases hy32716 : y ≤ 32716
                · exact norm_budget_grid (le_of_not_ge hy32586) hy32716 (by decide) (by decide)
                    tail_32717 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy32716) hy32838 (by decide) (by decide)
                    tail_32839 (by norm_num [scale])
            · by_cases hy32970 : y ≤ 32970
              · exact norm_budget_grid (le_of_not_ge hy32838) hy32970 (by decide) (by decide)
                  tail_32971 (by norm_num [scale])
              · by_cases hy33082 : y ≤ 33082
                · exact norm_budget_grid (le_of_not_ge hy32970) hy33082 (by decide) (by decide)
                    tail_33083 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy33082) hy33198 (by decide) (by decide)
                    tail_33199 (by norm_num [scale])
        · by_cases hy33810 : y ≤ 33810
          · by_cases hy33580 : y ≤ 33580
            · by_cases hy33330 : y ≤ 33330
              · exact norm_budget_grid (le_of_not_ge hy33198) hy33330 (by decide) (by decide)
                  tail_33331 (by norm_num [scale])
              · by_cases hy33460 : y ≤ 33460
                · exact norm_budget_grid (le_of_not_ge hy33330) hy33460 (by decide) (by decide)
                    tail_33461 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy33460) hy33580 (by decide) (by decide)
                    tail_33581 (by norm_num [scale])
            · by_cases hy33640 : y ≤ 33640
              · exact norm_budget_grid (le_of_not_ge hy33580) hy33640 (by decide) (by decide)
                  tail_33641 (by norm_num [scale])
              · by_cases hy33738 : y ≤ 33738
                · exact norm_budget_grid (le_of_not_ge hy33640) hy33738 (by decide) (by decide)
                    tail_33739 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy33738) hy33810 (by decide) (by decide)
                    tail_33811 (by norm_num [scale])
          · by_cases hy34056 : y ≤ 34056
            · by_cases hy33888 : y ≤ 33888
              · exact norm_budget_grid (le_of_not_ge hy33810) hy33888 (by decide) (by decide)
                  tail_33889 (by norm_num [scale])
              · by_cases hy33960 : y ≤ 33960
                · exact norm_budget_grid (le_of_not_ge hy33888) hy33960 (by decide) (by decide)
                    tail_33961 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy33960) hy34056 (by decide) (by decide)
                    tail_34057 (by norm_num [scale])
            · by_cases hy34182 : y ≤ 34182
              · exact norm_budget_grid (le_of_not_ge hy34056) hy34182 (by decide) (by decide)
                  tail_34183 (by norm_num [scale])
              · by_cases hy34300 : y ≤ 34300
                · exact norm_budget_grid (le_of_not_ge hy34182) hy34300 (by decide) (by decide)
                    tail_34301 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy34300) hy34402 (by decide) (by decide)
                    tail_34403 (by norm_num [scale])
      · by_cases hy35758 : y ≤ 35758
        · by_cases hy34960 : y ≤ 34960
          · by_cases hy34692 : y ≤ 34692
            · by_cases hy34500 : y ≤ 34500
              · exact norm_budget_grid (le_of_not_ge hy34402) hy34500 (by decide) (by decide)
                  tail_34501 (by norm_num [scale])
              · by_cases hy34602 : y ≤ 34602
                · exact norm_budget_grid (le_of_not_ge hy34500) hy34602 (by decide) (by decide)
                    tail_34603 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy34602) hy34692 (by decide) (by decide)
                    tail_34693 (by norm_num [scale])
            · by_cases hy34762 : y ≤ 34762
              · exact norm_budget_grid (le_of_not_ge hy34692) hy34762 (by decide) (by decide)
                  tail_34763 (by norm_num [scale])
              · by_cases hy34848 : y ≤ 34848
                · exact norm_budget_grid (le_of_not_ge hy34762) hy34848 (by decide) (by decide)
                    tail_34849 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy34848) hy34960 (by decide) (by decide)
                    tail_34961 (by norm_num [scale])
          · by_cases hy35326 : y ≤ 35326
            · by_cases hy35082 : y ≤ 35082
              · exact norm_budget_grid (le_of_not_ge hy34960) hy35082 (by decide) (by decide)
                  tail_35083 (by norm_num [scale])
              · by_cases hy35200 : y ≤ 35200
                · exact norm_budget_grid (le_of_not_ge hy35082) hy35200 (by decide) (by decide)
                    tail_35201 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy35200) hy35326 (by decide) (by decide)
                    tail_35327 (by norm_num [scale])
            · by_cases hy35448 : y ≤ 35448
              · exact norm_budget_grid (le_of_not_ge hy35326) hy35448 (by decide) (by decide)
                  tail_35449 (by norm_num [scale])
              · by_cases hy35572 : y ≤ 35572
                · exact norm_budget_grid (le_of_not_ge hy35448) hy35572 (by decide) (by decide)
                    tail_35573 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy35572) hy35758 (by decide) (by decide)
                    tail_35759 (by norm_num [scale])
        · by_cases hy36886 : y ≤ 36886
          · by_cases hy36318 : y ≤ 36318
            · by_cases hy35950 : y ≤ 35950
              · exact norm_budget_grid (le_of_not_ge hy35758) hy35950 (by decide) (by decide)
                  tail_35951 (by norm_num [scale])
              · by_cases hy36130 : y ≤ 36130
                · exact norm_budget_grid (le_of_not_ge hy35950) hy36130 (by decide) (by decide)
                    tail_36131 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy36130) hy36318 (by decide) (by decide)
                    tail_36319 (by norm_num [scale])
            · by_cases hy36528 : y ≤ 36528
              · exact norm_budget_grid (le_of_not_ge hy36318) hy36528 (by decide) (by decide)
                  tail_36529 (by norm_num [scale])
              · by_cases hy36712 : y ≤ 36712
                · exact norm_budget_grid (le_of_not_ge hy36528) hy36712 (by decide) (by decide)
                    tail_36713 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy36712) hy36886 (by decide) (by decide)
                    tail_36887 (by norm_num [scale])
          · by_cases hy37396 : y ≤ 37396
            · by_cases hy37038 : y ≤ 37038
              · exact norm_budget_grid (le_of_not_ge hy36886) hy37038 (by decide) (by decide)
                  tail_37039 (by norm_num [scale])
              · by_cases hy37216 : y ≤ 37216
                · exact norm_budget_grid (le_of_not_ge hy37038) hy37216 (by decide) (by decide)
                    tail_37217 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy37216) hy37396 (by decide) (by decide)
                    tail_37397 (by norm_num [scale])
            · by_cases hy37566 : y ≤ 37566
              · exact norm_budget_grid (le_of_not_ge hy37396) hy37566 (by decide) (by decide)
                  tail_37567 (by norm_num [scale])
              · by_cases hy37746 : y ≤ 37746
                · exact norm_budget_grid (le_of_not_ge hy37566) hy37746 (by decide) (by decide)
                    tail_37747 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy37746) hy37962 (by decide) (by decide)
                    tail_37963 (by norm_num [scale])
    · by_cases hy47206 : y ≤ 47206
      · by_cases hy41298 : y ≤ 41298
        · by_cases hy39300 : y ≤ 39300
          · by_cases hy38458 : y ≤ 38458
            · by_cases hy38200 : y ≤ 38200
              · exact norm_budget_grid (le_of_not_ge hy37962) hy38200 (by decide) (by decide)
                  tail_38201 (by norm_num [scale])
              · exact norm_budget_grid (le_of_not_ge hy38200) hy38458 (by decide) (by decide)
                  tail_38459 (by norm_num [scale])
            · by_cases hy38728 : y ≤ 38728
              · exact norm_budget_grid (le_of_not_ge hy38458) hy38728 (by decide) (by decide)
                  tail_38729 (by norm_num [scale])
              · by_cases hy39018 : y ≤ 39018
                · exact norm_budget_grid (le_of_not_ge hy38728) hy39018 (by decide) (by decide)
                    tail_39019 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy39018) hy39300 (by decide) (by decide)
                    tail_39301 (by norm_num [scale])
          · by_cases hy40168 : y ≤ 40168
            · by_cases hy39580 : y ≤ 39580
              · exact norm_budget_grid (le_of_not_ge hy39300) hy39580 (by decide) (by decide)
                  tail_39581 (by norm_num [scale])
              · by_cases hy39868 : y ≤ 39868
                · exact norm_budget_grid (le_of_not_ge hy39580) hy39868 (by decide) (by decide)
                    tail_39869 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy39868) hy40168 (by decide) (by decide)
                    tail_40169 (by norm_num [scale])
            · by_cases hy40530 : y ≤ 40530
              · exact norm_budget_grid (le_of_not_ge hy40168) hy40530 (by decide) (by decide)
                  tail_40531 (by norm_num [scale])
              · by_cases hy40926 : y ≤ 40926
                · exact norm_budget_grid (le_of_not_ge hy40530) hy40926 (by decide) (by decide)
                    tail_40927 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy40926) hy41298 (by decide) (by decide)
                    tail_41299 (by norm_num [scale])
        · by_cases hy43590 : y ≤ 43590
          · by_cases hy42436 : y ≤ 42436
            · by_cases hy41680 : y ≤ 41680
              · exact norm_budget_grid (le_of_not_ge hy41298) hy41680 (by decide) (by decide)
                  tail_41681 (by norm_num [scale])
              · by_cases hy42070 : y ≤ 42070
                · exact norm_budget_grid (le_of_not_ge hy41680) hy42070 (by decide) (by decide)
                    tail_42071 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy42070) hy42436 (by decide) (by decide)
                    tail_42437 (by norm_num [scale])
            · by_cases hy42772 : y ≤ 42772
              · exact norm_budget_grid (le_of_not_ge hy42436) hy42772 (by decide) (by decide)
                  tail_42773 (by norm_num [scale])
              · by_cases hy43132 : y ≤ 43132
                · exact norm_budget_grid (le_of_not_ge hy42772) hy43132 (by decide) (by decide)
                    tail_43133 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy43132) hy43590 (by decide) (by decide)
                    tail_43591 (by norm_num [scale])
          · by_cases hy45126 : y ≤ 45126
            · by_cases hy44070 : y ≤ 44070
              · exact norm_budget_grid (le_of_not_ge hy43590) hy44070 (by decide) (by decide)
                  tail_44071 (by norm_num [scale])
              · by_cases hy44578 : y ≤ 44578
                · exact norm_budget_grid (le_of_not_ge hy44070) hy44578 (by decide) (by decide)
                    tail_44579 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy44578) hy45126 (by decide) (by decide)
                    tail_45127 (by norm_num [scale])
            · by_cases hy45736 : y ≤ 45736
              · exact norm_budget_grid (le_of_not_ge hy45126) hy45736 (by decide) (by decide)
                  tail_45737 (by norm_num [scale])
              · by_cases hy46440 : y ≤ 46440
                · exact norm_budget_grid (le_of_not_ge hy45736) hy46440 (by decide) (by decide)
                    tail_46441 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy46440) hy47206 (by decide) (by decide)
                    tail_47207 (by norm_num [scale])
      · by_cases hy63408 : y ≤ 63408
        · by_cases hy53016 : y ≤ 53016
          · by_cases hy49756 : y ≤ 49756
            · by_cases hy47980 : y ≤ 47980
              · exact norm_budget_grid (le_of_not_ge hy47206) hy47980 (by decide) (by decide)
                  tail_47981 (by norm_num [scale])
              · by_cases hy48846 : y ≤ 48846
                · exact norm_budget_grid (le_of_not_ge hy47980) hy48846 (by decide) (by decide)
                    tail_48847 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy48846) hy49756 (by decide) (by decide)
                    tail_49757 (by norm_num [scale])
            · by_cases hy50766 : y ≤ 50766
              · exact norm_budget_grid (le_of_not_ge hy49756) hy50766 (by decide) (by decide)
                  tail_50767 (by norm_num [scale])
              · by_cases hy51828 : y ≤ 51828
                · exact norm_budget_grid (le_of_not_ge hy50766) hy51828 (by decide) (by decide)
                    tail_51829 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy51828) hy53016 (by decide) (by decide)
                    tail_53017 (by norm_num [scale])
          · by_cases hy57372 : y ≤ 57372
            · by_cases hy54370 : y ≤ 54370
              · exact norm_budget_grid (le_of_not_ge hy53016) hy54370 (by decide) (by decide)
                  tail_54371 (by norm_num [scale])
              · by_cases hy55836 : y ≤ 55836
                · exact norm_budget_grid (le_of_not_ge hy54370) hy55836 (by decide) (by decide)
                    tail_55837 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy55836) hy57372 (by decide) (by decide)
                    tail_57373 (by norm_num [scale])
            · by_cases hy59092 : y ≤ 59092
              · exact norm_budget_grid (le_of_not_ge hy57372) hy59092 (by decide) (by decide)
                  tail_59093 (by norm_num [scale])
              · by_cases hy61056 : y ≤ 61056
                · exact norm_budget_grid (le_of_not_ge hy59092) hy61056 (by decide) (by decide)
                    tail_61057 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy61056) hy63408 (by decide) (by decide)
                    tail_63409 (by norm_num [scale])
        · by_cases hy91456 : y ≤ 91456
          · by_cases hy73258 : y ≤ 73258
            · by_cases hy66106 : y ≤ 66106
              · exact norm_budget_grid (le_of_not_ge hy63408) hy66106 (by decide) (by decide)
                  tail_66107 (by norm_num [scale])
              · by_cases hy69382 : y ≤ 69382
                · exact norm_budget_grid (le_of_not_ge hy66106) hy69382 (by decide) (by decide)
                    tail_69383 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy69382) hy73258 (by decide) (by decide)
                    tail_73259 (by norm_num [scale])
            · by_cases hy77950 : y ≤ 77950
              · exact norm_budget_grid (le_of_not_ge hy73258) hy77950 (by decide) (by decide)
                  tail_77951 (by norm_num [scale])
              · by_cases hy83832 : y ≤ 83832
                · exact norm_budget_grid (le_of_not_ge hy77950) hy83832 (by decide) (by decide)
                    tail_83833 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy83832) hy91456 (by decide) (by decide)
                    tail_91457 (by norm_num [scale])
          · by_cases hy139176 : y ≤ 139176
            · by_cases hy101680 : y ≤ 101680
              · exact norm_budget_grid (le_of_not_ge hy91456) hy101680 (by decide) (by decide)
                  tail_101681 (by norm_num [scale])
              · by_cases hy116380 : y ≤ 116380
                · exact norm_budget_grid (le_of_not_ge hy101680) hy116380 (by decide) (by decide)
                    tail_116381 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy116380) hy139176 (by decide) (by decide)
                    tail_139177 (by norm_num [scale])
            · by_cases hy179980 : y ≤ 179980
              · exact norm_budget_grid (le_of_not_ge hy139176) hy179980 (by decide) (by decide)
                  tail_179981 (by norm_num [scale])
              · by_cases hy276346 : y ≤ 276346
                · exact norm_budget_grid (le_of_not_ge hy179980) hy276346 (by decide) (by decide)
                    tail_276347 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy276346) hyLast (by decide) (by decide)
                    tail_338001 (by norm_num [scale])
  · have hS : 0 ≤ realTail ⌊y⌋₊ := by unfold realTail; positivity
    have hY : 0 ≤ y := by linarith only [hy]
    have hProd : 0 ≤ 10.36 * y * (realTail ⌊y⌋₊ + 5e-8) := by positivity
    linarith only [hProd, lt_of_not_ge hyLast]

private theorem log_billion_lower : (20.72 : ℝ) ≤ log ((10 : ℝ)^9) := by
  apply (Real.le_log_iff_exp_le (by positivity)).2
  apply le_of_pow_le_pow_left₀ (by decide : (25 : ℕ) ≠ 0) (by positivity)
  calc
    exp (20.72 : ℝ) ^ (25 : ℕ) = exp (1 : ℝ) ^ (518 : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    _ ≤ (2.7183 : ℝ) ^ (518 : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg _)
      (by linarith only [Real.exp_one_lt_d9]) _
    _ ≤ ((10 : ℝ) ^ 9) ^ (25 : ℕ) := by
      rw [show (2.7183 : ℝ) = 27183 / 10000 by norm_num, div_pow]
      apply (div_le_iff₀ (by positivity)).mpr
      have hn : (27183 : ℕ) ^ 518 ≤ ((10 : ℕ) ^ 9) ^ 25 * 10000 ^ 518 := by decide +kernel
      exact_mod_cast hn

private theorem log_trillion_upper : log ((10 : ℝ)^12) ≤ 28 := by
  apply (Real.log_le_iff_le_exp (by positivity)).2
  calc
    (10 : ℝ)^12 ≤ (2.7182818283 : ℝ)^28 := by norm_num
    _ ≤ (exp (1 : ℝ))^28 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    _ = exp 28 := by rw [← Real.exp_nat_mul]; norm_num

private theorem floor_sqrt_nat (n : ℕ) : ⌊√(n : ℝ)⌋₊ = n.sqrt := by
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr
  constructor
  · exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  · apply (Real.sqrt_lt (Nat.cast_nonneg n) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' n


theorem high_range_budget {n : ℕ} (data : MertensOuterSquare.enclosure) (hlo : 10^9 ≤ n) (hhi : n ≤ 10^12) :
    (0.94 : ℝ) / (√(n : ℝ) * log (n : ℝ)) +
        0.06 / (√(n : ℝ) * log (n : ℝ)) + 1 / (n : ℝ) ≤
      0.5 * (∑ p ∈ (Ioc n.sqrt MertensOuterSquare.H).filter Nat.Prime, 1 / (p : ℝ)^2) +
        2.964e-6 / log (n : ℝ) := by
  let x := (n : ℝ)
  let y := √x
  let L := log x
  let S := realTail n.sqrt + (5e-8 : ℝ)
  let total := ∑ p ∈ (Ioc n.sqrt MertensOuterSquare.H).filter Nat.Prime, 1 / (p : ℝ)^2
  change 0.94 / (y * L) + 0.06 / (y * L) + 1 / x ≤ 0.5 * total + 2.964e-6 / L
  have hR : n.sqrt ≤ 1000000 := by
    have hr := Nat.sqrt_le' n
    by_contra! hn
    have he := Nat.pow_le_pow_left hn 2
    norm_num at he hr hhi
    omega
  have hI : Ioc 1000000 MertensOuterSquare.H = Ico 1000001 (MertensOuterSquare.H+1) := by
    ext p
    simp only [mem_Ioc, mem_Ico]
    omega
  have hOuter := MertensOuterSquare.outer_lower data
  have hTotal : total = realTail n.sqrt +
      MertensOuterSquare.squareSum 1000001 (MertensOuterSquare.H+1) := by
    unfold total realTail MertensOuterSquare.squareSum
    rw [← Ioc_union_Ioc_eq_Ioc hR (by decide : 1000000 ≤ MertensOuterSquare.H),
      filter_union]
    rw [sum_union ((Ioc_disjoint_Ioc_of_le (le_refl 1000000)).mono
      (filter_subset ..) (filter_subset ..)), hI]
  have hST : S ≤ total := by
    rw [hTotal]
    exact add_le_add le_rfl hOuter
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hST (by norm_num)) le_rfl)
  change _ ≤ 0.5 * S + 2.964e-6 / L
  have hxlo : (10 : ℝ)^9 ≤ x := by
    dsimp only [x]
    exact_mod_cast hlo
  have hxhi : x ≤ (10 : ℝ)^12 := by
    dsimp only [x]
    exact_mod_cast hhi
  have hx : 0 < x := (by norm_num : (0:ℝ) < 10^9).trans_le hxlo
  have hy : (31622 : ℝ) ≤ y :=
    Real.le_sqrt_of_sq_le ((by norm_num : (31622 : ℝ)^2 ≤ 10^9).trans hxlo)
  have hypos : 0 < y := by linarith only [hy]
  have hLlo : (20.72 : ℝ) ≤ L := log_billion_lower.trans (Real.log_le_log (by positivity) hxlo)
  have hLhi : L ≤ 28 := (Real.log_le_log hx hxhi).trans log_trillion_upper
  have hL : 0 < L := by linarith only [hLlo]
  have hS : 0 ≤ S := by unfold S realTail; positivity
  have htail := normalized_budget hy
  change 1.00089 ≤ 10.36 * y * (realTail ⌊√(n:ℝ)⌋₊ + 5e-8) + 2.964e-6 * y at htail
  rw [floor_sqrt_nat] at htail
  have hratio : L / y ≤ (0.00089 : ℝ) := by
    calc
      _ ≤ (28:ℝ) / 31622 := div_le_div₀ (by norm_num) hLhi (by norm_num) hy
      _ ≤ _ := by norm_num
  have hcap : 10.36 * y * S ≤ (0.5 * S) * (y*L) := by
    have hc : (10.36 : ℝ) ≤ 0.5 * L := by linarith only [hLlo]
    calc
      _ ≤ (0.5 * L) * y * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hypos.le) hS
      _ = _ := by ring
  have hySq : y*y = x := Real.mul_self_sqrt hx.le
  have hden := mul_pos hypos hL
  have hend : 1 / x * (y*L) = L/y := by
    apply (eq_div_iff hypos.ne').mpr
    calc
      _ = 1 / x * (y*y) * L := by ring
      _ = _ := by rw [hySq]; field_simp
  apply le_of_mul_le_mul_right _ hden
  calc
    _ = 1 + L/y := by
      rw [add_mul, add_mul, div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne', hend]
      ring
    _ ≤ 10.36 * y * S + 2.964e-6 * y := by
      change 1.00089 ≤ 10.36 * y * S + 2.964e-6 * y at htail
      linarith only [hratio, htail]
    _ ≤ (0.5 * S)*(y*L) + 2.964e-6 * y := add_le_add hcap le_rfl
    _ = _ := by field_simp [hL.ne']

end MertensSquareBudget


end

section

namespace MertensRemainingBudget

open Real Finset

private theorem log_trillion_upper : log ((10 : ℝ)^12) ≤ 28 := by
  apply (Real.log_le_iff_le_exp (by positivity)).2
  calc
    (10 : ℝ)^12 ≤ (2.7182818283 : ℝ)^28 := by norm_num
    _ ≤ (exp (1 : ℝ))^28 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    _ = exp 28 := by rw [← Real.exp_nat_mul]; norm_num


theorem top_relative_budget {x : ℝ} (hlo : 750000000000 ≤ x) (hhi : x ≤ 10^12) :
    (2.89e-6 : ℝ) / log x + 0.06 / (√x * log x) + 1 / x ≤ 2.964e-6 / log x := by
  have hx : 0 < x := (by norm_num : (0 : ℝ) < 750000000000).trans_le hlo
  have hy : (860000 : ℝ) ≤ √x :=
    Real.le_sqrt_of_sq_le ((by norm_num : (860000 : ℝ)^2 ≤ 750000000000).trans hlo)
  have hy0 : 0 < √x := Real.sqrt_pos.mpr hx
  have hL : 0 < log x := Real.log_pos ((by norm_num : (1 : ℝ) < 750000000000).trans_le hlo)
  have hLhi : log x ≤ 28 := (Real.log_le_log hx hhi).trans log_trillion_upper
  have h₁ : (0.06 : ℝ) / √x ≤ (0.06 : ℝ) / 860000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy
  have h₂ : log x / x ≤ (28 : ℝ) / 750000000000 :=
    div_le_div₀ (by norm_num) hLhi (by norm_num) hlo
  have hmul : 0.06 / (√x * log x) * log x = (0.06 : ℝ) / √x := by
    field_simp [hL.ne', hy0.ne']
  apply le_of_mul_le_mul_right _ hL
  rw [add_mul, add_mul, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne', hmul]
  rw [show 1 / x * log x = log x / x by ring]
  linarith only [h₁,h₂]


theorem budget_from_chebyshev {n : ℕ} (data : MertensOuterSquare.enclosure) (h₁₀ : 10^9 ≤ n) (h₁₂ : n ≤ 10^12)
    (hmid : n ≤ 750000000000 → (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ))
    (htop : 750000000000 < n → (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n) :
    ((n : ℝ) - Chebyshev.psi n) / ((n : ℝ) * log n) +
          0.06 / (√(n : ℝ) * log n) + 1 / (n : ℝ) ≤
      0.5 * (∑ p ∈ (Ioc n.sqrt MertensOuterSquare.H).filter Nat.Prime, 1 / (p : ℝ)^2) +
        2.964e-6 / log n := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hroot := Real.sqrt_pos.mpr hnpos
  have hs : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hnpos.le
  have hcomp (c : ℝ) (h : (n : ℝ) - Chebyshev.psi n ≤ c * √(n : ℝ)) :
      ((n : ℝ) - Chebyshev.psi n) / ((n : ℝ) * log n) ≤ c / (√(n : ℝ) * log n) := by
    calc
      _ ≤ (c * √(n : ℝ)) / ((n : ℝ) * log n) :=
        div_le_div_of_nonneg_right h (by positivity)
      _ = (c * √(n : ℝ)) / ((√(n : ℝ) * √(n : ℝ)) * log n) := by rw [hs]
      _ = _ := by field_simp [hroot.ne', hlog.ne']
  by_cases hm : n ≤ 750000000000
  · have hpr := MertensSquareBudget.high_range_budget data h₁₀ h₁₂
    exact (add_le_add (add_le_add (hcomp _ (hmid hm)) le_rfl) le_rfl).trans hpr
  · have hb := top_relative_budget (x := (n : ℝ))
      (by exact_mod_cast (le_of_lt (lt_of_not_ge hm)))
      (by exact_mod_cast h₁₂)
    have htail : 0 ≤ 0.5 * (∑ p ∈ (Ioc n.sqrt MertensOuterSquare.H).filter Nat.Prime, 1 / (p : ℝ)^2) :=
      mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => by positivity))
    have htop' : ((n : ℝ) - Chebyshev.psi n) / ((n : ℝ) * log n) ≤ 2.89e-6 / log (n : ℝ) := by
      calc
        _ ≤ (2.89e-6 * (n : ℝ)) / ((n : ℝ) * log n) :=
          div_le_div_of_nonneg_right (htop (lt_of_not_ge hm)) (by positivity)
        _ = _ := by field_simp
    calc
      _ ≤ 2.89e-6 / log (n : ℝ) + 0.06 / (√(n : ℝ) * log n) + 1 / (n : ℝ) :=
        (add_le_add (add_le_add htop' le_rfl) le_rfl)
      _ ≤ 2.964e-6 / log (n : ℝ) := hb
      _ ≤ _ := le_add_of_nonneg_left htail

end MertensRemainingBudget


end

section

/- Endpoint and constant lemmas adapted from Taskc98e29c7c40440bfed306184. Apache-2.0. -/
namespace MertensLowerTransferCheck

open Finset Real

noncomputable abbrev M : ℝ :=
  Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
    (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))

noncomputable def mainTerm (x : ℝ) : ℝ :=
  Real.log (Real.log x) + M - (2.964e-6 : ℝ) / Real.log x

noncomputable def intSum (n : ℕ) : ℝ :=
  ∑ p ∈ (range n).filter Nat.Prime, 1 / (p : ℝ)

theorem mainTerm_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    mainTerm a ≤ mainTerm b := by
  have hlo := Real.log_pos ha
  have hl := Real.log_le_log (zero_lt_one.trans ha) hab
  have hll := Real.log_le_log hlo hl
  have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2.964e-6) hlo hl
  exact sub_le_sub (add_le_add hll le_rfl) hd

theorem assemble
    (small : ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ)^6 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (mid : ∀ x : ℝ, (10 : ℝ)^6 < x → x ≤ (10 : ℝ)^9 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (upper : ∀ n : ℕ, 10^9 < n → n ≤ 10^12 → mainTerm n ≤ intSum n) :
    ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ)^12 →
      mainTerm x ≤ intSum (Nat.ceil x) := by
  intro x h₀ hx
  by_cases hs : x ≤ (10 : ℝ)^6
  · exact small x h₀ hs
  by_cases hm : x ≤ (10 : ℝ)^9
  · exact mid x (lt_of_not_ge hs) hm
  have hmin : (10 : ℕ)^9 < Nat.ceil x := Nat.lt_ceil.mpr (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using lt_of_not_ge hm)
  have hmax : Nat.ceil x ≤ (10 : ℕ)^12 := Nat.ceil_le.mpr (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx)
  have hxpos : (1 : ℝ) < x :=
    (by norm_num : (1 : ℝ) ≤ 10^9).trans_lt (lt_of_not_ge hm)
  apply (mainTerm_mono hxpos (Nat.le_ceil x)).trans
  exact upper _ hmin hmax

end MertensLowerTransferCheck


end

section

open Filter Real Finset
open scoped Topology

namespace MertensConditionalCompletion

open MertensLowerTransferCheck

noncomputable def remainder (n : ℕ) : ℝ :=
  ((n : ℝ) - Chebyshev.psi n) / ((n : ℝ) * log n) +
    0.06 / (√(n : ℝ) * log n) + 1 / (n : ℝ) -
    (0.5 * (∑ p ∈ (Ioc n.sqrt MertensOuterSquare.H).filter Nat.Prime, 1 / (p : ℝ)^2) +
      2.964e-6 / log n)


def SignedEstimate (n : ℕ) : Prop :=
  ∃ link : ℝ → ℝ, Tendsto link atTop (𝓝 0) ∧
    ∀ᶠ b in atTop, link b ≤ intSum n - mainTerm n + remainder n

theorem discrete_from_signed {n : ℕ} (data : MertensOuterSquare.enclosure) (hn₁ : 10^9 ≤ n) (hn₂ : n ≤ 10^12)
    (hmid : n ≤ 750000000000 → (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ))
    (htop : 750000000000 < n → (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n)
    (hsigned : SignedEstimate n) :
    mainTerm n ≤ intSum n := by
  obtain ⟨link, hlimit, hbound⟩ := hsigned
  have hbudget : remainder n ≤ 0 :=
    sub_nonpos.mpr (MertensRemainingBudget.budget_from_chebyshev data hn₁ hn₂ hmid htop)
  have hDom : ∀ᶠ b in atTop, link b ≤ intSum n - mainTerm n := by
    filter_upwards [hbound] with b hb
    exact hb.trans (add_le_of_nonpos_right hbudget)
  exact sub_nonneg.mp (le_of_tendsto hlimit hDom)


theorem target_from_inputs
    (small : ∀ x : ℝ, exp 10 < x → x ≤ (10 : ℝ)^6 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (mid : ∀ x : ℝ, (10 : ℝ)^6 < x → x ≤ (10 : ℝ)^9 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (data : MertensOuterSquare.enclosure)
    (hsigned : ∀ n : ℕ, 10^9 < n → n ≤ 10^12 → SignedEstimate n)
    (hmid : ∀ n : ℕ, 10^9 < n → n ≤ 750000000000 →
      (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ))
    (htop : ∀ n : ℕ, 750000000000 < n → n ≤ 10^12 →
      (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n) :
    (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
      (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ));
      ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ)^12 →
        Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
  apply assemble small mid
  intro n hn₁ hn₂
  exact discrete_from_signed data hn₁.le hn₂ (hmid n hn₁)
    (fun hn => htop n hn hn₂) (hsigned n hn₁ hn₂)

end MertensConditionalCompletion


end

section



section

open Finset Real Filter Topology MeasureTheory Asymptotics Mertens


namespace MertensLowerTransfer
noncomputable section

def primeSum (x : ℝ) := ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1:ℝ)/p
def strictSum (x : ℝ) := ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1:ℝ)/p
def mertensConstant := Real.eulerMascheroniConstant +
  ∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))

theorem constant_eq : mertensConstant=M := by
  let g : ℕ→ℝ := fun p => log (1-1/(p:ℝ))+1/(p:ℝ)
  have hid : (∑' p : Nat.Primes, g p.val) = ∑' n : ℕ, M_eq_summand n := by
    change (∑' p : {n : ℕ // n∈{k : ℕ | k.Prime}}, g p.val) = _
    rw [tsum_subtype (s:={k : ℕ | k.Prime}) g]
    apply tsum_congr
    intro n
    by_cases h : n.Prime <;> simp [Set.indicator,g,M_eq_summand,h]
  rw [mertensConstant,show (∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))) =
    ∑' p : Nat.Primes, g p.val from rfl,hid,tsum_M_eq_summand_eq,γ.eq_eulerMascheroni]
  ring

theorem strict_endpoints (x : ℝ) (hx : 0<x) :
    strictSum x ≤ primeSum x ∧ primeSum x ≤ strictSum x+1/x := by
  classical
  let A := (range ⌈x⌉₊).filter Nat.Prime
  let B := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have hAB : A⊆B := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    have hpx : (p:ℝ)<x := Nat.lt_ceil.mp (mem_range.mp h)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.pos,(Nat.le_floor_iff hx.le).mpr hpx.le⟩,hh⟩
  have hr (p : ℕ) (hp : p∈B \ A) : (p:ℝ)=x := by
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hp
    obtain ⟨hI,hh⟩ := mem_filter.mp hb
    refine le_antisymm ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hI).2) ?_
    by_contra! hl
    exact ha (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hl),hh⟩)
  have hc : (B \ A).card≤1 := by
    rw [card_le_one]
    intro p hp q hq
    exact_mod_cast (hr p hp).trans (hr q hq).symm
  have hsum := sum_sdiff (f:=fun p : ℕ => 1/(p:ℝ)) hAB
  have hnon : 0≤∑ p ∈ B \ A, 1/(p:ℝ) := sum_nonneg (fun p _ => by positivity)
  have hmax : (∑ p ∈ B \ A, 1/(p:ℝ)) ≤ 1/x := by
    rw [sum_congr rfl (fun (p : ℕ) hp => show 1/(p:ℝ)=1/x by rw [hr p hp]),sum_const,nsmul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right (show ((B \ A).card:ℝ)≤1 by exact_mod_cast hc) (by positivity : 0≤1/x)
  change (∑ p∈A, 1/(p:ℝ)) ≤ (∑ p∈B, 1/(p:ℝ)) ∧
    (∑ p∈B, 1/(p:ℝ)) ≤ (∑ p∈A, 1/(p:ℝ))+1/x
  constructor <;> linarith only [hsum,hnon,hmax]

end

end MertensLowerTransfer

end

section

open Complex ArithmeticFunction Finset SchoenfeldRH SchoenfeldRH.Explicit

/- Smoothed estimate adapted from qmhou, Taskbae69ead3f01988b1d051b0c, revision 12663a811. Apache-2.0. -/
namespace MertensSmoothedMid

theorem zero_weight_le (hRH : RiemannHypothesis) {B : ℝ} (hB : 1/2 ≤ B) :
    zeroSumW B ≤ 1/20 := by
  have hp : 0 < B := by linarith only [hB]
  refine (Summable.tsum_le_tsum ?_ (summable_zeroSumW hRH B hp)
    (summable_zero_inv_norm_sq hRH)).trans (tsum_zero_inv_norm_sq_le hRH)
  intro r
  have hr := riemannXi_zero_re_of_RH hRH r.2
  have hn : 0 < ‖(r : ℂ)‖ := norm_pos_iff.mpr (riemannXi_zero_ne_zero r.2)
  have hm : ‖(r : ℂ)‖ ≤ ‖((B : ℂ) + 1/2) - (r : ℂ)‖ := by
    nlinarith only [norm_sq_of_re_eq_half hr, norm_sq_shift_sub hr B,
      norm_nonneg (((B : ℂ) + 1/2) - (r : ℂ)), hn, mul_nonneg (sub_nonneg.mpr hB) (by linarith only [hB] : 0 ≤ B + 1/2)]
  rw [pow_two]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hn hn)
    (mul_le_mul_of_nonneg_left hm hn.le)


theorem smoothed_pole_error (hRH : RiemannHypothesis) (x : ℝ) (hX2 : 2 ≤ x)
    (lam : ℝ) (hlam : 1 < lam) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1-((n : ℝ)/x)^(-lam))) +
      x^lam * (LSeries (fun n => ((Λ n : ℝ) : ℂ)) (lam : ℂ)).re - lam*x/(lam-1)|
      ≤ lam * Real.sqrt x / 20 + 3 := by
  have hX : 1 ≤ x := by linarith only [hX2]
  have hX0 : 0 < x := by linarith only [hX2]
  have hl0 : 0 ≤ lam := by linarith only [hlam]
  have hne' : ∀ k : ℕ, trivZero k + ((-lam : ℝ) : ℂ) ≠ 0 := by
    intro k h
    have := congrArg re h
    rw [add_re, trivZero_re, ofReal_re, zero_re] at this
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  obtain ⟨hZs, hTs, hE⟩ := explicit_formula_real x hX (-lam) (Or.inr (by linarith)) hne'
  set S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1 - ((n : ℝ)/x)^(-lam)) with hS
  have hs : 1 < ((lam : ℝ) : ℂ).re := by rw [ofReal_re]; linarith
  have hξ : riemannXi (lam : ℂ) ≠ 0 := fun h => by linarith [(riemannXi_zero_re_mem h).2]
  have hPZ := (hasSum_hadamard_riemannXi hξ).summable.hasSum
  have hPT := (hasSum_trivZero (s := (lam : ℂ)) (by rw [ofReal_re]; linarith)).summable.hasSum
  have hL := neg_logDeriv_zeta_eq hs
  set a : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ) with ha
  have hLS : LSeries a lam = -(deriv riemannZeta lam / riemannZeta lam) := by
    have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    change LSeries a lam = _ at h1
    rw [h1, neg_div]
  set XL : ℂ := (((x : ℝ) ^ lam : ℝ) : ℂ) with hXL
  set Q : ℂ → ℂ := fun w => lam * ((x : ℝ) : ℂ) ^ w / (w * (lam - w)) with hQdef
  have hQ : ∀ w : ℂ, w ≠ 0 → (lam : ℂ) - w ≠ 0 →
      pairE x (-lam) w + XL * (1 / (lam - w) + 1 / w) = Q w := by
    intro w hw0 hwl
    have e : ((x : ℝ) : ℂ) ^ (-(((-lam : ℝ)) : ℂ)) = XL := by
      rw [hXL, ofReal_cpow hX0.le, ofReal_neg, neg_neg]
    have hwl' : w + -(lam : ℂ) ≠ 0 := fun h => hwl (by linear_combination -h)
    have hwl'' : w - (lam : ℂ) ≠ 0 := fun h => hwl (by linear_combination -h)
    unfold pairE
    rw [e]
    simp only [hQdef, ofReal_neg]
    field_simp
    ring
  set Z : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
    (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x (-lam) ρ with hZdef
  set T : ℂ := ∑' k : ℕ, pairE x (-lam) (trivZero k) with hTdef
  have hρre : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0}, (lam : ℂ) - (ρ : ℂ) ≠ 0 := fun ρ h => by
    have := congrArg re h
    rw [sub_re, ofReal_re, zero_re] at this
    linarith [(riemannXi_zero_re_mem ρ.2).2]
  have hkre : ∀ k : ℕ, (lam : ℂ) - trivZero k ≠ 0 := fun k h => by
    have := congrArg re h
    rw [sub_re, ofReal_re, zero_re, trivZero_re] at this
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hZQ : HasSum (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ)
      (Z + XL * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / ((lam : ℂ) - ρ) + 1 / ρ)) := by
    have := hZs.hasSum.add (hPZ.mul_left XL)
    have key : (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ)
        = fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x (-lam) ρ
          + XL * ((analyticOrderNatAt riemannXi ρ : ℂ) * (1 / ((lam : ℂ) - ρ) + 1 / ρ)) :=
      funext fun ρ => by rw [← hQ ρ (riemannXi_zero_ne_zero ρ.2) (hρre ρ)]; ring
    rw [key]
    exact this
  have hTQ : HasSum (fun k : ℕ => Q (trivZero k))
      (T + XL * ∑' k : ℕ, (1 / ((lam : ℂ) - trivZero k) + 1 / trivZero k)) := by
    have := hTs.hasSum.add (hPT.mul_left XL)
    have key : (fun k : ℕ => Q (trivZero k))
        = fun k => pairE x (-lam) (trivZero k)
          + XL * (1 / ((lam : ℂ) - trivZero k) + 1 / trivZero k) :=
      funext fun k => (hQ _ (trivZero_ne_zero k) (hkre k)).symm
    rw [key]
    exact this
  have h1l : (lam : ℂ) - 1 ≠ 0 := fun h => by
    have := congrArg re h
    rw [sub_re, ofReal_re, zero_re, one_re] at this
    linarith
  have hmain : (S : ℂ) + XL * LSeries a lam
      = Q 1 - (Real.log (2 * Real.pi) : ℂ)
        - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ)
        - ∑' k : ℕ, Q (trivZero k) := by
    have e1 : ((1 - (x : ℝ) ^ (-(-lam)) : ℝ) : ℂ) = 1 - XL := by
      rw [hXL, neg_neg]; push_cast; ring
    rw [hZQ.tsum_eq, hTQ.tsum_eq, ← hQ 1 one_ne_zero h1l, hE, e1, hLS, hL]
    ring
   
  set ZQ : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ with hZQdef
  set TQ : ℂ := ∑' k : ℕ, Q (trivZero k) with hTQdef
  set Lre : ℝ := (LSeries a lam).re with hLre
  have hQ1 : Q 1 = ((lam * x / (lam - 1) : ℝ) : ℂ) := by
    simp only [hQdef, cpow_one]
    push_cast
    ring
  have hre : S + (x : ℝ) ^ lam * Lre
      = lam * x / (lam - 1) - Real.log (2 * Real.pi) - ZQ.re - TQ.re := by
    have hXLre : (XL * LSeries a lam).re = (x : ℝ) ^ lam * Lre := by rw [hXL, re_ofReal_mul]
    have := congrArg re hmain
    rw [hQ1, ← ofReal_sub] at this
    simp only [add_re, sub_re, ofReal_re, hXLre] at this
    exact this
   
  have hZ : ‖ZQ‖ ≤ lam * Real.sqrt x * zeroSumW (lam - 1 / 2) := by
    refine norm_tsum_zero_le hRH (by linarith) _ _ fun ρ => ?_
    have hρ := riemannXi_zero_re_of_RH hRH ρ.2
    have hnum : ‖((x : ℝ) : ℂ) ^ (ρ : ℂ)‖ = Real.sqrt x := by
      rw [norm_cpow_eq_rpow_re_of_pos hX0, hρ, Real.sqrt_eq_rpow]
    have hden : (lam : ℂ) - (ρ : ℂ) = (((lam - 1 / 2 : ℝ) : ℂ) + 1 / 2) - (ρ : ℂ) := by
      push_cast; ring
    simp only [hQdef]
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hl0, hnum, hden]
    apply le_of_eq
    ring
   
  have hQreal : ∀ r : ℝ, Q (r : ℂ) = ((lam * (x : ℝ) ^ r / (r * (lam - r)) : ℝ) : ℂ) := by
    intro r
    simp only [hQdef]
    rw [← ofReal_cpow hX0.le]
    push_cast
    ring
  have hT : -(1 / 3 : ℝ) ≤ TQ.re := by
    have hg : HasSum (fun k : ℕ => -(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) (-(1 / 4 : ℝ) * (1 - 1 / 4)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hq : HasSum (fun k : ℕ => (Q (trivZero k)).re) TQ.re := by
      have := Complex.reCLM.hasSum hTQ.summable.hasSum
      simpa only [Complex.reCLM_apply] using this
    have hle : ∀ k : ℕ, -(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k ≤ (Q (trivZero k)).re := by
      intro k
      rw [trivZero_eq_ofReal, hQreal, ofReal_re]
      set r : ℝ := -(2 * ((k : ℝ) + 1)) with hr_def
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hr : r ≤ -2 := by rw [hr_def]; linarith
      have h2r : (2 : ℝ) ^ r = 1 / 4 * (1 / 4 : ℝ) ^ k := by
        have e : r = -(((2 * (k + 1) : ℕ)) : ℝ) := by rw [hr_def]; push_cast; ring
        rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul, ← pow_succ' (1 / 4 : ℝ) k,
          ← inv_pow]
        norm_num
      have hxr : (x : ℝ) ^ r ≤ 1 / 4 * (1 / 4 : ℝ) ^ k := by
        rw [← h2r]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) hX2 (by linarith)
      have hxr0 : 0 ≤ (x : ℝ) ^ r := by positivity
      have e : lam * (x : ℝ) ^ r / (r * (lam - r))
          = -((lam / (lam - r)) * (1 / (-r)) * (x : ℝ) ^ r) := by
        have h1 : r ≠ 0 := by linarith
        have h2 : lam - r ≠ 0 := by linarith
        field_simp
      rw [e, neg_mul, neg_le_neg_iff]
      have hA : lam / (lam - r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hA0 : 0 ≤ lam / (lam - r) := div_nonneg hl0 (by linarith)
      have hB : 1 / (-r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hB0 : 0 ≤ 1 / (-r) := div_nonneg zero_le_one (by linarith)
      calc lam / (lam - r) * (1 / (-r)) * (x : ℝ) ^ r ≤ 1 * 1 * (1 / 4 * (1 / 4 : ℝ) ^ k) := by
            gcongr
        _ = _ := by ring
    have := hasSum_le hle hg hq
    norm_num at this
    linarith
   
  have hT0 : TQ.re ≤ 0 := by
    have hq : HasSum (fun k : ℕ => (Q (trivZero k)).re) TQ.re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum hTQ.summable.hasSum)
    refine hasSum_le (g := fun _ : ℕ => (0 : ℝ)) (fun k => ?_) hq hasSum_zero
    rw [trivZero_eq_ofReal, hQreal, ofReal_re]
    have hr : -(2 * ((k : ℝ) + 1)) ≤ 0 := neg_nonpos.mpr (by positivity)
    exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg hl0 (Real.rpow_nonneg hX0.le _))
      (mul_nonpos_of_nonpos_of_nonneg hr (sub_nonneg.mpr (hr.trans hl0)))
  have hw := zero_weight_le hRH (by linarith only [hlam] : 1/2 ≤ lam-1/2)
  have hZsmall := hZ.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hl0 (Real.sqrt_nonneg x)))
  have hzlo := (neg_le_abs ZQ.re).trans (Complex.abs_re_le_norm ZQ)
  have hzhi := (le_abs_self ZQ.re).trans (Complex.abs_re_le_norm ZQ)
  change |S + x^lam * Lre - lam*x/(lam-1)| ≤ lam * Real.sqrt x / 20 + 3
  apply abs_le.mpr
  exact ⟨by linarith only [hre,hZsmall,hzhi,hT0,log_two_pi_le_two],
         by linarith only [hre,hZsmall,hzlo,hT,log_two_pi_nonneg]⟩

end MertensSmoothedMid

end

section

open scoped BigOperators
open ArithmeticFunction MeasureTheory

namespace MertensSmoothedMid

noncomputable def psiPrefix (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n

noncomputable def smoothedPrimitive (x m : ℝ) : ℝ :=
  ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1-((n : ℝ)/x)^(-m))) +
    x^m * (LSeries (fun n => ((Λ n : ℝ) : ℂ)) (m : ℂ)).re - m*x/(m-1)) /
    (m * x^m)

private theorem psiPrefix_zero_start (x : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, Λ n) = psiPrefix x := by
  symm
  apply Finset.sum_subset (fun n hn => Finset.mem_Icc.mpr
    ⟨Nat.zero_le n, (Finset.mem_Icc.mp hn).2⟩)
  intro n hn hnot
  have hnzero : n = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    exact hnot (Finset.mem_Icc.mpr ⟨hp, (Finset.mem_Icc.mp hn).2⟩)
  rw [hnzero, vonMangoldt.map_zero]

private theorem primitive_expand {x m : ℝ} (hx : 0 < x) (hm : 1 < m) :
    smoothedPrimitive x m =
      (x^(-m) * psiPrefix x - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)^(-m) * Λ n) +
        (LSeries (fun n => ((Λ n : ℝ) : ℂ)) (m : ℂ)).re) / m -
      x^(1-m)/(m-1) := by
  have hsum :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1-((n : ℝ)/x)^(-m))) =
        psiPrefix x - x^m * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)^(-m) * Λ n := by
    unfold psiPrefix
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [Real.div_rpow (Nat.cast_nonneg n) hx.le, Real.rpow_neg hx.le, div_inv_eq_mul]
    ring
  have hpow : x^m * x^(1-m) = x := by
    rw [← Real.rpow_add hx, show m + (1-m) = 1 by ring, Real.rpow_one]
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hxpow : x^m ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hpole : (m*x/(m-1))/(m*x^m) = x^(1-m)/(m-1) := by
    calc
      _ = (m*(x^m * x^(1-m))/(m-1))/(m*x^m) :=
        congrArg (fun y : ℝ => (m*y/(m-1))/(m*x^m)) hpow.symm
      _ = _ := by field_simp
  unfold smoothedPrimitive
  rw [hsum, sub_div, hpole, Real.rpow_neg hx.le]
  congr 1
  field_simp

private theorem sum_weight_between {a b m : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℝ)^(-m) * Λ n) =
      (∑ n ∈ Finset.Icc 1 ⌊b⌋₊, (n : ℝ)^(-m) * Λ n) -
      ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℝ)^(-m) * Λ n := by
  have ha' : (1 : ℕ) ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ((by norm_num : (1 : ℝ) ≤ 2).trans ha))
  have hmono := Nat.floor_mono hab
  have hsplit : Finset.Icc 1 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = Finset.Icc 1 ⌊b⌋₊ := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 1 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro n h₁ h₂
    exact ((Finset.mem_Ioc.mp h₂).1.not_ge (Finset.mem_Icc.mp h₁).2).elim
  rw [← hsplit, Finset.sum_union hd, add_sub_cancel_left]

theorem smoothedPrimitive_interval {a b m : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hm : 1 < m) :
    (∫ t in a..b, (psiPrefix t - t) * t^(-m-1)) =
      smoothedPrimitive a m - smoothedPrimitive b m := by
  have ha0 : 0 < a := (by norm_num : (0 : ℝ) < 2).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have ht0 {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hD (r : ℝ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun x : ℝ => x^r) (r * t^(r-1)) t := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id t).rpow_const (p := r) (Or.inl (ht0 ht).ne')
  have hC (r : ℝ) : ContinuousOn (fun t : ℝ => t^r) (Set.Icc a b) :=
    fun _ ht => (hD r ht).continuousAt.continuousWithinAt
  have hD' (t : ℝ) (ht : t ∈ Set.Icc a b) :
      deriv (fun x : ℝ => x^(-m)) t = -m * t^(-m-1) := (hD (-m) ht).deriv
  have hId : IntegrableOn (deriv (fun x : ℝ => x^(-m))) (Set.Icc a b) :=
    ((hC (-m-1)).const_mul (-m)).integrableOn_Icc.congr_fun
      (fun t ht => (hD' t ht).symm) measurableSet_Icc
  have hPsiInt : IntervalIntegrable (fun t => psiPrefix t * t^(-m-1)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simpa only [psiPrefix, mul_comm] using
      integrableOn_mul_sum_Icc (m := 1) (fun n => Λ n) ha0.le
        (hC (-m-1)).integrableOn_Icc
  have hPowInt : IntervalIntegrable (fun t : ℝ => t^(-m)) volume a b := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hC (-m)).integrableOn_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul (fun n => Λ n)
    (f := fun t : ℝ => t^(-m)) ha0.le hab
    (fun t ht => (hD (-m) ht).differentiableAt) hId
  have hInt :
      (∫ t in Set.Ioc a b,
        deriv (fun x : ℝ => x^(-m)) t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, Λ n) =
        -m * ∫ t in a..b, psiPrefix t * t^(-m-1) := by
    calc
      _ = ∫ t in Set.Ioc a b, -m * (psiPrefix t * t^(-m-1)) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp only
        rw [hD' t ⟨ht.1.le, ht.2⟩, psiPrefix_zero_start]
        ring
      _ = _ := by rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
  rw [psiPrefix_zero_start, psiPrefix_zero_start, hInt, sum_weight_between ha hab] at hAbel
  have hPowerEq : (∫ t in a..b, t^(-m)) = (b^(1-m) - a^(1-m))/(1-m) := by
    have hn : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact fun h => ha0.not_ge h.1
    rw [integral_rpow (Or.inr ⟨by linarith only [hm], hn⟩),
      show -m + 1 = 1-m by ring]
  have hsplit : (∫ t in a..b, (psiPrefix t - t) * t^(-m-1)) =
      (∫ t in a..b, psiPrefix t * t^(-m-1)) - ∫ t in a..b, t^(-m) := by
    calc
      _ = ∫ t in a..b, psiPrefix t * t^(-m-1) - t^(-m) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        have he : t * t^(-m-1) = t^(-m) := by
          calc
            _ = t^(1 : ℝ) * t^(-m-1) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add (ht0 ht), show 1 + (-m - 1) = -m by ring]
        dsimp only
        rw [sub_mul, he]
      _ = _ := intervalIntegral.integral_sub hPsiInt hPowInt
  rw [hsplit, hPowerEq, primitive_expand ha0 hm, primitive_expand hb0 hm]
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have h1m : 1 - m ≠ 0 := (sub_neg.mpr hm).ne
  field_simp
  linear_combination (m - 1) ^ 2 * hAbel

theorem smoothedPrimitive_abs_le (hRH : RiemannHypothesis) {x m : ℝ}
    (hx : 2 ≤ x) (hm : 1 < m) :
    |smoothedPrimitive x m| ≤ (m * Real.sqrt x / 20 + 3) / (m * x^m) := by
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 2).trans_le hx
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hd : 0 < m * x^m := mul_pos hm0 (Real.rpow_pos_of_pos hx0 _)
  unfold smoothedPrimitive
  rw [abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right (smoothed_pole_error hRH x hx m hm) hd.le

end MertensSmoothedMid

end

section

open scoped BigOperators Topology
open ArithmeticFunction Filter MeasureTheory Set

namespace MertensSmoothedMid

private noncomputable def smoothingOrder : ℝ := 17/16

private noncomputable def logFactor (t : ℝ) : ℝ :=
  (Real.log t)⁻¹ + ((Real.log t)⁻¹)^2

private noncomputable def logWeight (t : ℝ) : ℝ := t^((1:ℝ)/16) * logFactor t

private noncomputable def logWeightDeriv (t : ℝ) : ℝ :=
  t^((-15:ℝ)/16) * ((1:ℝ)/16 * logFactor t -
    (((Real.log t)⁻¹)^2 + 2*((Real.log t)⁻¹)^3))

private noncomputable def smoothedErr (t : ℝ) : ℝ :=
  (psiPrefix t - t) * t^(-smoothingOrder-1)

private theorem log_ge_twenty {x : ℝ} (hx : (10:ℝ)^9 ≤ x) : 20 ≤ Real.log x := by
  have hle : Real.log ((2:ℝ)^29) ≤ Real.log x :=
    Real.log_le_log (by positivity) ((by norm_num : (2:ℝ)^29 ≤ (10:ℝ)^9).trans hx)
  rw [Real.log_pow] at hle
  norm_num only [Nat.cast_ofNat] at hle
  linarith only [hle, Real.log_two_gt_d9]

private theorem hasDerivAt_logWeight {x : ℝ} (hx : 1 < x) :
    HasDerivAt logWeight (logWeightDeriv x) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hD : HasDerivAt (fun y : ℝ => (Real.log y)⁻¹)
      (-(x⁻¹) / (Real.log x)^2) x := (Real.hasDerivAt_log hx0.ne').inv hL
  have hU := hD.add (hD.pow 2)
  have hR : HasDerivAt (fun t : ℝ => t^((1:ℝ)/16))
      ((1:ℝ)/16 * x^((-15:ℝ)/16)) x := by
    simpa only [id_eq, one_mul, show (1:ℝ)/16 - 1 = -15/16 by norm_num] using
      (hasDerivAt_id x).rpow_const (p := (1:ℝ)/16) (Or.inl hx0.ne')
  have he : x^((1:ℝ)/16) * x⁻¹ = x^((-15:ℝ)/16) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx0, show (1:ℝ)/16 + -1 = -15/16 by norm_num]
  convert hR.mul hU using 1
  · rfl
  unfold logWeightDeriv logFactor
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show (-(15/16):ℝ) = -15/16 by ring, ← he]
  simp only [Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

private theorem smoothedErr_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable smoothedErr volume a b := by
  have ha0 : 0 < a := (by norm_num : (0:ℝ) < 2).trans_le ha
  have hD (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := ha0.trans_le ht.1
  have hp : ContinuousOn (fun t : ℝ => t^(-smoothingOrder-1)) (Icc a b) := by
    intro t ht
    exact ((hasDerivAt_id t).rpow_const (Or.inl (hD t ht).ne')).continuousAt.continuousWithinAt
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hpInt : IntegrableOn (fun t => psiPrefix t * t^(-smoothingOrder-1)) (Icc a b) := by
    simpa only [psiPrefix, mul_comm] using integrableOn_mul_sum_Icc (m := 1)
      (fun n => Λ n) ha0.le hp.integrableOn_Icc
  have hProd := (continuous_id.continuousOn.mul hp).integrableOn_Icc (μ := volume)
  convert hpInt.sub hProd using 1
  ext t
  exact sub_mul _ _ _

private theorem smoothedErr_right_continuous (t : ℝ) (ht : 0 < t) :
    ContinuousWithinAt smoothedErr (Ici t) t := by
  have hfloor : (fun x : ℝ => ⌊x⌋₊) =ᶠ[𝓝[≥] t] fun _ => ⌊t⌋₊ := by
    have hlo : ∀ᶠ x in 𝓝[≥] t, t ≤ x := self_mem_nhdsWithin
    have hhi : ∀ᶠ x in 𝓝[≥] t, x < (⌊t⌋₊ : ℝ)+1 :=
      (eventually_lt_nhds (Nat.lt_floor_add_one t)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlo, hhi] with x htx hxf
    apply le_antisymm _ (Nat.floor_mono htx)
    exact Nat.le_of_lt_succ ((Nat.floor_lt (ht.le.trans htx)).2 (by exact_mod_cast hxf))
  have hpsi : ContinuousWithinAt psiPrefix (Ici t) t := by
    apply continuousWithinAt_const.congr_of_eventuallyEq
    · exact (hfloor.fun_comp (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, (Λ n : ℝ)))
    · rfl
  exact (hpsi.sub continuousWithinAt_id).mul
    ((hasDerivAt_id t).rpow_const (p := -smoothingOrder-1) (Or.inl ht.ne')).continuousAt.continuousWithinAt

private theorem smoothedErr_measurable : Measurable smoothedErr := by
  have hpsi : Measurable psiPrefix :=
    (measurable_of_countable (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, (Λ n : ℝ))).comp Nat.measurable_floor
  let r := -smoothingOrder-1
  let f : ℝ → ℝ := fun x => Real.exp (Real.log x * r)
  have hf : Measurable f := (Real.measurable_log.mul_const _).exp
  have hform : (fun x : ℝ => x^r) =
      (Ioi 0).piecewise f ((Iio 0).piecewise (fun x => f x * Real.cos (r * Real.pi))
        (fun _ => (0:ℝ)^r)) := by
    ext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp only [Set.piecewise, ite_eq_right (show x ∉ Ioi (0:ℝ) from not_lt_of_ge h.le),
        ite_eq_left (show x ∈ Iio (0:ℝ) from h), Real.rpow_def_of_neg h, f]
    · simp only [Set.piecewise, mem_Ioi, mem_Iio, lt_self_iff_false, ite_false]
    · simp only [Set.piecewise, ite_eq_left (show x ∈ Ioi (0:ℝ) from h), Real.rpow_def_of_pos h, f]
  have hr : Measurable (fun x : ℝ => x^r) := hform ▸
    (hf.piecewise measurableSet_Ioi ((hf.mul_const _).piecewise measurableSet_Iio measurable_const))
  exact (hpsi.sub measurable_id).mul hr

private theorem primitive_continuous {a b : ℝ} (ha2 : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t => smoothedPrimitive t smoothingOrder) (uIcc a b) := by
  have hI := smoothedErr_integrable ha2 hab
  have hm : 1 < smoothingOrder := by norm_num [smoothingOrder]
  let F := fun t => smoothedPrimitive t smoothingOrder
  have hF (t : ℝ) (ht : a ≤ t) : F t = F a - ∫ s in a..t, smoothedErr s := by
    have he := smoothedPrimitive_interval ha2 ht hm
    change (∫ s in a..t, smoothedErr s) = F a - F t at he
    linarith only [he]
  have hi : IntegrableOn smoothedErr (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hI
  have hc := (continuousOn_const (c := F a)).sub
    (intervalIntegral.continuousOn_primitive_interval hi)
  apply hc.congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact hF t ht.1

private theorem logWeightDeriv_continuous {a b : ℝ} (ha2 : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn logWeightDeriv (uIcc a b) := by
  have h1 {t : ℝ} (ht : t ∈ Icc a b) : 1 < t :=
    ((by norm_num : (1:ℝ) < 2).trans_le ha2).trans_le ht.1
  rw [uIcc_of_le hab]
  have hl : ContinuousOn Real.log (Icc a b) := fun t ht =>
    (Real.continuousAt_log (zero_lt_one.trans (h1 ht)).ne').continuousWithinAt
  have hinv := hl.inv₀ (fun t ht => (Real.log_pos (h1 ht)).ne')
  have hr : ContinuousOn (fun t : ℝ => t^((-15:ℝ)/16)) (Icc a b) := fun t ht =>
    ((hasDerivAt_id t).rpow_const
      (Or.inl (zero_lt_one.trans (h1 ht)).ne')).continuousAt.continuousWithinAt
  exact hr.mul (((hinv.add (hinv.pow 2)).const_mul _).sub
    ((hinv.pow 2).add ((hinv.pow 3).const_mul 2)))

private theorem weighted_primitive_formula {a b : ℝ} (ha : (10:ℝ)^9 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, logWeight t * smoothedErr t) =
      logWeight a * smoothedPrimitive a smoothingOrder -
      logWeight b * smoothedPrimitive b smoothingOrder +
        ∫ t in a..b, logWeightDeriv t * smoothedPrimitive t smoothingOrder := by
  have ha2 : 2 ≤ a := (by norm_num : (2:ℝ) ≤ (10:ℝ)^9).trans ha
  have hm : 1 < smoothingOrder := by norm_num [smoothingOrder]
  have h1 {t : ℝ} (ht : t ∈ Icc a b) : 1 < t :=
    ((by norm_num : (1:ℝ) < 2).trans_le ha2).trans_le ht.1
  have hI : IntervalIntegrable smoothedErr volume a b := smoothedErr_integrable ha2 hab
  let F := fun t => smoothedPrimitive t smoothingOrder
  have hF (t : ℝ) (ht : a ≤ t) : F t = F a - ∫ s in a..t, smoothedErr s := by
    have he := smoothedPrimitive_interval ha2 ht hm
    change (∫ s in a..t, smoothedErr s) = F a - F t at he
    linarith only [he]
  have hFC := primitive_continuous ha2 hab
  have hWC : ContinuousOn logWeight (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hasDerivAt_logWeight (h1 ht)).continuousAt.continuousWithinAt
  have hWD := logWeightDeriv_continuous ha2 hab
  have hFD (t : ℝ) (ht : t ∈ Ioo (min a b) (max a b)) :
      HasDerivWithinAt F (-smoothedErr t) (Ioi t) t := by
    rw [min_eq_left hab, max_eq_right hab] at ht
    have ht2 := ha2.trans ht.1.le
    have htpos := (by norm_num : (0:ℝ) < 2).trans_le ht2
    have hder := intervalIntegral.integral_hasDerivWithinAt_right
      (s := Ici t) (t := Ioi t) (smoothedErr_integrable ha2 ht.1.le)
      (smoothedErr_measurable.aestronglyMeasurable.stronglyMeasurableAtFilter)
      ((smoothedErr_right_continuous t htpos).mono Ioi_subset_Ici_self)
    apply ((hder.const_sub (F a)).mono Ioi_subset_Ici_self).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with y hy
      exact hF y (ht.1.le.trans hy.le)
    · exact hF t ht.1.le
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := logWeight) (v := F) hWC hFC
    (fun t ht => by
      rw [min_eq_left hab, max_eq_right hab] at ht
      exact (hasDerivAt_logWeight (h1 ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt)
    hFD hWD.intervalIntegrable hI.neg
  simp only [mul_neg, intervalIntegral.integral_neg] at hparts
  change _ = logWeight a * F a - logWeight b * F b + _
  linarith only [hparts]

private noncomputable def errCoeff : ℝ := 501/10000

private theorem log_inv_bounds {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    0 ≤ (Real.log t)⁻¹ ∧ (Real.log t)⁻¹ ≤ 1/20 := by
  have hl := log_ge_twenty ht
  have hl' : 0 < Real.log t := (by norm_num : (0:ℝ) < 20).trans_le hl
  exact ⟨(inv_pos.mpr hl').le, by simpa only [one_div] using
    (inv_le_inv₀ hl' (by norm_num : (0:ℝ) < 20)).mpr hl⟩

private theorem logFactor_bounds {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    0 ≤ logFactor t ∧ logFactor t ≤ (21:ℝ)/20 / Real.log t := by
  obtain ⟨h0, h1⟩ := log_inv_bounds ht
  have h2 : ((Real.log t)⁻¹)^2 ≤ (1/20 : ℝ) * (Real.log t)⁻¹ := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right h1 h0
  unfold logFactor
  refine ⟨add_nonneg h0 (sq_nonneg _), ?_⟩
  rw [div_eq_mul_inv]
  linarith only [h2]

private theorem logFactor_antitone {a t : ℝ} (ha : (10:ℝ)^9 ≤ a) (ht : a ≤ t) :
    logFactor t ≤ logFactor a := by
  have ha0 : 0 < a := (by norm_num : (0:ℝ) < (10:ℝ)^9).trans_le ha
  have hLa : 0 < Real.log a := (by norm_num : (0:ℝ) < 20).trans_le (log_ge_twenty ha)
  have hL := Real.log_le_log ha0 ht
  have hi := (inv_le_inv₀ (hLa.trans_le hL) hLa).mpr hL
  exact add_le_add hi (pow_le_pow_left₀ (inv_pos.mpr (hLa.trans_le hL)).le hi 2)

private theorem logWeightDeriv_bounds {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    0 ≤ logWeightDeriv t ∧ logWeightDeriv t ≤ (1:ℝ)/16 * logFactor t * t^((-15:ℝ)/16) := by
  let u := (Real.log t)⁻¹
  obtain ⟨h0, h1⟩ := log_inv_bounds ht
  change 0 ≤ u at h0
  change u ≤ 1/20 at h1
  have h2 : u^2 ≤ (1/20 : ℝ)*u := by rw [pow_two]; exact mul_le_mul_of_nonneg_right h1 h0
  have h3 : u+2*u^2 ≤ 1/16 := by linarith only [h1, h2]
  have h4 : u^2+2*u^3 ≤ (1:ℝ)/16 * (u+u^2) := by
    calc
      _ = u*(u+2*u^2) := by ring
      _ ≤ u*(1/16) := mul_le_mul_of_nonneg_left h3 h0
      _ ≤ _ := by linarith only [sq_nonneg u]
  have hp : 0 ≤ t^((-15:ℝ)/16) := Real.rpow_nonneg
    ((by norm_num : (0:ℝ) ≤ (10:ℝ)^9).trans ht) _
  refine ⟨mul_nonneg hp (sub_nonneg.mpr h4), ?_⟩
  unfold logWeightDeriv
  rw [mul_comm ((1:ℝ)/16 * logFactor t)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp

private theorem smoothedPrimitive_decay (hRH : RiemannHypothesis) {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    |smoothedPrimitive t smoothingOrder| ≤ errCoeff * t^((1:ℝ)/2-smoothingOrder) := by
  have ht2 : 2 ≤ t := (by norm_num : (2:ℝ) ≤ (10:ℝ)^9).trans ht
  have ht0 : 0 < t := (by norm_num : (0:ℝ) < 2).trans_le ht2
  have hm : 1 < smoothingOrder := by norm_num [smoothingOrder]
  have hroot : (30000:ℝ) ≤ Real.sqrt t := by
    calc
      _ = Real.sqrt (30000^2) := by rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 30000)]
      _ ≤ _ := Real.sqrt_le_sqrt ((by norm_num : (30000:ℝ)^2 ≤ (10:ℝ)^9).trans ht)
  have hmul : (30000:ℝ) ≤ smoothingOrder * Real.sqrt t := by
    have hh := mul_le_mul_of_nonneg_right hm.le (Real.sqrt_nonneg t)
    rw [one_mul] at hh
    exact hroot.trans hh
  have hc : smoothingOrder * Real.sqrt t / 20 + 3 ≤ errCoeff * (smoothingOrder * Real.sqrt t) := by
    unfold errCoeff
    linarith only [hmul]
  have hp : 0 < t^smoothingOrder := Real.rpow_pos_of_pos ht0 _
  have hm0 : 0 < smoothingOrder := zero_lt_one.trans hm
  refine (smoothedPrimitive_abs_le hRH ht2 hm).trans
    ((div_le_div_of_nonneg_right hc (mul_nonneg hm0.le hp.le)).trans ?_)
  rw [Real.rpow_sub ht0, ← Real.sqrt_eq_rpow]
  field_simp
  exact le_rfl

private theorem err_weight_eq {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    logWeight t * smoothedErr t =
      (Chebyshev.psi t - t) * ((Real.log t+1)/(t^2*Real.log t^2)) := by
  have ht0 : 0 < t := (by norm_num : (0:ℝ) < (10:ℝ)^9).trans_le ht
  have hlog0 : 0 < Real.log t := (by norm_num : (0:ℝ) < 20).trans_le (log_ge_twenty ht)
  have hpsi : psiPrefix t = Chebyshev.psi t := by
    rfl
  have hpow : t^((1:ℝ)/16)*t^(-smoothingOrder-1) = (t^2)⁻¹ := by
    rw [← Real.rpow_add ht0, show (1:ℝ)/16+(-smoothingOrder-1) = -(2:ℝ) by norm_num [smoothingOrder],
      Real.rpow_neg ht0.le, show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast]
  have hlog : logFactor t = (Real.log t+1)/Real.log t^2 := by
    unfold logFactor
    field_simp
  unfold logWeight smoothedErr
  rw [hpsi, hlog]
  calc
    _ = (Chebyshev.psi t-t)*((t^((1:ℝ)/16)*t^(-smoothingOrder-1))*((Real.log t+1)/Real.log t^2)) := by
      ring
    _ = _ := by
      rw [hpow]
      field_simp

private theorem endpoint_bound (hRH : RiemannHypothesis) {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    |logWeight t * smoothedPrimitive t smoothingOrder| ≤
      errCoeff * logFactor t * t^(-(1:ℝ)/2) := by
  have ht0 : 0 < t := (by norm_num : (0:ℝ) < (10:ℝ)^9).trans_le ht
  have hW : 0 ≤ logWeight t :=
    mul_nonneg (Real.rpow_nonneg ht0.le _) (logFactor_bounds ht).1
  rw [abs_mul, abs_of_nonneg hW]
  refine (mul_le_mul_of_nonneg_left (smoothedPrimitive_decay hRH ht) hW).trans ?_
  unfold logWeight
  calc
    _ = errCoeff * logFactor t * (t^((1:ℝ)/16) * t^((1:ℝ)/2-smoothingOrder)) := by ring
    _ ≤ _ := by rw [← Real.rpow_add ht0, show (1:ℝ)/16+(1/2-smoothingOrder) = -1/2 by norm_num [smoothingOrder]]

private theorem weighted_deriv_bound (hRH : RiemannHypothesis) {a t : ℝ}
    (ha : (10:ℝ)^9 ≤ a) (hat : a ≤ t) :
    logWeightDeriv t * smoothedPrimitive t smoothingOrder ≤
      errCoeff * (1/16) * logFactor a * t^(-(3:ℝ)/2) := by
  have ht := ha.trans hat
  have ht0 : 0 < t := (by norm_num : (0:ℝ) < (10:ℝ)^9).trans_le ht
  have hE : 0 ≤ errCoeff := by norm_num [errCoeff]
  have hwd := logWeightDeriv_bounds ht
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) hwd.1).trans ?_
  refine (mul_le_mul hwd.2 (smoothedPrimitive_decay hRH ht) (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (logFactor_bounds ht).1) (Real.rpow_nonneg ht0.le _))).trans ?_
  calc
    _ = errCoeff * (1/16) * logFactor t * (t^((-15:ℝ)/16) * t^((1:ℝ)/2-smoothingOrder)) := by ring
    _ = errCoeff * (1/16) * logFactor t * t^(-(3:ℝ)/2) := by
      rw [← Real.rpow_add ht0,
        show (-15:ℝ)/16+(1/2-smoothingOrder) = -3/2 by norm_num [smoothingOrder]]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (logFactor_antitone ha hat) (by positivity)) (Real.rpow_nonneg ht0.le _)

private theorem inverseHalf_eq (t : ℝ) (ht : 0 ≤ t) :
    t^(-(1:ℝ)/2) = (Real.sqrt t)⁻¹ := by
  rw [neg_div, Real.rpow_neg ht, ← Real.sqrt_eq_rpow]


theorem smoothedWeightedTail_finite (hRH : RiemannHypothesis) {a b : ℝ}
    (ha : (10:ℝ)^9 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, (Chebyshev.psi t-t) * ((Real.log t+1)/(t^2*Real.log t^2))) ≤
      0.06 / (Real.sqrt a * Real.log a) + b^(-(1:ℝ)/2) := by
  have ha2 : 2 ≤ a := (by norm_num : (2:ℝ) ≤ (10:ℝ)^9).trans ha
  have hb := ha.trans hab
  have ha0 : 0 < a := (by norm_num : (0:ℝ) < 2).trans_le ha2
  have hl0 : 0 < Real.log a := (by norm_num : (0:ℝ) < 20).trans_le (log_ge_twenty ha)
  have hroot0 : 0 < Real.sqrt a := Real.sqrt_pos_of_pos ha0
  have hE : 0 ≤ errCoeff := by norm_num [errCoeff]
  have hE' : errCoeff ≤ 1 := by norm_num [errCoeff]
  have hB : 0 ≤ b^(-(1:ℝ)/2) := Real.rpow_nonneg (ha0.le.trans hab) _
  have hterm (t : ℝ) (ht : (10:ℝ)^9 ≤ t) : errCoeff * logFactor t ≤ 1 := by
    have hU := (logFactor_bounds ht).2
    rw [div_eq_mul_inv] at hU
    have hi := (log_inv_bounds ht).2
    have hu1 : logFactor t ≤ 1 := by linarith only [hU, hi]
    exact (mul_le_mul hE' hu1 (logFactor_bounds ht).1 zero_le_one).trans (by rw [one_mul])
  have hbEnd : -(logWeight b * smoothedPrimitive b smoothingOrder) ≤ b^(-(1:ℝ)/2) :=
    (neg_le_abs _).trans ((endpoint_bound hRH hb).trans
      ((mul_le_mul_of_nonneg_right (hterm b hb) hB).trans (by rw [one_mul])))
  have hleftEnd : logWeight a * smoothedPrimitive a smoothingOrder ≤
      errCoeff * logFactor a * a^(-(1:ℝ)/2) :=
    (le_abs_self _).trans (endpoint_bound hRH ha)
  have hintegrableLower :
      IntervalIntegrable (fun t => logWeightDeriv t * smoothedPrimitive t smoothingOrder) volume a b :=
    ((logWeightDeriv_continuous ha2 hab).mul (primitive_continuous ha2 hab)).intervalIntegrable
  have hV : ContinuousOn (fun t : ℝ => t^(-(3:ℝ)/2)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    exact ((hasDerivAt_id t).rpow_const (Or.inl (ha0.trans_le ht.1).ne')).continuousAt.continuousWithinAt
  have hK : 0 ≤ errCoeff * (1/16) * logFactor a :=
    mul_nonneg (mul_nonneg hE (by norm_num)) (logFactor_bounds ha).1
  have hi :
      (∫ t in a..b, logWeightDeriv t * smoothedPrimitive t smoothingOrder) ≤
        errCoeff * (1/16) * logFactor a * (2*a^(-(1:ℝ)/2)) := by
    refine (intervalIntegral.integral_mono_on hab hintegrableLower (hV.const_mul _).intervalIntegrable
      (fun t ht => weighted_deriv_bound hRH ha ht.1)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hK
    have hn : (0:ℝ) ∉ uIcc a b := by
      rw [uIcc_of_le hab]
      exact fun ht => ha0.not_ge ht.1
    rw [integral_rpow (Or.inr ⟨by norm_num, hn⟩),
      show -(3:ℝ)/2+1 = -(1:ℝ)/2 by norm_num]
    linarith only [hB]
  have hmain :
      errCoeff * logFactor a * a^(-(1:ℝ)/2) +
        errCoeff * (1/16) * logFactor a * (2*a^(-(1:ℝ)/2)) ≤
        0.06 / (Real.sqrt a * Real.log a) := by
    calc
      _ = (errCoeff*(9/8))*logFactor a*a^(-(1:ℝ)/2) := by ring
      _ ≤ (errCoeff*(9/8))*((21:ℝ)/20/Real.log a)*a^(-(1:ℝ)/2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (logFactor_bounds ha).2 (by positivity))
          (Real.rpow_nonneg ha0.le _)
      _ = (errCoeff*(9/8)*(21/20))/(Real.sqrt a*Real.log a) := by
        rw [inverseHalf_eq a ha0.le]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num [errCoeff]) (mul_nonneg hroot0.le hl0.le)
  calc
    _ = ∫ t in a..b, logWeight t * smoothedErr t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact (err_weight_eq (ha.trans ht.1)).symm
    _ ≤ _ := by
      rw [weighted_primitive_formula ha hab]
      linarith only [hleftEnd, hbEnd, hi, hmain]

theorem smoothedWeightedTail (hRH : RiemannHypothesis) {a : ℝ} (ha : (10:ℝ)^9 ≤ a) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ b ≥ a,
      (∫ t in a..b, (Chebyshev.psi t-t) * ((Real.log t+1)/(t^2*Real.log t^2))) ≤
        0.06 / (Real.sqrt a * Real.log a) + e b :=
  ⟨fun b => b^(-(1:ℝ)/2), by
      simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2),
    fun _ hb => smoothedWeightedTail_finite hRH ha hb⟩

end MertensSmoothedMid

end

section

open Finset Real ArithmeticFunction

namespace MertensSmoothedMid

noncomputable def mangoldtHarmonic (n : ℕ) : ℝ := vonMangoldt n / ((n : ℝ) * Real.log n)

private theorem prime_weight {p : ℕ} (hp : p.Prime) : mangoldtHarmonic p = 1 / (p : ℝ) := by
  have ht : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [mangoldtHarmonic, vonMangoldt_apply_prime hp]
  field_simp [(log_pos ht).ne', (zero_lt_one.trans ht).ne']

private theorem square_weight {p : ℕ} (hp : p.Prime) :
    mangoldtHarmonic (p^2) = (1/2 : ℝ) * (1/(p : ℝ)^2) := by
  have ht : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [mangoldtHarmonic, vonMangoldt_apply_pow (by decide : 2 ≠ 0), vonMangoldt_apply_prime hp,
    Nat.cast_pow, log_pow]
  field_simp [(log_pos ht).ne', (zero_lt_one.trans ht).ne']
  ring


theorem prime_square_correction (X Y H : ℕ) (hX : 1 ≤ X) (hH : H^2 ≤ Y) :
    (∑ p ∈ (Ioc X Y).filter Nat.Prime, 1/(p : ℝ)) +
      (1/2 : ℝ) * (∑ p ∈ (Ioc X.sqrt H).filter Nat.Prime, 1/(p : ℝ)^2) ≤
      ∑ n ∈ Ioc X Y, mangoldtHarmonic n := by
  classical
  let primes := (Ioc X Y).filter Nat.Prime
  let roots := (Ioc X.sqrt H).filter Nat.Prime
  let squares := roots.image (fun p => p^2)
  have disjoint_sets : Disjoint primes squares := by
    apply Finset.disjoint_left.mpr
    intro n hn hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)) (Finset.mem_filter.mp hn).2
  have inside : primes ∪ squares ⊆ Ioc X Y := by
    intro n hn
    rcases Finset.mem_union.mp hn with hp | hs
    · exact (Finset.mem_filter.mp hp).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      have hr := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨Nat.sqrt_lt'.mp hr.1, (Nat.pow_le_pow_left hr.2 2).trans hH⟩
  have hpr : (∑ p ∈ primes, 1/(p : ℝ)) = ∑ p ∈ primes, mangoldtHarmonic p :=
    Finset.sum_congr rfl (fun p hp => (prime_weight (Finset.mem_filter.mp hp).2).symm)
  have hsq : (1/2 : ℝ) * (∑ p ∈ roots, 1/(p : ℝ)^2) = ∑ n ∈ squares, mangoldtHarmonic n := by
    rw [Finset.mul_sum]
    change _ = ∑ n ∈ roots.image (fun p => p^2), mangoldtHarmonic n
    rw [Finset.sum_image (fun p _ q _ he => by nlinarith only [he, Nat.zero_le p, Nat.zero_le q])]
    exact Finset.sum_congr rfl (fun p hp => (square_weight (Finset.mem_filter.mp hp).2).symm)
  change (∑ p ∈ primes, _) + (1/2 : ℝ) * (∑ p ∈ roots, _) ≤ _
  rw [hpr, hsq, ← Finset.sum_union disjoint_sets]
  apply Finset.sum_le_sum_of_subset_of_nonneg inside
  intro n hn _
  have h1 : 1 < (n : ℝ) := by exact_mod_cast hX.trans_lt (Finset.mem_Ioc.mp hn).1
  exact div_nonneg vonMangoldt_nonneg (mul_nonneg (Nat.cast_nonneg n) (log_nonneg h1.le))

end MertensSmoothedMid

end

section

open Finset Real MeasureTheory GoldbachMertensSum
open scoped Interval

namespace MertensSmoothedMid

private theorem psi_prefix (t : ℝ) :
    Chebyshev.psi t = ∑ n ∈ Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
  have hi : Icc 0 ⌊t⌋₊ = insert 0 (Ioc 0 ⌊t⌋₊) := by
    ext n
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  rw [Chebyshev.psi, hi, sum_insert (by simp only [mem_Ioc, lt_self_iff_false, false_and, not_false_eq_true])]
  rw [ArithmeticFunction.map_zero, zero_add]

theorem harmonic_increment {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, mangoldtHarmonic n) - (log (log b) - log (log a)) =
      (Chebyshev.psi b - b)*w b - (Chebyshev.psi a-a)*w a +
      ∫ t in a..b, (Chebyshev.psi t-t)*g t := by
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ w t :=
    fun t ht => (w_hasDerivAt (ha.trans ht.1)).differentiableAt
  have hderiv : IntegrableOn (deriv w) (Set.Icc a b) := by
    apply ((g_continuousOn ha).neg.congr ?_).integrableOn_Icc
    intro t ht
    exact (w_hasDerivAt (ha.trans ht.1)).deriv
  have h := sum_mul_eq_sub_sub_integral_mul ArithmeticFunction.vonMangoldt
    (show 0 ≤ a by linarith only [ha]) hab hdiff hderiv
  rw [← intervalIntegral.integral_of_le hab] at h
  simp_rw [← psi_prefix] at h
  have hw (n : ℕ) : mangoldtHarmonic n = w n * ArithmeticFunction.vonMangoldt n := by
    dsimp only [mangoldtHarmonic, w]
    ring
  have hneg : (∫ t in a..b, deriv w t * Chebyshev.psi t) = -(∫ t in a..b, Chebyshev.psi t*g t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    change deriv w t * Chebyshev.psi t = -(Chebyshev.psi t * g t)
    rw [(w_hasDerivAt (ha.trans ht.1)).deriv]
    ring
  have hi : IntervalIntegrable (fun t => Chebyshev.psi t*g t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hgi : IntegrableOn g (Set.Icc a b) volume := (g_continuousOn ha).integrableOn_Icc
    have hsi := integrableOn_mul_sum_Icc (m := 0) ArithmeticFunction.vonMangoldt
      (show 0 ≤ a by linarith only [ha]) hgi
    simpa only [← psi_prefix, mul_comm] using hsi
  have hbase := GoldbachMertensSmooth.baseline ha hab
  change b*w b - a*w a + (∫ t in a..b, t*g t) = _ at hbase
  have hsub : (∫ t in a..b, (Chebyshev.psi t-t)*g t) =
      (∫ t in a..b, Chebyshev.psi t*g t) - (∫ t in a..b, t*g t) := by
    simp only [sub_mul]
    exact intervalIntegral.integral_sub hi (GoldbachMertensSmooth.baseline_integrable ha hab)
  simp_rw [hw]
  rw [hsub]
  rw [hneg] at h
  linarith only [h, hbase]

end MertensSmoothedMid

end

section

open Finset Filter Topology Real MeasureTheory Asymptotics Mertens MertensLowerTransfer
open GoldbachMertensSum
open scoped Interval

namespace MertensSmoothedMid

private theorem prime_sum_increment {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p : ℝ)) = primeSum b-primeSum a := by
  unfold primeSum
  have eq : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
      (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
  have hd := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
    (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
  rw [eq, sum_union hd]
  ring

theorem closed_signed_estimate (hRH : RiemannHypothesis) {n : ℕ}
    (hn : (10 : ℕ)^9 ≤ n) : MertensConditionalCompletion.SignedEstimate n := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn_pos : 0 < (n : ℝ) := by linarith only [hn₂]
  have hn9 : (10 : ℝ)^9 ≤ n := by exact_mod_cast (show (10 : ℕ)^9 ≤ n by omega)
  obtain ⟨e, he0, he⟩ := smoothedWeightedTail hRH hn9
  have hE : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have hinv : Tendsto (fun b : ℝ => (log 4+4)/log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  let link : ℝ → ℝ := fun b => E₂p b - (log 4+4)/log b - e b
  have hlim : Tendsto link atTop (𝓝 0) := by
    simpa only [link, sub_zero] using (hE.sub hinv).sub he0
  refine ⟨link, hlim, ?_⟩
  filter_upwards [eventually_ge_atTop (n : ℝ),
    eventually_ge_atTop (((MertensOuterSquare.H : ℕ)^2 : ℕ) : ℝ)] with b hnb hHb
  have hH : (MertensOuterSquare.H : ℕ)^2 ≤ ⌊b⌋₊ := Nat.le_floor hHb
  have hcor := prime_square_correction n ⌊b⌋₊ MertensOuterSquare.H (by omega) hH
  have hinc := harmonic_increment hn₂ hnb
  have hsum := prime_sum_increment hnb
  rw [Nat.floor_natCast] at hinc hsum
  rw [hsum] at hcor
  have hstrict := (strict_endpoints n hn_pos).2
  have hbias : E₂p b = primeSum b - log (log b) - mertensConstant := by
    rw [constant_eq]
    rfl
  have hlarge : (Chebyshev.psi b-b)*w b ≤ (log 4+4)/log b := by
    have hb0 := hn_pos.trans_le hnb
    have hlb : 0 < log b := Real.log_pos (by linarith only [hn₂,hnb])
    rw [w, ← div_eq_mul_one_div, div_le_div_iff₀ (mul_pos hb0 hlb) hlb]
    have hψb := Chebyshev.psi_le_const_mul_self hb0.le
    exact (mul_le_mul_of_nonneg_right ((sub_le_self _ hb0.le).trans hψb) hlb.le).trans_eq (by ring)
  have hweight := he b hnb
  change (∫ t in (n:ℝ)..b, (Chebyshev.psi t-t)*g t) ≤
    0.06 / (√(n:ℝ)*log n) + e b at hweight
  have hw : ((n : ℝ) - Chebyshev.psi n) / ((n : ℝ) * log n) =
      -((Chebyshev.psi n - n) * w n) := by rw [w]; ring
  dsimp only [link, MertensConditionalCompletion.remainder, MertensLowerTransferCheck.mainTerm]
  rw [hbias, hw]
  have hSumN : MertensLowerTransferCheck.intSum n = strictSum n := by
    simp only [MertensLowerTransferCheck.intSum, strictSum, Nat.ceil_natCast]
  rw [hSumN]
  change _ ≤ strictSum n - (log (log n) + mertensConstant - 2.964e-6 / log n) + _
  linear_combination hcor + hinc + hstrict + hweight + hlarge

end MertensSmoothedMid

end


namespace MertensConditionalCompletion

open Real MertensLowerTransferCheck


theorem target_from_relative_chebyshev
    (small : ∀ x : ℝ, exp 10 < x → x ≤ (10 : ℝ)^6 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (mid : ∀ x : ℝ, (10 : ℝ)^6 < x → x ≤ (10 : ℝ)^9 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (data : MertensOuterSquare.enclosure)
    (hmid : ∀ n : ℕ, 10^9 < n → n ≤ 750000000000 →
      (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ))
    (htop : ∀ n : ℕ, 750000000000 < n → n ≤ 10^12 →
      (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n) :
    (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
      (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ));
      ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ)^12 →
        Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :=
  target_from_inputs small mid data
    (fun _ hn _ => MertensSmoothedMid.closed_signed_estimate riemannHypothesis hn.le) hmid htop

end MertensConditionalCompletion


end

section

open Finset Real

namespace MertensConditionalCompletion


theorem mid_chebyshev_from_leaves
    (leaf10 : ∀ t : ℝ, (10 : ℝ)^8 ≤ t → t ≤ (10 : ℝ)^10 →
      |Chebyshev.psi t-t| ≤ 0.94 * √t ∧ 0 ≤ t)
    (leaf25 : ∀ t : ℝ, (10 : ℝ)^10 ≤ t → t ≤ 25 * (10 : ℝ)^9 →
      |Chebyshev.psi t-t| ≤ 0.94 * √t)
    (leaf50 : ∀ t : ℝ, 25 * (10 : ℝ)^9 < t → t ≤ 5 * (10 : ℝ)^10 →
      |Chebyshev.psi t-t| ≤ 0.94 * √t)
    (leaf100 : ∀ t : ℝ, (49863999504 : ℝ) ≤ t → t ≤ 100000612368 →
      |Chebyshev.psi t-t| ≤ 0.94 * √t)
    (leaf550 : ∀ t : ℝ, (10 : ℝ)^11 ≤ t → t ≤ ((10 : ℝ)^11 + (10 : ℝ)^12)/2 →
      |Chebyshev.psi t-t| ≤ 0.94 * √t)
    (leaf750 : ∀ n : ℕ, 500000000000 ≤ n → n ≤ 10^12 → n ≤ 750000000000 →
      |(∑ i ∈ range (n+1), ArithmeticFunction.vonMangoldt i) - (n:ℝ)| ≤
        (94/100 : ℝ)*√(n:ℝ)) :
    ∀ n : ℕ, 10^9 < n → n ≤ 750000000000 →
      (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ) := by
  intro n hnlo hnhi
  have hnloR : (10 : ℝ)^9 ≤ n := by exact_mod_cast hnlo.le
  suffices h : |Chebyshev.psi (n:ℝ) - (n:ℝ)| ≤ 0.94 * √(n:ℝ) by
    have h₁ := (abs_le.mp h).1
    linarith only [h₁]
  by_cases h10 : (n : ℝ) ≤ (10 : ℝ)^10
  · exact (leaf10 n ((by norm_num : (10 : ℝ)^8 ≤ 10^9).trans hnloR) h10).1
  by_cases h25 : (n:ℝ) ≤ 25 * (10:ℝ)^9
  · exact leaf25 n (lt_of_not_ge h10).le h25
  by_cases h50 : (n:ℝ) ≤ 5 * (10:ℝ)^10
  · exact leaf50 n (lt_of_not_ge h25) h50
  by_cases h100 : (n : ℝ) ≤ (10 : ℝ)^11
  · apply leaf100 n
    · exact (by norm_num : (49863999504:ℝ) ≤ 5 * (10:ℝ)^10).trans
        (lt_of_not_ge h50).le
    · exact h100.trans (by norm_num)
  by_cases h550 : n ≤ 550000000000
  · apply leaf550 n (lt_of_not_ge h100).le
    exact (show (n : ℝ) ≤ 550000000000 by exact_mod_cast h550).trans (by norm_num)
  · have hh := leaf750 n (by omega) (by omega) hnhi
    have hsum : ∑ i ∈ range (n+1), ArithmeticFunction.vonMangoldt i = Chebyshev.psi n := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
    rw [hsum, show (94/100 : ℝ) = 0.94 by norm_num] at hh
    exact hh

end MertensConditionalCompletion


end

section

open Real

namespace MertensConditionalCompletion

theorem high_chebyshev_from_abs
    (bound : ∀ x : ℝ, 750000000000 < x → x ≤ (10 : ℝ)^12 →
      |Chebyshev.psi x - x| ≤ 0.94 * √x) :
    ∀ n : ℕ, 750000000000 < n → n ≤ 10^12 →
      (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n := by
  intro n hlo hhi
  have hxlo : (750000000000 : ℝ) < n := by exact_mod_cast hlo
  have hxhi : (n : ℝ) ≤ (10 : ℝ)^12 := by exact_mod_cast hhi
  have hroot : (860000 : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le
    ((by norm_num : (860000 : ℝ)^2 ≤ 750000000000).trans hxlo.le)
  have hscale : (0.94 : ℝ) ≤ 2.89e-6 * √(n : ℝ) := by linarith only [hroot]
  have hpsi : (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ) := by
    have hr := (abs_le.mp (bound n hxlo hxhi)).1
    linarith only [hr]
  calc
    _ ≤ 0.94 * √(n : ℝ) := hpsi
    _ ≤ (2.89e-6 * √(n : ℝ)) * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

end MertensConditionalCompletion


namespace MertensConditionalCompletion


theorem high_chebyshev_from_checkpoints
    (checkpoints : ∀ j : ℕ, 750000000000 + 1300000 * j ≤ 10^12 →
      let a : ℕ := 750000000000 + 1300000 * j
      (a : ℝ) - Chebyshev.psi a ≤ 1.1e-6 * a) :
    ∀ n : ℕ, 750000000000 < n → n ≤ 10^12 →
      (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n := by
  intro n hlo hhi
  let j := (n - 750000000000) / 1300000
  let a := 750000000000 + 1300000 * j
  have ha : a ≤ n := by dsimp [a,j]; omega
  have hs : n ≤ a + 1300000 := by dsimp [a,j]; omega
  have hmono := Chebyshev.psi_mono (show (a:ℝ) ≤ n by exact_mod_cast ha)
  have hdist : (n : ℝ) ≤ (a : ℝ) + 1300000 := by exact_mod_cast hs
  have har : (a : ℝ) ≤ n := by exact_mod_cast ha
  have hloR : (750000000000 : ℝ) ≤ n := by exact_mod_cast hlo.le
  have hseed := checkpoints j (ha.trans hhi)
  change (a : ℝ) - Chebyshev.psi a ≤ 1.1e-6 * a at hseed
  linarith only [hmono,hdist,har,hloR,hseed]

end MertensConditionalCompletion


namespace MertensConditionalCompletion

open Finset

theorem high_chebyshev_from_mangoldt
    (bound : ∀ n : ℕ, 750000000000 < n → n ≤ 10^12 →
      |(∑ i ∈ range (n+1), ArithmeticFunction.vonMangoldt i) - (n : ℝ)| ≤
        (94/100 : ℝ) * √(n : ℝ)) :
    ∀ n : ℕ, 750000000000 < n → n ≤ 10^12 →
      (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n := by
  intro n hlo hhi
  have hloR : (750000000000 : ℝ) ≤ n := by exact_mod_cast hlo.le
  have hroot : (860000 : ℝ) ≤ √(n : ℝ) :=
    Real.le_sqrt_of_sq_le ((by norm_num : (860000 : ℝ)^2 ≤ 750000000000).trans hloR)
  have hz : (0.94 : ℝ) ≤ 2.89e-6 * √(n : ℝ) := by linarith only [hroot]
  have hsum : ∑ i ∈ range (n+1), ArithmeticFunction.vonMangoldt i = Chebyshev.psi n := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  have hψ := bound n hlo hhi
  rw [hsum, show (94/100 : ℝ) = 0.94 by norm_num] at hψ
  have hone := (abs_le.mp hψ).1
  calc
    _ ≤ 0.94 * √(n : ℝ) := by linarith only [hone]
    _ ≤ (2.89e-6 * √(n : ℝ)) * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

end MertensConditionalCompletion


end


private theorem mertensMidRangeLower_inline : (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 → Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) := by
  apply MertensConditionalCompletion.target_from_relative_chebyshev
  · intro x hx hx₁
    exact (Conjectures.Cuts.Task405ad22f3ddbf08b772029c0 x hx hx₁).1
  · intro x hx hx₁
    exact (Conjectures.Cuts.Task13c79ee6587a766928235438 x hx hx₁).1
  · intro n hn hb
    have hN := Conjectures.Cuts.Task13c79ee6587a766928235438 (n : ℝ) (by exact_mod_cast hn) (by exact_mod_cast hb)
    simpa only [MertensOuterSquare.sumBelow, Nat.ceil_natCast] using hN
  · exact MertensConditionalCompletion.mid_chebyshev_from_leaves
      Conjectures.Cuts.Taska94d632967570e9e5d4aeac8
      Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
      Conjectures.Cuts.Task37c554ff148b52930367d702
      W11bLeaf.both
      Conjectures.Cuts.Task7009fae2c18e45438884b677
      Conjectures.Cuts.Task67355b135a5a1ae0ca134930
  ·
    apply MertensConditionalCompletion.high_chebyshev_from_mangoldt
    intro n hlo hhi
    exact Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838 n (by omega) hhi hlo.le

theorem Conjectures.Cuts.Task1b4556b51c2036da40676042 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℕ), Real.exp (10 : ℝ) < ↑x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) →
      Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  intro x1 x2 hlo hhi
  have h := mertensMidRangeLower_inline (x2 : ℝ) hlo (by exact_mod_cast hhi)
  rw [Nat.ceil_natCast] at h
  have hc : (2964e-9 : ℝ) = (2.964e-6 : ℝ) := by norm_num
  rw [hc]
  exact h
