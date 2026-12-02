import Submission.AdaptiveNative.OptimalCoefficientNumerics
import Submission.AdaptiveEnvelopeLocalKernel
import Mathlib.Tactic.FieldSimp

/-! A second-order work bound for Bebel's uniform exact DFT program. -/

namespace CriticalDFT
open Real Filter
noncomputable section

def logDrop := log (3/2:ℝ)
def secondOrder (C B A x : ℝ) := C*sqrt x+B*(log (1+x))^2+A*log (1+x)

/-- At the exact quadratic-log coefficient the remaining per-level loss is
bounded. A linear-log term with one fixed coefficient pays that loss. -/
theorem secondOrder_drop {C a B p : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hc : C*(1-sqrt (2/3:ℝ))=a) (hb : 2*B*logDrop=p) (K : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 0 ≤ y →
      y ≤ (2/3)*x+8*sqrt x+41 →
      K+p*log (1+x)+a*sqrt x+secondOrder C B A y ≤ secondOrder C B A x := by
  let A := 4*(max 0 K+10*C+405*B+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop (1000000:ℝ)] with x hx
  intro y hy hyx
  have hx0 : 0 ≤ x := by linarith
  have hs := sq_sqrt hx0
  have hrs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)
  have hr : (4/5:ℝ) ≤ sqrt (2/3:ℝ) := le_sqrt_of_sq_le (by norm_num)
  have hs1 : 1000 ≤ sqrt x := le_sqrt_of_sq_le (by nlinarith)
  have hroot : sqrt y ≤ sqrt (2/3:ℝ)*sqrt x+10 := by
    apply (sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    have he : (sqrt (2/3:ℝ)*sqrt x)^2=(2/3)*x := by rw [mul_pow,hrs,hs]
    nlinarith only [he,hyx,mul_le_mul_of_nonneg_right hr (sqrt_nonneg x),hs1]
  have hd : (2/5:ℝ) ≤ logDrop := by
    have h := le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    norm_num at h
    exact h
  have hd1 : logDrop ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
    dsimp only [logDrop]; linarith
  let e := 100/sqrt x
  have hsp : 0 < sqrt x := by linarith
  have he := div_mul_cancel₀ (100:ℝ) hsp.ne'
  change e*sqrt x=100 at he
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1/10 := (div_le_iff₀ hsp).mpr (by linarith)
  have hex : e*x=100*sqrt x := by
    calc e*x = (e*sqrt x)*sqrt x := by rw [mul_assoc,←pow_two,hs]
         _ = _ := by rw [he]
  have hratio : (1+y)*(3/2:ℝ) ≤ (1+x)*(1+e) := by nlinarith only [hyx,hex,he0,hs1]
  have hlog := log_le_log (show 0 < (1+y)*(3/2:ℝ) by positivity) hratio
  rw [log_mul (by positivity) (by norm_num), log_mul (by positivity) (by positivity)] at hlog
  change log (1+y)+logDrop ≤ _ at hlog
  have hylog : log (1+y) ≤ log (1+x)-logDrop+e := by
    linarith [log_le_sub_one_of_pos (show 0<1+e by positivity)]
  have hlogx : log (1+x) ≤ 2*sqrt x := by
    have h := log_le_log (show 0<1+x by linarith)
      (show 1+x ≤ (1+sqrt x)^2 by nlinarith [sqrt_nonneg x])
    rw [log_pow] at h
    push_cast at h
    linarith [log_le_sub_one_of_pos (show 0<1+sqrt x by positivity)]
  have hy0 : 0 ≤ log (1+y) := log_nonneg (by linarith)
  have hquad := pow_le_pow_left₀ hy0 hylog 2
  have hmul := mul_le_mul_of_nonneg_right hlogx he0
  have he2 := pow_le_pow_left₀ he0 he1 2
  have hd2 := pow_le_pow_left₀ (show 0 ≤ logDrop by linarith) hd1 2
  have hdiff : (log (1+y))^2 ≤ (log (1+x))^2-2*logDrop*log (1+x)+405 := by
    nlinarith only [hquad,hmul,he,he2,hd2,mul_nonneg (show 0 ≤ logDrop by linarith) he0]
  have hlin : log (1+y) ≤ log (1+x)-1/4 := by linarith
  have hpay : K+10*C+405*B ≤ A/4 := by dsimp [A]; linarith [le_max_right 0 K]
  have hcancel := congrArg (· * sqrt x) hc
  have hpcancel := congrArg (· * log (1+x)) hb
  unfold secondOrder
  nlinarith only [hpay,hcancel,hpcancel,mul_le_mul_of_nonneg_left hroot hC,
    mul_le_mul_of_nonneg_left hdiff hB,mul_le_mul_of_nonneg_left hlin hA]

#print axioms secondOrder_drop
end
end CriticalDFT

namespace CriticalDFT
open Real AdaptiveDFT AdaptiveDFT.AdaptiveWalshRecurrence
noncomputable section

def massConstant : ℝ := log 48 + 5/2*log 100+9

/-- Keep the square root on the middle dimension and the exact incidence polynomial. -/
theorem covering_mass (k : ℕ) :
    let m := linearQueryCount k
    8*(RectangleAxisEnvelope.coverFactor m:ℝ)*sqrt (2*(linearMiddleDimension m:ℝ)) ≤
      exp (massConstant+5/4*log (1+logWidth k)+2*sqrt (log 3/3)*sqrt (logWidth k)) := by
  intro m
  let L := linearLabelWidth m
  let b := linearAlphabetBits m
  let x := logWidth k
  let P := 1+(L:ℝ)+(b:ℝ)
  let T := (3:ℝ)^L
  let q := (2:ℝ)^b
  have hx : 0 ≤ x := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hl := Nat.cast_nonneg (α:=ℝ) L
  have hb := Nat.cast_nonneg (α:=ℝ) b
  have hP : 0<P := by dsimp only [P]; positivity
  have hT : 0 ≤ T := by positivity
  have hq : 0 ≤ q := by positivity
  have hdim : linearMiddleDimension m ≤ (L+2)*2^b := by
    have hl := Nat.mul_le_mul_left L (Nat.sub_le (2^b) 2)
    have hp : 1 ≤ (2:ℕ)^b := Nat.one_le_pow _ _ (by decide)
    change 2+L*(2^b-2) ≤ _
    rw [Nat.add_mul]
    omega
  have hd : (linearMiddleDimension m:ℝ) ≤ ((L:ℝ)+2)*q := by dsimp only [q]; exact_mod_cast hdim
  have hsize : sqrt (2*(linearMiddleDimension m:ℝ)) ≤ 2*sqrt P*sqrt q := by
    apply (sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,sq_sqrt hP.le,sq_sqrt hq]
    dsimp only [P]
    nlinarith only [hd,mul_nonneg hl hq,mul_nonneg hb hq]
  have hinc : (RectangleAxisEnvelope.coverFactor m:ℝ) ≤ 3*T*P^2 := by
    have h2 : (2:ℕ)^(L-1) ≤ 3^L :=
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (Nat.pow_le_pow_left (by decide) _)
    have h2r : (2:ℝ)^(L-1) ≤ T := by dsimp [T]; exact_mod_cast h2
    have hprod : 1+(L:ℝ)*b ≤ P^2 := by
      dsimp [P]; nlinarith only [hl,hb,sq_nonneg (L:ℝ),sq_nonneg (b:ℝ),mul_nonneg hl hb]
    have hunit : 1 ≤ P^2 := by dsimp [P]; nlinarith only [hl,hb,sq_nonneg ((L:ℝ)+b)]
    change ((2^(L-1)+2*(3^L*(1+L*b)):ℕ):ℝ) ≤ _
    push_cast
    change (2:ℝ)^(L-1)+2*(T*(1+(L:ℝ)*(b:ℝ))) ≤ 3*T*P^2
    nlinarith only [h2r,mul_le_mul_of_nonneg_left hprod hT,mul_le_mul_of_nonneg_left hunit hT]
  have hbal := linearQuery_label_balance k
  change (L:ℝ)*log 3+(b:ℝ)*log 2/2 ≤ 2*sqrt (log 3/3)*sqrt x+9 at hbal
  have h2 := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith [Real.log_two_gt_d9]) hb
  have h3 := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 3 by linarith [Real.log_three_gt_d9]) hl
  have hbase : sqrt (log 3/3) ≤ 1 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith [Real.log_three_lt_d9]⟩
  have hlabel : P ≤ 37+8*sqrt x := by
    dsimp only [P]
    nlinarith only [hl,h2,h3,hbal,mul_le_mul_of_nonneg_right hbase (sqrt_nonneg x)]
  have hPbound : P ≤ 100*sqrt (1+x) := by
    have hu : 1 ≤ sqrt (1+x) := le_sqrt_of_sq_le (by nlinarith)
    have hv : sqrt x ≤ sqrt (1+x) := sqrt_le_sqrt (by linarith)
    linarith
  have hlog := log_le_log hP hPbound
  rw [log_mul (by norm_num) (sqrt_pos_of_pos (by linarith)).ne',log_sqrt (by linarith)] at hlog
  have hlabels : T*sqrt q=exp ((L:ℝ)*log 3+(b:ℝ)*log 2/2) := by
    rw [exp_add,exp_half,exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
  have hpoly : P^2*sqrt P=exp (5/2*log P) := by
    rw [show 5/2*log P=(2:ℕ)*log P+log P/2 by push_cast; ring,exp_add,exp_nat_mul,
      exp_half,exp_log hP]
  calc
    _ ≤ 8*(3*T*P^2)*(2*sqrt P*sqrt q) := by gcongr
    _ = 48*(P^2*sqrt P)*(T*sqrt q) := by ring
    _ = exp (log 48+5/2*log P+((L:ℝ)*log 3+(b:ℝ)*log 2/2)) := by
      rw [hpoly,hlabels,exp_add (log 48 + _) _,exp_add (log 48) _,exp_log (by norm_num)]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      change _ ≤ massConstant+5/4*log (1+x)+2*sqrt (log 3/3)*sqrt x
      unfold massConstant
      linarith

#print axioms covering_mass
end
end CriticalDFT

namespace CriticalDFT
open Real Finset Filter
noncomputable section

/-- Close a weighted, strictly descending recurrence with a polynomial
factor in its callback mass at the critical square-root coefficient. -/
theorem close_with_envelope
    {a setup K p : ℝ} (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ x → 0 ≤ F x)
    (hs : ∀ x, 0 ≤ x → setup*sqrt x ≤ F x)
    (hdrop : ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 0 ≤ y →
      y ≤ (2/3)*x+8*sqrt x+41 →
      K+log 2+p*log (1+x)+a*sqrt x+F y ≤ F x)
    (x T : ℕ → ℝ) (count : ℕ → ℕ) (child : ℕ → ℕ → ℕ) (weight : ℕ → ℕ → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hxTop : Tendsto x atTop atTop)
    (hw : ∀ k i, 0 ≤ weight k i) (hdesc : ∀ k i, i < count k → child k i < k)
    (hcost : ∀ᶠ k : ℕ in atTop,
      T k ≤ exp (setup*sqrt (x k)) +
        ∑ i ∈ range (count k), weight k i*T (child k i))
    (hwidth : ∀ᶠ k : ℕ in atTop, ∀ i < count k,
        x (child k i) ≤ (2/3)*x k+8*sqrt (x k)+41)
    (hmass : ∀ᶠ k : ℕ in atTop, (∑ i ∈ range (count k), weight k i) ≤
      exp (K+p*log (1+x k)+a*sqrt (x k))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, T k ≤ M*exp (F (x k)) := by
  let B (k : ℕ) := exp (F (x k))
  have hB (k : ℕ) : 1 ≤ B k := one_le_exp (hF _ (hx k))
  have hd := hxTop.eventually hdrop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hcost.and (hwidth.and (hmass.and hd)))
  let M := 2 + ∑ k ∈ range N, max 0 (T k)
  have hM : 2 ≤ M := le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_left _ _)
  have hM0 : 0 ≤ M := by linarith
  refine ⟨M,by linarith,?_⟩
  intro k
  change T k ≤ M*B k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k<N
    · have h := single_le_sum (f:=fun j => max 0 (T j))
          (fun j _ => le_max_left _ _) (mem_range.mpr hk)
      have hTM : T k ≤ M := by
        dsimp only [M]
        linarith [le_max_right 0 (T k)]
      exact hTM.trans (le_mul_of_one_le_right hM0 (hB k))
    obtain ⟨ht,hy,hm,hdrop⟩ := hN k (by omega)
    let z := K+p*log (1+x k)+a*sqrt (x k)
    let mass := exp z
    have hp : 0 < mass := exp_pos _
    have hhalf : 0 < 2*mass := by positivity
    have hbound (i : ℕ) (hi : i < count k) :
        T (child k i) ≤ M*B k/(2*mass) := by
      apply (ih _ (hdesc k i hi)).trans
      apply (le_div_iff₀ hhalf).mpr
      have he : B (child k i)*(2*mass) ≤ B k := by
        have hadd : F (x (child k i))+(log 2+z) ≤ F (x k) := by
          dsimp only [z]
          linarith only [hdrop _ (hx _) (hy i hi)]
        have h := exp_le_exp.mpr hadd
        rwa [exp_add,exp_add (log 2) z,exp_log (by norm_num : (0:ℝ)<2)] at h
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he hM0
    have hrec : (∑ i ∈ range (count k),weight k i*T (child k i)) ≤ M*B k/2 := by
      calc
        _ ≤ ∑ i ∈ range (count k), weight k i*(M*B k/(2*mass)) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hbound i (mem_range.mp hi)) (hw _ _)
        _ = (∑ i ∈ range (count k), weight k i)*(M*B k/(2*mass)) := by rw [sum_mul]
        _ ≤ mass*(M*B k/(2*mass)) := mul_le_mul_of_nonneg_right hm
          (div_nonneg (mul_nonneg hM0 (zero_le_one.trans (hB k))) hhalf.le)
        _ = M*B k/2 := by field_simp
    have hsetup : exp (setup*sqrt (x k)) ≤ B k := exp_le_exp.mpr (hs _ (hx k))
    have hmul := mul_le_mul_of_nonneg_right hM (zero_le_one.trans (hB k))
    linarith

#print axioms close_with_envelope
end
end CriticalDFT

namespace CriticalDFT
open AdaptiveDFT AdaptiveDFT.AdaptiveRootFreeKernelRAM AdaptiveDFT.AdaptiveRootFreeDriver
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
open Real Filter Finset OAI.PowerSaving
noncomputable section

local notation "C₀" => limitingCoefficient
local notation "a₀" => (2 * sqrt (log 3/3))


theorem coeff_nonneg : 0 ≤ C₀ := by linarith [setup_lt_limitingCoefficient]

theorem width_tends : Tendsto logWidth atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  apply tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
  exact tendsto_natCast_atTop_atTop

def quadraticCoefficient : ℝ := (5/4)/(2*logDrop)

theorem logDrop_pos : 0 < logDrop := log_pos (by norm_num)
theorem quadraticCoefficient_nonneg : 0 ≤ quadraticCoefficient :=
  div_nonneg (by norm_num) (mul_nonneg (by norm_num) logDrop_pos.le)

private theorem existsLinear :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 0 ≤ y →
      y ≤ (2/3)*x+8*sqrt x+41 →
      massConstant+log 2+5/4*log (1+x)+a₀*sqrt x+secondOrder C₀ quadraticCoefficient A y ≤
        secondOrder C₀ quadraticCoefficient A x := by
  apply secondOrder_drop coeff_nonneg quadraticCoefficient_nonneg limitingCoefficient_mul
  unfold quadraticCoefficient
  field_simp [logDrop_pos.ne']

def linearCoefficient := Classical.choose existsLinear
def criticalProfile := secondOrder C₀ quadraticCoefficient linearCoefficient

theorem linearCoefficient_nonneg : 0 ≤ linearCoefficient := (Classical.choose_spec existsLinear).1

theorem profile_ge_root {x : ℝ} (hx : 0 ≤ x) : C₀*sqrt x ≤ criticalProfile x := by
  have h1 := mul_nonneg quadraticCoefficient_nonneg (sq_nonneg (log (1+x)))
  have h2 := mul_nonneg linearCoefficient_nonneg (log_nonneg (by linarith : 1 ≤ 1+x))
  unfold criticalProfile secondOrder
  linarith only [h1,h2]

theorem criticalProfile_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    criticalProfile x ≤ criticalProfile y := by
  have hlog := log_le_log (by linarith : 0 < 1+x) (show 1+x ≤ 1+y by linarith)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) coeff_nonneg)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg (by linarith)) hlog 2)
      quadraticCoefficient_nonneg)) (mul_le_mul_of_nonneg_left hlog linearCoefficient_nonneg)

private theorem ledger_raw :
    ∀ᶠ k : ℕ in atTop,
      let x := logWidth k
      let L := chargedLedger
      (((L.ordinary k+entryToll k : ℕ) : ℝ) / scale k ≤ exp (5/8*sqrt x)) ∧
      (∀ i < L.count k, logWidth (L.width k i) ≤ 2/3*x + 8*sqrt x + 41) ∧
      (∑ i ∈ range (L.count k), L.weight k i) ≤
        exp (massConstant + 5/4*log (1+x) + a₀*sqrt x) := by
  filter_upwards [WidthRectangleSetup.ordinary, eventually_ge_atTop cutoff,
    eventually_ge_atTop WidthRectangleAxisBudget.cutoff, eventually_ge_atTop 10800] with k ho hcut hw hk
  have hn : ¬ k < cutoff := by omega
  dsimp only
  constructor
  · apply (div_le_iff₀ (scale_pos k)).mpr
    rw [mul_comm]
    simpa only [chargedLedger,ledger,Ledger.withCutoff,ite_eq_right hn,
      WidthRectangleAxisBudget.ledger,PreparedRectangleInvoice.driverLedger, ordinary, squareRootEnvelope] using ho
  constructor
  · intro i hi
    have hi' : i < (WidthRectangleLedger.callbacks k).length := by
      simpa only [chargedLedger,ledger,Ledger.withCutoff,ite_eq_right hn,WidthRectangleAxisBudget.ledger,
        PreparedRectangleInvoice.driverLedger,WidthRectangleAxisBudget.widths,ite_eq_left hw] using hi
    have h := WidthRectangleDescent.width_bound k ((WidthRectangleLedger.callbacks k)[i]) (List.getElem_mem hi')
    have hc := AdaptiveWalshRecurrence.linearMiddle_logWidth_affine (k:=k) (child:=(WidthRectangleLedger.callbacks k)[i]) (r:=LinearMiddleWidthPlanRAM.reserve k)
      (by omega) (by simpa only [LinearMiddleWidthPlanRAM.d, LinearMiddleWidthPlanRAM.f, LinearMiddleWidthPlanRAM.m, Nat.mul_comm] using h)
    simpa only [chargedLedger,ledger,Ledger.withCutoff,ite_eq_right hn,WidthRectangleAxisBudget.ledger,
      PreparedRectangleInvoice.driverLedger,WidthRectangleAxisBudget.widths,ite_eq_left hw,
      List.getD_eq_getElem _ _ hi'] using hc
  · have hb := (WidthRectangleAxisBudget.raw_weight k hk).trans (covering_mass k)
    simpa only [chargedLedger,ledger,Ledger.withCutoff,ite_eq_right hn,Ledger.weight,scale,
      WidthRectangleAxisBudget.ledger,PreparedRectangleInvoice.driverLedger,WidthRectangleAxisBudget.widths,
      ite_eq_left hw,Nat.cast_pow,Nat.cast_ofNat,RectangleAxisEnvelope.weight] using hb

private lemma logWidth_pos' (k : ℕ) : 0 ≤ logWidth k := log_nonneg (by
  have := Nat.cast_nonneg (α:=ℝ) k
  linarith)

theorem normalized_critical :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, normalized chargedLedger k ≤ M * exp (criticalProfile (logWidth k)) := by
  apply close_with_envelope (K:=massConstant) (p:=5/4) criticalProfile
    (fun _ hx => (mul_nonneg coeff_nonneg (sqrt_nonneg _)).trans (profile_ge_root hx))
    (fun _ hx => (mul_le_mul_of_nonneg_right setup_lt_limitingCoefficient.le (sqrt_nonneg _)).trans
      (profile_ge_root hx)) (Classical.choose_spec existsLinear).2
    logWidth (normalized chargedLedger) chargedLedger.count chargedLedger.width chargedLedger.weight
    logWidth_pos' width_tends (fun _ _ => div_nonneg (scale_pos _).le (scale_pos _).le) chargedLedger.descends
  · filter_upwards [ledger_raw] with k hk
    rw [normalized_eq_opt]
    exact add_le_add_left hk.1 _
  · exact ledger_raw.mono fun _ h => h.2.1
  · exact ledger_raw.mono fun _ h => h.2.2
end
end CriticalDFT

namespace CriticalDFT
open Real Finset Filter Asymptotics
open OAI.PowerSaving OAI.PowerSaving.AdaptiveEnvelope
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveDFT AdaptiveDFT.AdaptiveRootFreeDriver AdaptiveDFT.AdaptiveRootFreeKernelRAM
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth)
noncomputable section

local notation "C₀" => limitingCoefficient
local notation "F" => criticalProfile

private theorem logsquare_le {x : ℝ} (hx : 0 ≤ x) : (log (1+x))^2 ≤ 4*x := by
  have hs := sq_sqrt hx
  have hp : 0 < 1+sqrt x := by positivity
  have h1 := log_le_log (show 0 < 1+x by linarith)
    (show 1+x ≤ (1+sqrt x)^2 by nlinarith [sqrt_nonneg x])
  rw [log_pow] at h1
  have h2 := log_le_sub_one_of_pos hp
  have h3 : log (1+x) ≤ 2*sqrt x := by push_cast at h1; linarith
  have h4 := pow_le_pow_left₀ (log_nonneg (show 1 ≤ 1+x by linarith)) h3 2
  nlinarith only [hs,h4]

def criticalRate : WidthRate where
  cost k := ⌈sqrt ((k:ℝ)+1) * exp (F (logWidth k))⌉₊
  positive k := Nat.one_le_ceil_iff.mpr (mul_pos (sqrt_pos_of_pos (by positivity)) (exp_pos _))
  mono := by
    intro j k hj
    have h : (j:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hj 1
    have hx : 0 ≤ logWidth j := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    exact Nat.ceil_mono (mul_le_mul (sqrt_le_sqrt h)
      (exp_le_exp.mpr (criticalProfile_mono hx (log_le_log (by positivity) h)))
      (exp_pos _).le (sqrt_nonneg _))
  poly := by
    let D := ⌈2*C₀+4*quadraticCoefficient+linearCoefficient⌉₊
    refine ⟨D+1,fun k => Nat.ceil_le.mpr ?_⟩
    let y : ℝ := k+2
    have hk := Nat.cast_nonneg (α:=ℝ) k
    have hy : 2 ≤ y := by dsimp [y]; linarith
    have ht : 1/2 ≤ log y := by
      have := log_le_log (by norm_num : (0:ℝ)<2) hy
      linarith [Real.log_two_gt_d9]
    have hx : 0 ≤ logWidth k := log_nonneg (by linarith)
    have hl : logWidth k ≤ log y := log_le_log (by positivity) (by dsimp [y]; linarith)
    have hr : sqrt (logWidth k) ≤ 2*log y := by
      apply (sqrt_le_iff).2 ⟨by linarith, ?_⟩
      nlinarith [mul_nonneg (show 0 ≤ log y by linarith) (show 0 ≤ 4*log y-1 by linarith)]
    have hscalar : sqrt ((k:ℝ)+1) ≤ y := by
      apply (sqrt_le_iff).2 ⟨by linarith, ?_⟩
      dsimp [y]; nlinarith
    have he : F (logWidth k) ≤ (D:ℝ)*log y := by
      have hD := mul_le_mul_of_nonneg_right (Nat.le_ceil (2*C₀+4*quadraticCoefficient+linearCoefficient)) (show 0 ≤ log y by linarith)
      have hQ := mul_le_mul_of_nonneg_left ((logsquare_le hx).trans
        (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4))) quadraticCoefficient_nonneg
      have hU : log (1+logWidth k) ≤ log y := by
        linarith [log_le_sub_one_of_pos (by linarith : 0<1+logWidth k)]
      have hA := mul_le_mul_of_nonneg_left hU linearCoefficient_nonneg
      unfold criticalProfile secondOrder
      dsimp only [D]
      nlinarith only [mul_le_mul_of_nonneg_left hr coeff_nonneg,hQ,hA,hD]
    calc
      _ ≤ y * exp ((D:ℝ)*log y) := mul_le_mul hscalar (exp_le_exp.mpr he) (exp_pos _).le (by linarith)
      _ = y^(D+1) := by rw [exp_nat_mul,exp_log (by linarith),pow_succ']
      _ = _ := by simp [y]

private theorem fullWork_bound :
    ∃ A : ℕ, ∀ k, fullWork chargedLedger k+9 ≤ A*(2^k*criticalRate.cost k+1) := by
  obtain ⟨M,hM,hBound⟩ := normalized_critical
  let A : ℕ := ⌈M⌉₊
  have hA : M ≤ (A:ℝ) := Nat.le_ceil M
  refine ⟨A+9,fun k => ?_⟩
  have hX := (div_le_iff₀ (scale_pos k)).mp (hBound k)
  have hR : sqrt ((k:ℝ)+1)*exp (F (logWidth k)) ≤ (criticalRate.cost k:ℝ) := Nat.le_ceil _
  have hN : (fullWork chargedLedger k:ℝ) ≤ (A:ℝ)*(((2^k:ℕ):ℝ)*(criticalRate.cost k:ℝ)) := by
    calc
      _ ≤ (M*exp (F (logWidth k)))*scale k := hX
      _ = M*(((2^k:ℕ):ℝ)*(sqrt ((k:ℝ)+1)*exp (F (logWidth k)))) := by unfold scale; ring
      _ ≤ _ := by gcongr
  have hNat : fullWork chargedLedger k ≤ A*(2^k*criticalRate.cost k) := by exact_mod_cast hN
  exact (Nat.add_le_add_right hNat 9).trans (by
    rw [Nat.add_mul,Nat.mul_add A]
    have : 9 ≤ 9*(2^k*criticalRate.cost k+1) := by omega
    omega)

private theorem criticalKernel : RootFreeKernel criticalRate := by
  intro cl mode I k v
  obtain ⟨A,hA⟩ := fullWork_bound
  have hd : 1 ≤ degree := (by decide : 1 ≤ 4).trans (WidthRuntimeLimits.degree_ge.trans (le_max_left _ _))
  apply RootFreePaintRAM.signal_can (k:=k) cl mode
  refine ⟨AdaptiveRootFreeDriver.close body,A,degree,fun i => ?_⟩
  simpa [AdaptiveRootFreeDriver.input,AdaptiveRootFreeDriver.output,WalshBridge.walsh,run,AdaptiveRootFreeDriver.peak,Bank.cap,Bank.closed] using
    ((AdaptiveRootFreeDriver.close_ok body chargedLedger degree hd local_step (k i) (v i)).mono
      (hA (k i)) le_rfl)

open OAI.PowerSaving.RAM.Bench OAI.PowerSaving.Modulus OAI.PowerSaving.ReelKit OAI.PowerSaving.Timing

def time (n : ℕ) : ℝ :=
  (n:ℝ)*sqrt (logN n)*exp (F (log 11+logLogN n))*(logLogN n)^2

private theorem budget_bound' (d : ℕ) :
    ∀ᶠ n in atTop, (budget criticalRate d n:ℝ)+1 ≤ 10^36*time n := by
  have hid (n : ℕ) : n ≤ id n ∧ id n ≤ 2*n := ⟨le_rfl, by simp; omega⟩
  filter_upwards [docks_ev hid,polylog_ev hid d,eventually_gt_atTop 0,
    logN_tendsto.eventually_ge_atTop 1, logLogN_tendsto.eventually_ge_atTop 1] with n hd hp hn hL ht
  change IsLargeLen n at hd
  change ((axisBudget n:ℝ)+2)^d ≤ n at hp
  let t := logLogN n
  let k := (modulusAxes n).l
  let L := logN n
  have hk := width_at_axes n hn hL
  have hxy : logWidth k ≤ log 11+t := by
    refine (log_le_log (show 0 < (k:ℝ)+1 by positivity) hk).trans_eq ?_
    exact log_mul (by norm_num) (by linarith : logN n ≠ 0)
  have hx : 0 ≤ logWidth k := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hF : 0 ≤ F (log 11+t) := (mul_nonneg coeff_nonneg (sqrt_nonneg _)).trans
    (profile_ge_root (hx.trans hxy))
  have hr : (criticalRate.cost k:ℝ) ≤ 8*sqrt L*exp (F (log 11+t)) :=
    ceil_rate_bound hL hk hF (criticalProfile_mono hx hxy)
  have hvol : ((modulusAxes n).vol:ℝ) ≤ 4*n := by exact_mod_cast (modulusAxes_spec n hn).upper.le
  have hscore := score_lim n n hn le_rfl (by omega) hL ht
  have ha : (axisDFTCost criticalRate n:ℝ) ≤ (8*4*10^32)*time n := by
    unfold axisDFTCost
    push_cast
    calc
      _ ≤ (10^32*t^2)*((4*n)*(8*sqrt L*exp (F (log 11+t)))) :=
        mul_le_mul hscore (mul_le_mul hvol hr (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = _ := by unfold time; dsimp [L,t]; ring
  have hs : 1 ≤ sqrt L := by simpa using sqrt_le_sqrt hL
  have he : 1 ≤ exp (F (log 11+t)) := one_le_exp hF
  have ht2 : 1 ≤ t^2 := by change 1 ≤ t at ht; nlinarith
  have hbig : (n:ℝ) ≤ time n := by
    calc
      _ = (n:ℝ)*1*1*1 := by ring
      _ ≤ (n:ℝ)*sqrt L*exp (F (log 11+t))*t^2 := by gcongr
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold budget
  rw [ite_eq_left hd,Nat.add_zero]
  push_cast
  linarith

/-- The uniform RAM guarantee with a squared-log correction. -/
theorem all_lengths :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (fun n : ℕ => (W n:ℝ)) =O[atTop] time ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = AdaptiveEnvelope.order n := by
  have kernel : WalshBridge.Kernel.{0} criticalRate := by
    intro cl m I k v
    exact (Can.second.fst.pair Can.second.snd.snd).then_do (criticalKernel cl m k v)
  have engine : RippleEngine.{0} criticalRate :=
    fun _ _ _ k v => WalshBridge.ripple_program_of_walsh k v kernel
  obtain ⟨planner,solve,a,b,prog,roots⟩ := dft_program engine
  exact ⟨planner,solve,_,prog,totalCost_of_budget budget_bound' a b,roots⟩


/-- This single work envelope is strictly smaller than every fixed strict-margin envelope. -/
theorem time_littleO {D : ℝ} (hD : C₀ < D) :
    time =o[atTop] coverTime D := by
  apply isLittleO_iff.mpr
  intro ε hε
  let H := 4*quadraticCoefficient+2*linearCoefficient+2
  have hH : 0 < H := by dsimp only [H]; linarith [quadraticCoefficient_nonneg,linearCoefficient_nonneg]
  let q := (D-C₀)/(2*H)
  have hq : 0 < q := div_pos (sub_pos.mpr hD) (by positivity)
  have hqH : (2*H)*q = D-C₀ := by dsimp only [q]; field_simp
  filter_upwards [dwarf logLogN_tendsto 2 (p:=1/2) (c:=q) (by norm_num) hq,
    logLogN_tendsto.eventually_ge_atTop (exp 1),
    logLogN_tendsto.eventually_ge_atTop ((1+log 11)^2),
    logLogN_tendsto.eventually_ge_atTop ((2*(C₀-log ε)/(D-C₀))^2)] with n hd ht hshift hmargin
  let t := logLogN n
  change exp 1 ≤ t at ht
  have ht0 : 0 < t := (exp_pos _).trans_le ht
  have hl : 1 ≤ log t := by simpa using log_le_log (exp_pos 1) ht
  have ht1 : 1 ≤ t := (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans ht
  have hv : 1+log 11 ≤ sqrt t := le_sqrt_of_sq_le hshift
  have ht2 := sq_sqrt ht0.le
  have hroot : sqrt (log 11+t) ≤ sqrt t+1 := by
    apply (sqrt_le_iff).2 ⟨by positivity,?_⟩
    nlinarith [sqrt_nonneg t]
  have htbig : 1+log 11+t ≤ t^2 := by
    have hlog : 1 ≤ log 11 := by linarith [log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤11),log_three_gt_d9]
    change (1+log 11)^2 ≤ t at hshift
    nlinarith only [hshift,hlog,sq_nonneg (log 11),sq_nonneg (t-2)]
  have hz0 : 0 ≤ log (1+(log 11+t)) := log_nonneg (by linarith [log_nonneg (by norm_num : (1:ℝ)≤11)])
  have hz : log (1+(log 11+t)) ≤ 2*log t := by
    have hh := log_le_log (by linarith [log_nonneg (by norm_num : (1:ℝ)≤11)] : 0<1+(log 11+t))
      (show 1+(log 11+t) ≤ t^2 by linarith)
    simpa using hh
  have hsmall : (log t)^2 ≤ q*sqrt t := by simpa only [t,sqrt_eq_rpow] using hd
  have hlin : log t ≤ (log t)^2 := by nlinarith [mul_nonneg (show 0 ≤ log t by linarith) (sub_nonneg.mpr hl)]
  have hcorr : F (log 11+t)+2*log t ≤ C₀*(sqrt t+1)+H*(log t)^2 := by
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz 2) quadraticCoefficient_nonneg
    have ha := mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hlin (by norm_num))) linearCoefficient_nonneg
    unfold criticalProfile secondOrder
    dsimp only [H]
    nlinarith only [hb,ha,hlin,mul_le_mul_of_nonneg_left hroot coeff_nonneg]
  have hm := (div_le_iff₀ (sub_pos.mpr hD)).mp
    (le_sqrt_of_sq_le hmargin : 2*(C₀-log ε)/(D-C₀) ≤ sqrt t)
  have hex : F (log 11+t)+2*log t ≤ log ε+D*sqrt t := by
    nlinarith only [hcorr,mul_le_mul_of_nonneg_left hsmall hH.le,hm,congrArg (· * sqrt t) hqH]
  have hpow : t^2 = exp (2*log t) := by rw [two_mul,exp_add,exp_log ht0]; ring
  unfold time coverTime
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  change _*exp (F (log 11+t))*t^2 ≤ ε*((n:ℝ)*sqrt (logN n)*exp (D*sqrt t))
  rw [hpow,mul_assoc,←exp_add]
  calc
    _ ≤ (n:ℝ)*sqrt (logN n)*exp (log ε+D*sqrt t) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) (by positivity)
    _ = _ := by rw [exp_add,exp_log hε]; ring

/-- Direct comparison with the December 2 leaderboard coefficient. -/
theorem ranked_time_littleO : time =o[atTop] coverTime OptimalCoefficientNumerics.upperCoefficient := by
  apply time_littleO
  apply lt_trans _ OptimalCoefficientNumerics.local_lt_upper
  have hroot : 0 < 1-sqrt (2/3:ℝ) :=
    sub_pos.mpr ((sqrt_lt' (by norm_num)).mpr (by norm_num))
  apply lt_of_mul_lt_mul_right (a:=1-sqrt (2/3:ℝ)) _ hroot.le
  rw [limitingCoefficient_mul]
  exact OptimalCoefficientNumerics.gap

#print axioms ranked_time_littleO
#print axioms time_littleO

#print axioms all_lengths
end
end CriticalDFT
