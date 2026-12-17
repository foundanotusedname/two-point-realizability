import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Pilot.Paper3Full.FPSTheorem
import Pilot.Paper3Full.ModelOptimum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The optimized scalar bound in Paper 3, theorem `thm:model`.
A global quadratic deficit controls all maximizing parameters simultaneously. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace Paper3.ModelOptimum
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def scalar (A H : ℝ) := H * OverlapBudget.root (m H) A
def P (A : ℝ) := sSup (scalar A '' Icc (0:ℝ) 1)
def coeff (H : ℝ) := H*m H*(1-m H)^2

theorem H₀_mem : H₀ ∈ Icc (1/2:ℝ) 1 := by
  unfold H₀
  have hu := located.2
  unfold b at hu
  constructor <;> linarith [interior_root.1]

theorem H₀_unit : H₀ ∈ Icc (0:ℝ) 1 := ⟨by linarith [H₀_mem.1], H₀_mem.2⟩

theorem root_log : cStar = -2*x₀*log x₀ := by
  rw [critical_value,div_eq_iff (by linarith [interior_root.2] : 2-x₀ ≠ 0)]
  have hn := at_root
  unfold N at hn
  linear_combination hn

theorem root_log_le : log x₀ ≤ -2 := by
  have hp := interior_root.1
  have hu : x₀ ≤ 0.128 := by
    have hh := located.2
    unfold b at hh
    linarith
  have hn := at_root
  unfold N at hn
  by_contra! hf
  have hh : 0 < 2*x₀*(2-x₀) := mul_pos (by positivity) (by linarith)
  nlinarith only [hn,mul_lt_mul_of_pos_left hf hh, hu, sq_nonneg x₀]

theorem tangent_identity (x : ℝ) (hx : x < 1) :
    (1-x)*(cStar-G x) + x^2*(log x-log x₀-(x-x₀)/x₀) =
      (x-x₀)^2*(-1/2-log x₀-x/x₀) := by
  have hp := interior_root.1
  have h : 0 < 1-x := by linarith
  have hn := at_root
  unfold N at hn
  rw [root_log,G,mul_sub,mul_add,mul_div_cancel₀ _ h.ne']
  have hn' : (1-x)*(-2*x₀*log x₀) - (1-x)*((1+x)/2) - x^2*log x +
      x^2*(log x-log x₀-(x-x₀)/x₀) = (x-x₀)^2*(-1/2-log x₀-x/x₀) := by
    rw [div_eq_mul_inv (x-x₀),div_eq_mul_inv x x₀]
    have hi := mul_inv_cancel₀ hp.ne'
    linear_combination -hn / 2 + (x*x₀-x^2) * hi
  rw [← sub_sub]
  exact hn'
theorem local_gap {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/6) :
    (x-x₀)^2 / 8 ≤ cStar-G x := by
  have hp := interior_root.1
  have hl : 1/8 ≤ x₀ := by
    have h := located.1
    unfold a at h
    linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne', show x / x₀ - 1 = (x-x₀)/x₀ by field_simp] at ht
  have hk : x/x₀ ≤ 4/3 := by rw [div_le_iff₀ hp]; linarith
  have h1 : 1/8 ≤ -1/2-log x₀-x/x₀ := by linarith [root_log_le]
  have hg : (x-x₀)^2 / 8 ≤ (1-x)*(cStar-G x) := by
    nlinarith only [tangent_identity x (by linarith),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg (x-x₀)),
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (sub_nonpos.mpr ht)]
  have hc : 0 ≤ cStar-G x := nonneg_of_mul_nonneg_right
    ((div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 8)).trans hg) (by linarith : 0 < 1-x)
  nlinarith only [hg,mul_nonneg hx.le hc]

theorem tail_gap {x : ℝ} (hl : 1/6 ≤ x) (hx : x < 1) : 1/10000 ≤ cStar-G x := by
  have hr : x₀ ≤ 0.128 := by
    have hu := located.2
    unfold b at hu
    linarith
  have hanti : AntitoneOn G (Icc (1/6:ℝ) x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (derivG (by linarith [ht.1]) (ht.2.trans_lt hx)).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun t ht => (derivG (by linarith [ht.1]) (ht.2.trans hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(derivG (by linarith [ht.1]) (ht.2.trans hx)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_after (by linarith [ht.1]) (ht.2.trans hx)).le
        (by positivity)
  have hm := hanti (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl
  nlinarith only [hm,local_gap (x:=1/6) (by norm_num) le_rfl,hr,sq_nonneg (x₀-0.128)]

theorem global_gap {H : ℝ} (h : H ∈ Icc (0:ℝ) 1) :
    (H-H₀)^2/10000 ≤ cStar-H*(1-m H) := by
  have hb : (H-H₀)^2 ≤ 1 := by
    have hu := H₀_unit
    nlinarith only [mul_nonneg (show 0 ≤ 1+(H-H₀) by linarith [h.1,hu.2])
      (show 0 ≤ 1-(H-H₀) by linarith [h.2,hu.1])]
  rcases h.1.eq_or_lt with he|he
  · rw [← he] at hb ⊢
    rw [zero_mul]
    linarith [narrow.1]
  rcases h.2.eq_or_lt with h1|h1
  · rw [h1] at hb ⊢
    norm_num [m]
    linarith [narrow.1]
  rw [objective he]
  rcases le_total (1-H) (1/6) with hu|hu
  · unfold H₀
    nlinarith only [local_gap (sub_pos.mpr h1) hu, sq_nonneg (1-H-x₀)]
  · linarith only [tail_gap hu (by linarith),hb]


theorem coeff_bound {H : ℝ} (h : H ∈ Icc (0:ℝ) 1) :
    coeff H - coeff H₀ ≤ |H-H₀| + (cStar-H*(1-m H)) := by
  have hm := mean_range h
  have hk := mean_range H₀_unit
  have hg : 0 ≤ H*(1-m H) := mul_nonneg h.1 (by linarith [hm.2])
  have hg' : H*(1-m H) ≤ cStar := by
    linarith [global_gap h,sq_nonneg (H-H₀)]
  have hf := mul_nonneg hk.1 (show 0 ≤ 1-m H₀ by linarith [hk.2])
  have hid : coeff H - coeff H₀ =
      H*(m H-m H₀)*((1-m H)*(1-m H-m H₀)) -
        (cStar-H*(1-m H))*(m H₀*(1-m H₀)) := by unfold coeff cStar; ring
  have hp : 0 ≤ |H-H₀| + (cStar-H*(1-m H)) := add_nonneg (abs_nonneg _) (sub_nonneg.mpr hg')
  have hb : H*(m H-m H₀) ≤ |H-H₀| + (cStar-H*(1-m H)) := by
    have hu := mul_le_mul (le_abs_self (H-H₀)) (show 1-m H₀ ≤ 1 by linarith [hk.1])
      (show 0 ≤ 1-m H₀ by linarith [hk.2]) (abs_nonneg _)
    unfold cStar
    linarith only [hu]
  have hs : (1-m H)*(1-m H-m H₀) ∈ Icc (0:ℝ) 1 := by
    have hc : 0 ≤ 1-m H-m H₀ := by linarith [hm.2,hk.2]
    refine ⟨mul_nonneg (by linarith [hm.2]) hc,?_⟩
    exact mul_le_one₀ (by linarith [hm.1]) hc (by linarith [hm.1,hk.1])
  rw [hid]
  linarith only [mul_le_mul hb hs.2 hs.1 hp, mul_nonneg (sub_nonneg.mpr hg') hf]

theorem scalar_continuous (A : ℝ) : ContinuousOn (scalar A) (Icc (1/2:ℝ) 1) := by
  have hm : ContinuousOn m (Icc (1/2:ℝ) 1) := by
    have hl : Continuous fun H : ℝ => (1-H)*log (1-H) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
    have hid : m = fun H : ℝ => (1/2-2*(1-H)+3/2*(1-H)^2 -
        (1-H)*((1-H)*log (1-H)))/H^2 := by funext H; unfold m; ring
    rw [hid]
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun H h => (sq_pos_of_pos (by linarith [h.1] : 0 < H)).ne')
  unfold scalar OverlapBudget.root
  refine (continuousOn_id' _).mul (ContinuousOn.div ?_ ?_ ?_)
  · fun_prop
  · fun_prop
  · intro H _
    exact (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 1) (sqrt_nonneg _)).ne'

theorem scalar_lower {A : ℝ} (ha : 0 ≤ A) (hu : A < 1) :
    cStar+A*coeff H₀ ≤ scalar A H₀ := by
  unfold scalar coeff cStar
  linarith only [(scalar_expansion H₀_unit ha hu).1]

theorem max_attained {A : ℝ} (ha : 0 ≤ A) (hu : A < 1) :
    IsGreatest (scalar A '' Icc (0:ℝ) 1) (P A) := by
  obtain ⟨H,hH,hh⟩ := isCompact_Icc.exists_isMaxOn ⟨H₀,H₀_mem⟩ (scalar_continuous A)
  have hg : IsGreatest (scalar A '' Icc (0:ℝ) 1) (scalar A H) := by
    refine ⟨⟨H,⟨by linarith [hH.1],hH.2⟩,rfl⟩,?_⟩
    rintro _ ⟨K,hK,rfl⟩
    rcases le_total (1/2:ℝ) K with h|h
    · exact hh ⟨h,hK.2⟩
    have hk := mean_range hK
    have hrt := (OverlapBudget.root_exact hk.1 hk.2 hu).1.2
    have he : scalar A K ≤ 1/2 := by
      unfold scalar
      nlinarith only [mul_le_mul_of_nonneg_left hrt hK.1,h]
    have hc : 0 ≤ coeff H₀ := mul_nonneg (mul_nonneg H₀_unit.1 (mean_range H₀_unit).1) (sq_nonneg _)
    exact he.trans ((show (1/2:ℝ) ≤ scalar A H₀ by
      linarith only [scalar_lower ha hu,mul_nonneg ha hc,narrow.1]).trans (hh H₀_mem))
  rw [P,hg.csSup_eq]
  exact hg

theorem variable_bound {H A : ℝ} (h : H ∈ Icc (0:ℝ) 1) (ha : 0 ≤ A) (hu : A ≤ 1/2) :
    scalar A H - (cStar+A*coeff H₀) ≤ A^2/2 + A*|H-H₀| - |H-H₀|^2/20000 := by
  have hh := (scalar_expansion h ha (by linarith : A < 1)).2
  have h1 := mul_le_mul_of_nonneg_left (coeff_bound h) ha
  have h2 := global_gap h
  have h3 := mul_le_mul_of_nonneg_right hu (show 0 ≤ cStar-H*(1-m H) by
    linarith only [h2,sq_nonneg (H-H₀)])
  unfold coeff at h1 ⊢
  unfold scalar
  rw [sq_abs]
  linarith only [hh,h1,h2,h3]

theorem optimized_expansion {A : ℝ} (ha : 0 ≤ A) (hu : A ≤ 1/2) :
    P A - (cStar+A*coeff H₀) ∈ Icc (0:ℝ) (5001*A^2) := by
  have h := max_attained ha (by linarith : A < 1)
  refine ⟨sub_nonneg.mpr ((scalar_lower ha (by linarith)).trans (h.2 ⟨H₀,H₀_unit,rfl⟩)),?_⟩
  obtain ⟨H,hH,he⟩ := h.1
  rw [← he]
  linarith only [variable_bound hH ha hu,sq_nonneg (|H-H₀|-10000*A),sq_nonneg A]

theorem optimizer_drift {H A : ℝ} (h : H ∈ Icc (0:ℝ) 1) (ha : 0 ≤ A) (hu : A ≤ 1/2)
    (he : scalar A H = P A) : |H-H₀| ≤ 20001*A := by
  have hb := variable_bound h ha hu
  rw [he] at hb
  by_contra! hf
  nlinarith only [hb,(optimized_expansion ha hu).1,
    mul_pos (sub_pos.mpr hf) (show 0 < |H-H₀| + A by linarith),sq_nonneg A]
#print axioms H₀_mem
#print axioms H₀_unit
#print axioms root_log
#print axioms root_log_le
#print axioms tangent_identity
#print axioms local_gap
#print axioms tail_gap
#print axioms global_gap
#print axioms coeff_bound
#print axioms scalar_continuous
#print axioms scalar_lower
#print axioms max_attained
#print axioms variable_bound
#print axioms optimized_expansion
#print axioms optimizer_drift

open Paper3.FPS Paper3.FPSProbability Asymptotics

def ballOverlap (d : ℕ) := overlap (ballLaw d)
def κ : ℝ := 4/(3*√3)

theorem Z_lower (d : ℕ) : (1/10:ℝ)*(99/100)^(d-1) ≤ Z d := by
  have hm : (∫ _ : ℝ in (0:ℝ)..(1/10), (99/100:ℝ)^(d-1)) ≤
      ∫ t in (0:ℝ)..(1/10), weight d t := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable _ _) ((cweight d).intervalIntegrable _ _)
    intro t ht
    have hr : (99/100:ℝ) ≤ root t := by
      unfold root
      apply (Real.le_sqrt (by norm_num) (by nlinarith [ht.1,ht.2])).mpr
      nlinarith [ht.1,ht.2]
    exact pow_le_pow_left₀ (by norm_num) hr _
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hm
  have hn : 0 ≤ ∫ t in (1/10:ℝ)..1, weight d t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => wpos d t)
  rw [Z,← intervalIntegral.integral_add_adjacent_intervals
      ((cweight d).intervalIntegrable 0 (1/10)) ((cweight d).intervalIntegrable (1/10) 1)]
  exact hm.trans (le_add_of_nonneg_right hn)

theorem overlap_integrand {d : ℕ} (hd : 0 < d) {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    weight d t - weight d t * tail d t ≤ (√3/2)^(d-1) := by
  have hsq : root t ^ 2 = 1-t^2 := Real.sq_sqrt (by nlinarith [h.1,h.2])
  have hn : 0 ≤ root t := Real.sqrt_nonneg _
  have hp : (√3/2:ℝ)^2 = 3/4 := by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  rcases le_total t (1/2) with ht|ht
  · have hu : (2*t)^d ≤ 1 := pow_le_one₀ (by linarith [h.1]) (by linarith)
    have hprod : root t*(2*t) ≤ √3/2 := by
      have hq : (root t*(2*t))^2 ≤ (√3/2:ℝ)^2 := by
        rw [mul_pow,hsq,hp]
        nlinarith only [mul_nonneg (show 0 ≤ 1/4-t^2 by nlinarith [h.1])
          (show 0 ≤ 3/4-t^2 by nlinarith [h.1])]
      exact le_of_sq_le_sq hq (by positivity)
    rw [tail,max_eq_left (sub_nonneg.mpr hu), weight,
      show (2*t)^d = (2*t)^(d-1)*(2*t) by rw [← pow_succ,Nat.sub_add_cancel hd]]
    have he := pow_le_pow_left₀ (mul_nonneg hn (show 0 ≤ 2*t by linarith [h.1])) hprod (d-1)
    rw [mul_pow] at he
    have hx : 0 ≤ root t ^ (d-1) * (2*t)^(d-1) := mul_nonneg (pow_nonneg hn _)
      (pow_nonneg (by linarith [h.1]) _)
    linarith only [he,mul_le_mul_of_nonneg_left (show 2*t ≤ 1 by linarith) hx]
  · have hd' : 1 ≤ (2*t)^d := one_le_pow₀ (by linarith)
    have hr : root t ≤ √3/2 := le_of_sq_le_sq (by rw [hsq,hp]; nlinarith) (by positivity)
    rw [tail,max_eq_right (sub_nonpos.mpr hd'),mul_zero,sub_zero]
    exact pow_le_pow_left₀ hn hr _

theorem numerator_bound {d : ℕ} (hd : 0 < d) : Z d - J d ≤ (√3/2)^(d-1) := by
  have hf := cweight d
  have hg := hf.mul (ctail d)
  have hh : (∫ t in (0:ℝ)..1, weight d t - weight d t * tail d t) ≤
      ∫ _ : ℝ in (0:ℝ)..1, (√3/2)^(d-1) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hf.sub hg).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    exact fun _ ht => overlap_integrand hd ht
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,one_smul] at hh
  exact hh

theorem overlap_fast {d : ℕ} (hd : 0 < d) :
    ballOverlap d ∈ Icc (0:ℝ) (12*(7/8)^d) := by
  refine ⟨MeasureTheory.measureReal_nonneg,?_⟩
  have hb : ballOverlap d = 1 - q d := Paper3.BallSlice.overlap_eq d hd
  have hs : (√3/2:ℝ) ≤ (7/8)*(99/100) := by
    have he := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    nlinarith [sq_nonneg (√3-1.732)]
  have hp := pow_le_pow_left₀ (by positivity) hs (d-1)
  rw [mul_pow] at hp
  rw [hb,q,← div_self (Z_pos d).ne',← sub_div,div_le_iff₀ (Z_pos _)]
  refine (numerator_bound hd).trans (hp.trans ?_)
  have hm := mul_le_mul_of_nonneg_left (Z_lower d) (show (0:ℝ) ≤ 12*(7/8)^d by positivity)
  refine le_trans ?_ hm
  rw [show (7/8:ℝ)^d = (7/8)^(d-1)*(7/8) by rw [← pow_succ,Nat.sub_add_cancel hd]]
  linarith only [show (0:ℝ) ≤ (7/8)^(d-1)*(99/100)^(d-1) by positivity]

theorem kappa_lb : (7/8:ℝ)^2 < κ := by
  rw [κ,lt_div_iff₀ (by positivity)]
  have he := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith [sq_nonneg (√3-1.732)]

theorem squared_overlap {d : ℕ} (hd : 0 < d) : (ballOverlap d)^2 ≤ 144*κ^d := by
  have h := overlap_fast hd
  have hs := pow_le_pow_left₀ h.1 h.2 2
  rw [mul_pow,← pow_mul,mul_comm d 2,pow_mul] at hs
  rw [show (12:ℝ)^2 = 144 by norm_num] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) kappa_lb.le d) (by norm_num))

theorem optimized_ball_expansion :
    (fun d : ℕ => P (ballOverlap d) - (cStar+ballOverlap d*coeff H₀)) =O[atTop]
      (fun d : ℕ => κ^d) := by
  apply IsBigO.of_bound (5001*144 : ℝ)
  have hv : Tendsto ballOverlap atTop (𝓝 0) := overlap_vanishes
  filter_upwards [eventually_gt_atTop (0:ℕ), hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with d hd hh
  have he := optimized_expansion (overlap_fast hd).1 (le_of_lt hh)
  have hk : 0 < κ := by unfold κ; positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg he.1,abs_of_nonneg (pow_nonneg hk.le _)]
  linarith only [he.2,squared_overlap hd]

#print axioms Z_lower
#print axioms overlap_integrand
#print axioms numerator_bound
#print axioms overlap_fast
#print axioms kappa_lb
#print axioms squared_overlap
#print axioms optimized_ball_expansion

open MeasureTheory

def leftPart (d : ℕ) (t : ℝ) := weight d t * (2*t)^d
def leftF (d : ℕ) (t : ℝ) := (2*t*root t)^(d+1)/(2*(1-2*t^2))
def rightF (d : ℕ) (t : ℝ) := -(root t)^(d+1)/t
def leftE (t : ℝ) := 4*t^2*(1-t^2)/(1-2*t^2)^2
def rightE (t : ℝ) := (1-t^2)/t^2

theorem split_num (d : ℕ) : Z d - J d =
    (∫ t in (0:ℝ)..(1/2), leftPart d t) + ∫ t in (1/2:ℝ)..1, weight d t := by
  have hh : Continuous (leftPart d) := by unfold leftPart; fun_prop
  rw [Z,J_half,← intervalIntegral.integral_add_adjacent_intervals ((cweight d).intervalIntegrable 0 (1/2))
    ((cweight d).intervalIntegrable (1/2) 1)]
  have he : (fun x => weight d x * (1-(2*x)^d)) = fun x => weight d x - leftPart d x := by
    funext x
    unfold leftPart
    ring
  rw [he,intervalIntegral.integral_sub ((cweight d).intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  ring

theorem root_derivative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt root (-t / root t) t := by
  have hn : 1-t^2 ≠ 0 := by nlinarith [ht.1,ht.2]
  convert (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).pow 2)).sqrt hn) using 1
  unfold root
  norm_num
  ring

theorem left_derivative {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (leftF d) (((d:ℝ)+1+leftE t)*leftPart d t) t := by
  have hi := hasDerivAt_id' t
  have hh := root_derivative (t:=t) ⟨ht.1,by linarith [ht.2]⟩
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hb : 0 < 1-2*t^2 := by nlinarith [ht.1,ht.2]
  have hr : 0 < root t := Real.sqrt_pos.mpr ha
  have he : root t ^ 2 = 1-t^2 := Real.sq_sqrt ha.le
  have hw : weight d t = root t ^ d / root t := by
    rw [eq_div_iff hr.ne',weight,← pow_succ,Nat.sub_add_cancel hd]
  convert ((((hi.const_mul 2).mul hh).pow (d+1)).div
    (((hasDerivAt_const t (1:ℝ)).sub ((hi.pow 2).const_mul 2)).const_mul 2) (by dsimp; positivity)) using 1
  simp only [leftE,leftPart,hw,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_one,sub_self,
    Nat.add_sub_cancel_right,zero_sub,one_mul,mul_one]
  rw [pow_succ (2*t*root t) d,mul_pow (2*t) (root t) d]
  rw [← he]
  field_simp
  ring_nf
  simp only [show root t ^ 3 = (1-t^2)*root t by rw [pow_succ,he]]
  ring

theorem right_derivative {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo (1/2:ℝ) 1) :
    HasDerivAt (rightF d) (((d:ℝ)+1+rightE t)*weight d t) t := by
  have hp : 0 < t := by linarith [ht.1]
  have hh := root_derivative (t:=t) ⟨hp,ht.2⟩
  have ha : 0 < 1-t^2 := by nlinarith [hp,ht.2]
  have hr : 0 < root t := Real.sqrt_pos.mpr ha
  have he : root t ^ 2 = 1-t^2 := Real.sq_sqrt ha.le
  have hw : weight d t = root t ^ d / root t := by
    rw [eq_div_iff hr.ne',weight,← pow_succ,Nat.sub_add_cancel hd]
  convert (((hh.pow (d+1)).neg).div (hasDerivAt_id' t) hp.ne') using 1
  simp only [rightE,hw,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_one,sub_self,
    Nat.add_sub_cancel_right,zero_sub,one_mul,mul_one]
  rw [pow_succ (root t) d]
  rw [← he]
  field_simp
  ring

theorem branch_bound {d : ℕ} {a b : ℝ} {f E F : ℝ → ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (he : ContinuousOn E (Icc a b)) (hr : ∀ t ∈ Icc a b, E t ∈ Icc (0:ℝ) 4)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (((d:ℝ)+1+E t)*f t) t) :
    F b - F a ∈ Icc (((d:ℝ)+1)*(∫ t in a..b, f t)) (((d:ℝ)+5)*(∫ t in a..b, f t)) := by
  have hi : IntervalIntegrable (fun t => ((d:ℝ)+1+E t)*f t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_const.add he).mul hf.continuousOn
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on hab ((continuous_const.mul hf).intervalIntegrable _ _) hi
    exact fun t ht => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hr t ht).1) (hn t ht)
  · apply intervalIntegral.integral_mono_on hab hi ((continuous_const.mul hf).intervalIntegrable _ _)
    exact fun t ht => mul_le_mul_of_nonneg_right (by linarith [(hr t ht).2]) (hn t ht)

theorem numerator_sharp {d : ℕ} (hd : 0 < d) :
    3*(√3/2)^(d+1) ∈ Icc (((d:ℝ)+1)*(Z d-J d)) (((d:ℝ)+5)*(Z d-J d)) := by
  have hl : leftF d (1/2) - leftF d 0 ∈ Icc
      (((d:ℝ)+1)*(∫ t in (0:ℝ)..(1/2), leftPart d t))
      (((d:ℝ)+5)*(∫ t in (0:ℝ)..(1/2), leftPart d t)) := by
    have hh : ∀ t ∈ Icc (0:ℝ) (1/2), 0 < 1-2*t^2 := fun t ht => by nlinarith [ht.1,ht.2]
    apply branch_bound (E:=leftE) (by norm_num) (by unfold leftPart; fun_prop) _ _ _ _
      (fun _ ht => left_derivative hd ht)
    · exact fun t ht => mul_nonneg (wpos _ _) (pow_nonneg (by linarith [ht.1]) _)
    · unfold leftE
      exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => (sq_pos_of_pos (hh t ht)).ne')
    · intro t ht
      have ha : 0 ≤ 1/4-t^2 := by nlinarith [ht.1,ht.2]
      have hb : 1/2 ≤ 1-2*t^2 := by linarith
      unfold leftE
      constructor
      · exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
      rw [div_le_iff₀ (sq_pos_of_pos (hh t ht))]
      nlinarith [sq_nonneg (t^2),pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hb 2]
    · unfold leftF
      exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => (mul_pos (by norm_num) (hh t ht)).ne')
  have hr : rightF d 1 - rightF d (1/2) ∈ Icc
      (((d:ℝ)+1)*(∫ t in (1/2:ℝ)..1, weight d t))
      (((d:ℝ)+5)*(∫ t in (1/2:ℝ)..1, weight d t)) := by
    apply branch_bound (E:=rightE) (by norm_num) (cweight d) (fun _ _ => wpos d _) _ _ _
      (fun _ ht => right_derivative hd ht)
    · unfold rightE
      exact ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun t ht => (sq_pos_of_pos (by linarith [ht.1] : 0 < t)).ne')
    · intro t ht
      have hp : 0 < t := by linarith [ht.1]
      unfold rightE
      refine ⟨div_nonneg (by nlinarith [ht.2]) (sq_nonneg _),?_⟩
      rw [div_le_iff₀ (sq_pos_of_pos hp)]
      nlinarith [ht.1]
    · unfold rightF
      exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => by dsimp; linarith [ht.1])
  have hroot : root (1/2) = √3/2 := by
    rw [root,show (1:ℝ)-(1/2)^2 = 3/2^2 by norm_num,Real.sqrt_div (by norm_num),Real.sqrt_sq (by norm_num)]
  have hone : root 1 = 0 := by norm_num [root]
  have hl' : leftF d (1/2) - leftF d 0 = (√3/2)^(d+1) := by
    norm_num [leftF,hroot,zero_pow]
  have hr' : rightF d 1 - rightF d (1/2) = 2*(√3/2)^(d+1) := by
    rw [rightF,rightF,hroot,hone,zero_pow (by omega)]
    ring
  rw [hl'] at hl
  rw [hr'] at hr
  rw [split_num]
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]

#print axioms split_num
#print axioms root_derivative
#print axioms left_derivative
#print axioms right_derivative
#print axioms branch_bound
#print axioms numerator_sharp

open Paper3.BallSlice

theorem unit_volume {d : ℕ} (hd : 0 < d) : V d = (√π)^d/Gamma ((d:ℝ)/2+1) := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hg : 0 < Gamma ((d:ℝ)/2+1) := Gamma_pos_of_pos (by positivity)
  rw [V,B,Measure.real, EuclideanSpace.volume_closedBall,Fintype.card_fin,ENNReal.ofReal_one,
    one_pow,one_mul,ENNReal.toReal_ofReal (by positivity)]

theorem volume_recurrence {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)+2)*V (n+2) = 2*π*V n := by
  rw [unit_volume (by omega),unit_volume hn,Nat.cast_add,Nat.cast_ofNat,
    show ((n:ℝ)+2)/2+1 = ((n:ℝ)/2+1)+1 by ring,
    Real.Gamma_add_one (by positivity),pow_add,Real.sq_sqrt pi_pos.le]
  have hg : 0 < Gamma ((n:ℝ)/2+1) := Gamma_pos_of_pos (by positivity)
  field_simp
  ring

theorem Z_product {d : ℕ} (hd : 2 ≤ d) :
    (d+1:ℝ)*Z d*Z (d+1) = π/2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hv := volume_recurrence (show 0 < n by omega)
  rw [show n+2=n+1+1 by omega, ball_volume, ball_volume] at hv
  rw [Nat.cast_succ]
  apply mul_right_cancel₀ (V_pos n).ne'
  linarith only [hv]

theorem Z_decreasing {d : ℕ} (hd : 0 < d) : Z (d+1) ≤ Z d := by
  apply intervalIntegral.integral_mono_on zero_le_one
    ((cweight (d+1)).intervalIntegrable _ _) ((cweight d).intervalIntegrable _ _)
  intro t ht
  rw [wsucc hd]
  exact mul_le_of_le_one_right (wpos d t) (by
    unfold root
    exact Real.sqrt_le_one.mpr (by nlinarith))

theorem Z_sq_bounds {d : ℕ} (hd : 3 ≤ d) :
    (d:ℝ)*(Z d)^2 ∈ Icc (π/2-π/2/((d:ℝ)+1)) (π/2) := by
  constructor
  · have hl := Z_decreasing (show 0 < d by omega)
    have he := Z_product (show 2 ≤ d by omega)
    have hp : 0 < (d:ℝ)+1 := by positivity
    have hi : (d:ℝ)*Z d*Z (d+1) = π/2-π/2/((d:ℝ)+1) := by
      rw [← he]
      field_simp
      ring
    rw [← hi,mul_assoc,sq,mul_comm (Z d) (Z (d+1))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (Z_pos _).le) (by positivity)
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have he := Z_product (show 2 ≤ n by omega)
    rw [← he,Nat.cast_succ,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Z_decreasing (by omega : 0 < n)) (by positivity)) (Z_pos _).le

theorem Z_sq_limit : Tendsto (fun d : ℕ => (d:ℝ)*(Z d)^2) atTop (𝓝 (π/2)) := by
  have ht : Tendsto (fun d : ℕ => (d:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun d : ℕ => π/2-π/2/((d:ℝ)+1)) atTop (𝓝 (π/2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=π/2)).sub
      ((tendsto_const_nhds (x:=π/2)).div_atTop ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((eventually_ge_atTop 3).mono fun _ hd => (Z_sq_bounds hd).1)
    ((eventually_ge_atTop 3).mono fun _ hd => (Z_sq_bounds hd).2)

theorem numerator_limit : Tendsto (fun d : ℕ =>
    (d:ℝ)*(Z d-J d)/(3*(√3/2)^(d+1))) atTop (𝓝 1) := by
  have ht : Tendsto (fun d : ℕ => (d:ℝ)+5) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 5)) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun d : ℕ => 1-5/((d:ℝ)+5)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(5:ℝ))).div_atTop ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    rw [show (1:ℝ)-5/((d:ℝ)+5) = (d:ℝ)/((d:ℝ)+5) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (numerator_sharp hd).2 (show (0:ℝ) ≤ d by positivity)]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have hp := (numerator_sharp hd).2
    have hn : 0 ≤ Z d-J d := nonneg_of_mul_nonneg_right
      ((show (0:ℝ) ≤ 3*(√3/2)^(d+1) by positivity).trans hp) (by positivity : (0:ℝ) < d+5)
    exact (div_le_one (by positivity)).mpr (by linarith only [hn,(numerator_sharp hd).1])

#print axioms unit_volume
#print axioms volume_recurrence
#print axioms Z_product
#print axioms Z_decreasing
#print axioms Z_sq_bounds
#print axioms Z_sq_limit
#print axioms numerator_limit

theorem Z_limit : Tendsto (fun d : ℕ => √(d:ℝ)*Z d) atTop (𝓝 (√(π/2))) := by
  have he := Z_sq_limit.sqrt
  simpa only [Real.sqrt_mul (Nat.cast_nonneg (α:=ℝ) _),Real.sqrt_sq (Z_pos _).le] using he

theorem ball_overlap_asymptotic : ballOverlap ~[atTop]
    (fun d : ℕ => (3*√3)/√(2*π*(d:ℝ))*(√3/2)^d) := by
  apply (isEquivalent_iff_tendsto_one _).mpr
  · have hp : 0 < √(π/2) := by positivity
    have h := numerator_limit.mul ((tendsto_const_nhds (x:=√(π/2))).div Z_limit hp.ne')
    rw [div_self hp.ne',mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have ho : ballOverlap d = 1-q d := Paper3.BallSlice.overlap_eq d hd
    have hZ := Z_pos d
    have hd' : (0:ℝ) < d := by positivity
    have hs : √(2*π*(d:ℝ)) = 2*√(π/2)*√(d:ℝ) := by
      rw [show 2*π*(d:ℝ) = 2^2*(π/2)*(d:ℝ) by ring,
        Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
    simp only [Pi.div_apply]
    rw [ho,q,hs,pow_succ (√3/2) d]
    field_simp
    ring_nf
    simp only [Real.sq_sqrt hd'.le]
    ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    exact (show 0 < 3*√3/√(2*π*(d:ℝ))*(√3/2)^d by positivity).ne'

#print axioms Z_limit
#print axioms ball_overlap_asymptotic
end Paper3.ModelOptimum