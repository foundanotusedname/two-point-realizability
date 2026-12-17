import Pilot.Paper3Full.OverlapBudget
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Paper 3, thm:model. The maximum in the scalar problem at zero overlap.
The root equation eliminates the logarithm in the critical value. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace Paper3.ModelOptimum
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

def N (x : ℝ) := 1-x^2 + 2*x*(2-x)*log x
def G (x : ℝ) := (1+x)/2 + x^2*log x/(1-x)
def m (H : ℝ) := (1/2-2*(1-H)+(3/2-log (1-H))*(1-H)^2)/H^2
def a : ℝ := 12757896194/100000000000
def b : ℝ := 12757896198/100000000000

theorem mean_match {H : ℝ} (h : H < 1) : m H = OverlapBudget.mean (-log (1-H)) := by
  unfold m OverlapBudget.mean
  rw [neg_neg,Real.exp_log (by linarith),sub_sub_cancel,sub_eq_add_neg (3/2:ℝ)]

theorem objective {H : ℝ} (h : 0 < H) : H*(1-m H) = G (1-H) := by
  unfold G m
  rw [sub_sub_cancel]
  field_simp
  ring

theorem derivN {x : ℝ} (hx : 0 < x) :
    HasDerivAt N (4*(1-x)*(1+log x)) x := by
  have hi := hasDerivAt_id' x
  convert (((hasDerivAt_const x (1:ℝ)).sub (hi.pow 2)).add
    (((hi.const_mul 2).mul ((hasDerivAt_const x (2:ℝ)).sub hi)).mul (Real.hasDerivAt_log hx.ne'))) using 1
  norm_num
  field_simp
  ring

theorem derivG {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt G (N x / (2*(1-x)^2)) x := by
  have hi := hasDerivAt_id' x
  have hne : 1-x ≠ 0 := by linarith
  convert ((((hasDerivAt_const x (1:ℝ)).add hi).div_const 2).add
    (((hi.pow 2).mul (Real.hasDerivAt_log hx.ne')).div ((hasDerivAt_const x (1:ℝ)).sub hi) hne)) using 1
  unfold N
  norm_num
  field_simp
  ring

theorem neg_phase : exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

theorem N_left : StrictAntiOn N (Ioc (0:ℝ) (exp (-1))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun x hx => (derivN hx.1).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  intro x hx
  rw [(derivN hx.1).deriv]
  have h := (Real.log_lt_iff_lt_exp hx.1).mpr hx.2
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr (hx.2.trans neg_phase))) (by linarith)

theorem N_right : StrictMonoOn N (Icc (exp (-1)) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (derivN ((exp_pos _).trans_le hx.1)).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  have h := (exp_pos _).trans hx.1
  rw [(derivN h).deriv]
  have hl := (Real.lt_log_iff_exp_lt h).mpr hx.1
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx.2)) (by linarith)

theorem exp_eight (x : ℝ) : exp x = exp (x/8)^8 := by
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

theorem N_a : 0 < N a := by
  have he : 1 < a * exp (20590197969 / 10000000000) := by
    rw [exp_eight]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 20590197969 / 10000000000 / 8) 12
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 8) (show 0 ≤ a by unfold a; positivity))
    norm_num [a]
  have hl : -(20590197969 / 10000000000) < log a := by
    rw [Real.lt_log_iff_exp_lt (by norm_num [a] : 0 < a), exp_neg, inv_eq_one_div,
      div_lt_iff₀ (exp_pos _)]
    exact he
  unfold N a at *
  linarith only [hl]

theorem N_b : N b < 0 := by
  have he : b * exp (20590197964 / 10000000000) < 1 := by
    rw [exp_eight]
    have h := Real.exp_bound (by rw [abs_of_pos (by positivity)]; norm_num : |(20590197964:ℝ) / 10000000000 / 8| ≤ 1) (n:=12) (by decide)
    have hu := sub_le_iff_le_add.mp (abs_le.mp h).2
    rw [abs_of_pos (by positivity)] at hu
    norm_num [Finset.sum_range_succ, Nat.factorial] at hu ⊢
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hu 8) (show 0 ≤ b by unfold b; positivity)) ?_
    norm_num [b]
  have hl : log b < -(20590197964 / 10000000000) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num [b] : 0 < b), exp_neg, inv_eq_one_div,
      lt_div_iff₀ (exp_pos _)]
    exact he
  unfold N b at *
  linarith only [hl]

theorem bracket : 0 < a ∧ a < b ∧ b < exp (-1) := by
  refine ⟨by norm_num [a],by norm_num [a,b],?_⟩
  rw [exp_neg,inv_eq_one_div,lt_div_iff₀ (exp_pos _)]
  unfold b
  linarith [Real.exp_one_lt_d9]

theorem zero_exists : ∃ x ∈ Icc a b, N x = 0 := by
  apply intermediate_value_Icc' bracket.2.1.le
  · intro x hx
    exact (derivN (bracket.1.trans_le hx.1)).continuousAt.continuousWithinAt
  exact ⟨N_b.le,N_a.le⟩

def x₀ := Classical.choose zero_exists
def H₀ := 1-x₀
def cStar := H₀*(1-m H₀)

theorem located : x₀ ∈ Icc a b := (Classical.choose_spec zero_exists).1
theorem at_root : N x₀ = 0 := (Classical.choose_spec zero_exists).2
theorem before_cut : x₀ ∈ Ioo (0:ℝ) (exp (-1)) :=
  ⟨bracket.1.trans_le located.1,located.2.trans_lt bracket.2.2⟩
theorem interior_root : x₀ ∈ Ioo (0:ℝ) 1 := ⟨before_cut.1,before_cut.2.trans neg_phase⟩

theorem pos_before {x : ℝ} (hx : 0 < x) (he : x < x₀) : 0 < N x := by
  rw [← at_root]
  exact N_left ⟨hx,(he.trans before_cut.2).le⟩ ⟨before_cut.1,before_cut.2.le⟩ he

theorem neg_after {x : ℝ} (he : x₀ < x) (hx : x < 1) : N x < 0 := by
  rcases le_total x (exp (-1)) with h|h
  · rw [← at_root]
    exact N_left ⟨before_cut.1,before_cut.2.le⟩ ⟨before_cut.1.trans he,h⟩ he
  · have hh := N_right ⟨h,hx.le⟩ ⟨neg_phase.le,le_rfl⟩ hx
    simpa [N] using hh

theorem unique_root : ∃! x : ℝ, x ∈ Ioo (0:ℝ) 1 ∧ N x = 0 := by
  refine ⟨x₀,⟨interior_root,at_root⟩,?_⟩
  rintro x ⟨hx,he⟩
  rcases lt_trichotomy x x₀ with h|h|h
  · exact False.elim ((pos_before hx.1 h).ne' he)
  · exact h
  · exact False.elim ((neg_after h hx.2).ne he)

theorem critical_value : cStar = (1-x₀^2)/(2-x₀) := by
  have h0 := interior_root.1
  have h1 := interior_root.2
  have hs : 0 < 1-x₀ := by linarith
  have hr : 0 < 2-x₀ := by linarith
  rw [cStar,H₀,objective hs,sub_sub_cancel,G]
  field_simp
  have hn := at_root
  unfold N at hn
  linear_combination x₀ * hn

theorem narrow : 0.5253752166 < cStar ∧ cStar < 0.5253752167 := by
  have hu := located.2
  have hl := located.1
  have ha := bracket.1
  have h : 0 < 2-x₀ := by linarith [interior_root.2]
  have hu' := pow_le_pow_left₀ (ha.le.trans hl) hu 2
  have hl' := pow_le_pow_left₀ ha.le hl 2
  rw [critical_value,lt_div_iff₀ h,div_lt_iff₀ h]
  unfold a b at *
  constructor <;> linarith only [hu,hl,hu',hl']

theorem unique_max_interior {x : ℝ} (hx : 0 < x) (hx' : x < 1) (hne : x ≠ x₀) : G x < G x₀ := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hm : StrictMonoOn G (Icc x x₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t ht => (derivG (hx.trans_le ht.1) (ht.2.trans_lt interior_root.2)).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro t ht
      have h0 := hx.trans ht.1
      have h1 := ht.2.trans interior_root.2
      rw [(derivG h0 h1).deriv]
      exact div_pos (pos_before h0 ht.2) (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr h1)))
    exact hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h
  · have hm : StrictAntiOn G (Icc x₀ x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t ht => (derivG (interior_root.1.trans_le ht.1) (ht.2.trans_lt hx')).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro t ht
      have h0 := interior_root.1.trans ht.1
      have h1 := ht.2.trans hx'
      rw [(derivG h0 h1).deriv]
      exact div_neg_of_neg_of_pos (neg_after ht.1 h1) (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr h1)))
    exact hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h

theorem global_max {H : ℝ} (h : H ∈ Icc (0:ℝ) 1) (hne : H ≠ H₀) : H*(1-m H) < cStar := by
  rcases h.1.eq_or_lt with hh|hh
  · rw [← hh,zero_mul]
    linarith [narrow.1]
  rcases h.2.eq_or_lt with h'|h'
  · rw [h']
    norm_num [m]
    linarith [narrow.1]
  rw [objective hh,cStar,H₀,objective (sub_pos.mpr interior_root.2),sub_sub_cancel]
  apply unique_max_interior (by linarith) (by linarith)
  intro he
  exact hne (by unfold H₀; linarith)

theorem quadratic_remainder {w A : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (hA : 0 ≤ A) (hA' : A < 1) :
    OverlapBudget.root w A - (1-w + A*w*(1-w)^2) ∈ Icc 0 (A^2/2) := by
  obtain ⟨⟨hr,hr'⟩,he⟩ := OverlapBudget.root_exact hw hw' hA'
  set r := OverlapBudget.root w A
  have h0 : 0 ≤ 1-w := by linarith
  have hlow : 1-w ≤ r := by nlinarith [mul_nonneg (mul_nonneg hw hA) (sq_nonneg r)]
  have hdiff : r-(1-w) ≤ A/2 := by
    have hl := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=2) hr.le hr') (mul_nonneg hw hA)
    nlinarith [mul_le_mul_of_nonneg_right hw' hA]
  have hs : r^2 - (1-w)^2 ≤ A := by
    nlinarith [mul_le_mul_of_nonneg_left (show r + (1-w) ≤ 2 by linarith) (sub_nonneg.mpr hlow)]
  have hf : 0 ≤ r^2-(1-w)^2 := sub_nonneg.mpr (pow_le_pow_left₀ h0 hlow 2)
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hw hA) hf]
  · nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hs hw' hw hA) hA]

theorem critical_negative : deriv (deriv G) x₀ < 0 := by
  have h0 := interior_root.1
  have h1 := interior_root.2
  have hl := (Real.log_lt_iff_lt_exp h0).mpr before_cut.2
  have hd : 0 < 2*(1-x₀)^2 := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr h1))
  have hh : deriv G =ᶠ[𝓝 x₀] (fun x => N x / (2*(1-x)^2)) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact (derivG ht.1 ht.2).deriv
  have hden := ((((hasDerivAt_const x₀ (1:ℝ)).sub (hasDerivAt_id' x₀)).pow 2).const_mul 2)
  have hq := (derivN h0).div hden hd.ne'
  rw [hh.deriv_eq, hq.deriv, at_root, zero_mul, sub_zero]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hd)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos (by norm_num) (sub_pos.mpr h1)) (by linarith)) hd

theorem maximum_at_zero : IsGreatest
    ((fun H => H * OverlapBudget.root (m H) 0) '' Icc (0:ℝ) 1) cStar := by
  have hH : H₀ ∈ Icc (0:ℝ) 1 := by
    unfold H₀
    constructor <;> linarith [interior_root.1,interior_root.2]
  have hr (y : ℝ) : OverlapBudget.root y 0 = 1-y := by
    simp only [OverlapBudget.root,mul_zero,zero_mul,sub_zero,Real.sqrt_one]
    ring
  refine ⟨⟨H₀,hH,by simp only [hr, cStar]⟩,?_⟩
  rintro _ ⟨H,h,rfl⟩
  simp only [hr]
  by_cases he : H = H₀
  · rw [he, cStar]
  · exact (global_max h he).le

theorem gap_log {x : ℝ} (hx : 0 < x) : x-1 ≤ x*log x := by
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hh
  have h := mul_le_mul_of_nonneg_left hh hx.le
  rw [mul_sub, mul_inv_cancel₀ hx.ne'] at h
  linarith

def massNum (x : ℝ) := 1/2 - 2*x + (3/2 - log x)*x^2

theorem massNum_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt massNum (2*(x-1-x*log x)) x := by
  have hi := hasDerivAt_id' x
  convert (((hasDerivAt_const x (1/2:ℝ)).sub (hi.const_mul 2)).add
    (((hasDerivAt_const x (3/2:ℝ)).sub (Real.hasDerivAt_log hx.ne')).mul (hi.pow 2))) using 1
  norm_num
  field_simp
  ring

theorem mean_range {H : ℝ} (h : H ∈ Icc (0:ℝ) 1) : m H ∈ Icc (0:ℝ) (1/2) := by
  rcases h.1.eq_or_lt with hh|hh
  · norm_num [← hh,m]
  rcases h.2.eq_or_lt with he|he
  · norm_num [he,m]
  have hx : 0 < 1-H := sub_pos.mpr he
  have hx' : 1-H ≤ 1 := by linarith
  have ha : AntitoneOn massNum (Icc (1-H) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x ht => (massNum_deriv (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun x ht => (massNum_deriv (hx.trans ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x ht
      rw [(massNum_deriv (hx.trans ht.1)).deriv]
      linarith [gap_log (hx.trans ht.1)]
  have hp := ha (left_mem_Icc.mpr hx') (right_mem_Icc.mpr hx') hx'
  rw [show massNum 1 = 0 by norm_num [massNum]] at hp
  refine ⟨div_nonneg hp (sq_nonneg _),?_⟩
  rw [m, div_le_iff₀ (sq_pos_of_pos hh)]
  nlinarith [mul_le_mul_of_nonneg_left (gap_log hx) hx.le]

theorem scalar_expansion {H A : ℝ} (h : H ∈ Icc (0:ℝ) 1) (hA : 0 ≤ A) (hA' : A < 1) :
    H * OverlapBudget.root (m H) A - (H*(1-m H) + A * H*m H*(1-m H)^2) ∈ Icc 0 (A^2/2) := by
  have hm := mean_range h
  have hd := quadratic_remainder hm.1 hm.2 hA hA'
  constructor
  · nlinarith only [mul_nonneg h.1 hd.1]
  · nlinarith only [mul_le_mul h.2 hd.2 hd.1 zero_le_one]
#print axioms mean_match
#print axioms objective
#print axioms derivN
#print axioms derivG
#print axioms neg_phase
#print axioms N_left
#print axioms N_right
#print axioms exp_eight
#print axioms N_a
#print axioms N_b
#print axioms bracket
#print axioms zero_exists
#print axioms located
#print axioms at_root
#print axioms before_cut
#print axioms interior_root
#print axioms pos_before
#print axioms neg_after
#print axioms unique_root
#print axioms critical_value
#print axioms narrow
#print axioms unique_max_interior
#print axioms global_max
#print axioms quadratic_remainder
#print axioms critical_negative
#print axioms maximum_at_zero
#print axioms gap_log
#print axioms massNum_deriv
#print axioms mean_range
#print axioms scalar_expansion
end Paper3.ModelOptimum
