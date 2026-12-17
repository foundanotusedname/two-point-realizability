import Pilot.Paper3.FPSCompare
import Pilot.Analysis.FPSLimit
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory ProbabilityTheory Real Set Filter Topology
noncomputable section
namespace Paper3.FPSProbability
open Paper3.FPS Paper3.Asymptotic
set_option maxHeartbeats 800000

variable {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
  [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ]

def sample (n : ℕ) : Measure (Fin n → E) := Measure.pi (fun _ => μ)
instance sample_prob (n : ℕ) : IsProbabilityMeasure (sample μ n) := by
  unfold sample
  infer_instance

def near : Set (E × E) := {x | dist x.1 x.2 ≤ 1}
def overlap : ℝ := (μ.prod μ).real near

def fail {n : ℕ} (i j : Fin n) : Set (Fin n → E) :=
  {x | i ≠ j ∧ dist (x i) (x j) ≤ 1}

def bad (E : Type*) [MetricSpace E] (n : ℕ) : Set (Fin n → E) :=
  ⋃ i, ⋃ j, fail i j

def p (n : ℕ) := (sample μ n).real (bad E n)ᶜ

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem good_iff {n : ℕ} (x : Fin n → E) :
    x ∈ (bad E n)ᶜ ↔ ∀ i j, i ≠ j → 1 < dist (x i) (x j) := by
  simp [bad,fail,not_le]

omit [BorelSpace E] in
theorem marginal {n : ℕ} (i : Fin n) : (sample μ n).map (fun x => x i) = μ := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have he : (fun x : Fin n → E => x i) ⁻¹' s =
      Set.univ.pi (fun j => if j = i then s else Set.univ) := by
    ext x
    simp [Set.mem_pi]
  rw [he, sample, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [BorelSpace E] in
theorem pair_law {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (sample μ n).map (fun x => (x i, x j)) = μ.prod μ := by
  let f := fun (k : Fin n) (x : Fin n → E) => x k
  have hi : iIndepFun f (sample μ n) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (f := f) (μ := sample μ n) (fun k => (measurable_pi_apply k).aemeasurable)).mpr
    change (sample μ n).map id = Measure.pi (fun k => (sample μ n).map (fun x => x k))
    simp_rw [marginal μ, Measure.map_id]
    rfl
  have he := (indepFun_iff_map_prod_eq_prod_map_map
    (f := f i) (g := f j) (μ := sample μ n) (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).mp (hi.indepFun h)
  dsimp [f] at he
  rw [marginal μ, marginal μ] at he
  exact he

theorem measurable_near : MeasurableSet (near : Set (E × E)) :=
  measurableSet_le (measurable_fst.dist measurable_snd) measurable_const

theorem fail_measure {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (sample μ n).real (fail i j) = overlap μ := by
  have hf : (fail i j : Set (Fin n → E)) = (fun x => (x i,x j)) ⁻¹' near := by
    ext x
    simp [near,fail,h]
  unfold overlap
  rw [hf, measureReal_def, measureReal_def, ← pair_law μ i j h,
    Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) measurable_near]

theorem bad_measurable (n : ℕ) : MeasurableSet (bad E n) := by
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  by_cases h : i = j
  · simp [fail,h]
  · simp only [fail,h,ne_eq,not_false_eq_true,true_and]
    exact measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply j)) measurable_const

theorem deficit (n : ℕ) : 1 - p μ n = (sample μ n).real (bad E n) := by
  have hh := measureReal_add_measureReal_compl (μ := sample μ n) (bad_measurable (E := E) n)
  rw [measureReal_univ_eq_one] at hh
  unfold p
  linarith

omit [BorelSpace E] in
theorem p_zero : p μ 0 = 1 := by
  have hem : bad E 0 = ∅ := by ext x; simp [bad]
  simp [p,hem]

omit [BorelSpace E] in
theorem p_one : p μ 1 = 1 := by
  have hem : bad E 1 = ∅ := by
    ext x
    simp [bad,fail]
    exact fun i j h => (h (Subsingleton.elim i j)).elim
  simp [p,hem]

theorem p_two : p μ 2 = 1 - overlap μ := by
  have he : bad E 2 = fail (0 : Fin 2) 1 := by
    ext x
    simp only [bad, mem_iUnion, fail, mem_setOf_eq]
    constructor
    · rintro ⟨i,j,hij,h⟩
      refine ⟨by decide,?_⟩
      fin_cases i <;> fin_cases j <;> first | exact h | exact (dist_comm _ _).le.trans h | exact (hij rfl).elim
    · exact fun h => ⟨0,1,h⟩
  have hh := deficit μ 2
  rw [he, fail_measure μ _ _ (by decide)] at hh
  linarith

omit [BorelSpace E] in
theorem p_mem (n : ℕ) : p μ n ∈ Icc (0:ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  exact (measureReal_mono (subset_univ _)).trans (le_of_eq measureReal_univ_eq_one)

theorem coefficient_error (n : ℕ) :
    1 - p μ (n+2) ≤ overlap μ * (n+2) * (n+1) := by
  rw [deficit]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hb (i : Fin (n+2)) :
      (sample μ (n+2)).real (⋃ j, fail i j) ≤ (n+1:ℝ) * overlap μ := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have he : (fail i i : Set (Fin (n+2) → E)) = ∅ := by ext x; simp [fail]
    rw [he,measureReal_empty,zero_add]
    apply le_of_eq
    calc
      _ = ∑ _j ∈ Finset.univ.erase i, overlap μ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        exact fail_measure μ i j (Ne.symm (Finset.mem_erase.mp hj).1)
      _ = (n+1:ℝ) * overlap μ := by simp [Finset.card_erase_of_mem]
  refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
def ballLaw (d : ℕ) : Measure (Space d) :=
  ProbabilityTheory.cond volume (Metric.closedBall 0 1)
instance ball_prob (d : ℕ) : IsProbabilityMeasure (ballLaw d) :=
  cond_isProbabilityMeasure_of_finite
    (Metric.measure_closedBall_pos volume (0 : Space d) zero_lt_one).ne'
    measure_closedBall_lt_top.ne

theorem coeff_limit (h : Tendsto (fun d => overlap (ballLaw d)) atTop (𝓝 0)) :
    Tendsto (fun d => opt (p (ballLaw d))) atTop (𝓝 (1/exp 1)) :=
  fps_limit (fun d => p (ballLaw d)) (fun d => overlap (ballLaw d))
    h (fun _ => measureReal_nonneg) (fun d => p_mem (ballLaw d)) (fun d => p_zero (ballLaw d))
    (fun d => p_one (ballLaw d)) (fun d => coefficient_error (ballLaw d))

open Metric

theorem ball_bound {d : ℕ} (s : Set (Space d)) (x : Space d) {r : ℝ}
    (hr : 0 ≤ r) (h : closedBall 0 1 ∩ s ⊆ closedBall x r) :
    (ballLaw d).real s ≤ r^d := by
  have hp : 0 < volume.real (closedBall (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hv := measureReal_mono (μ := volume) h measure_closedBall_lt_top.ne
  rw [Measure.addHaar_real_closedBall' volume x hr, finrank_euclideanSpace_fin] at hv
  rw [measureReal_def, ballLaw, cond_apply measurableSet_closedBall,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  exact (div_le_iff₀ hp).mpr hv

theorem lens {d : ℕ} (x : Space d) (hx : 1/2 < ‖x‖) :
    closedBall (0 : Space d) 1 ∩ closedBall x 1 ⊆
      closedBall ((1/2:ℝ) • x) (31/32) := by
  rintro y ⟨hy,hz⟩
  rw [mem_closedBall, dist_zero_right] at hy
  rw [mem_closedBall, dist_eq_norm] at hz ⊢
  have h := parallelogram_law_with_norm ℝ y (y - x)
  rw [show y - (y-x) = x by abel, show y + (y-x) = (2:ℝ) • (y - (1/2:ℝ) • x) by module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  nlinarith [norm_nonneg y, norm_nonneg (y-x)]

theorem overlap_bound (d : ℕ) :
    overlap (ballLaw d) ≤ (1/2:ℝ)^d + (31/32:ℝ)^d := by
  let m := ballLaw d
  let f : Space d × Space d → ℝ := near.indicator (fun _ => 1)
  let B := closedBall (0 : Space d) (1/2)
  have hf : Integrable f (m.prod m) :=
    (integrable_const (1 : ℝ)).indicator measurable_near
  have hb : MeasurableSet B := measurableSet_closedBall
  have hb' : Integrable (B.indicator (fun _ => (1:ℝ))) m := (integrable_const _).indicator hb
  have h1 : overlap m = ∫ p, f p ∂m.prod m := (integral_indicator_one measurable_near).symm
  change overlap m ≤ _
  rw [h1, integral_prod f hf]
  calc
    _ ≤ ∫ x, B.indicator (fun _ => (1:ℝ)) x + (31/32:ℝ)^d ∂m := by
      apply integral_mono hf.integral_prod_left (hb'.add (integrable_const _))
      intro x
      change (∫ y, f (x,y) ∂m) ≤ _
      have he : (fun y => f (x,y)) = (closedBall x 1).indicator (fun _ => (1:ℝ)) := by
        ext y
        simp [f,near,indicator,mem_closedBall,dist_comm x y]
      rw [he, integral_indicator_const (1:ℝ) measurableSet_closedBall, smul_eq_mul, mul_one]
      simp only [Pi.add_apply]
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
        exact le_trans (measureReal_mono (subset_univ _)) (by simp; positivity)
      · rw [indicator_of_not_mem hx, zero_add]
        apply ball_bound _ _ (by norm_num) (lens x _)
        simpa [B, mem_closedBall] using hx
    _ ≤ _ := by
      rw [integral_add hb' (integrable_const _), integral_indicator_const (1:ℝ) hb, integral_const]
      simp only [measureReal_univ_eq_one, one_smul, smul_eq_mul, mul_one, one_mul]
      exact add_le_add (ball_bound B 0 (by norm_num) inter_subset_right) le_rfl

theorem overlap_vanishes :
    Tendsto (fun d => overlap (ballLaw d)) atTop (𝓝 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 31/32)
    (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ => measureReal_nonneg) overlap_bound

theorem uniform_ball_fps_limit :
    Tendsto (fun d => opt (p (ballLaw d))) atTop (𝓝 (1 / exp 1)) :=
  coeff_limit overlap_vanishes

omit [BorelSpace E] in
/-- Whenever the second coefficient is positive, the supremum is a maximum. -/
theorem attained (h2 : 0 < p μ 2) :
    ∃ a : ℝ, 0 < a ∧ opt (p μ) = a / series (p μ) a := by
  let P := p μ
  have hP := p_mem μ
  have h0 : P 0 = 1 := p_zero μ
  have h1 : P 1 = 1 := p_one μ
  have hp : 0 < P 2 := h2
  have ht (a : ℝ) (ha : 0 ≤ a) : 1+a+P 2*a^2/2 ≤ series P a := by
    have hc : Summable (fun n : ℕ => P n * a^n / n.factorial) :=
      Summable.of_nonneg_of_le (fun n => by
        have : 0 ≤ P n := (hP n).1
        positivity) (fun n => div_le_div_of_nonneg_right
          (mul_le_of_le_one_left (by positivity) (hP n).2) (by positivity)) (taylor a).summable
    have hh := hc.sum_le_tsum (Finset.range 3)
      (fun i _ => by have : 0 ≤ P i := (hP i).1; positivity)
    norm_num [Finset.sum_range_succ, h0, h1, Nat.factorial] at hh
    exact hh
  have hpos (a : ℝ) (ha : 0 ≤ a) : 0 < series P a :=
    lt_of_lt_of_le (by positivity) (ht a ha)
  let R := 1 + 2*exp 1 / P 2
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hc : ContinuousOn (series P) (Icc 0 R) := by
    apply continuousOn_tsum (f := fun (n : ℕ) (a : ℝ) => P n * a^n / n.factorial)
      (fun _ => by fun_prop) (taylor R).summable
    intro n a ha
    have hn : 0 ≤ P n := (hP n).1
    have ha0 := ha.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (by positivity) (hP n).2).trans
      (pow_le_pow_left₀ ha.1 ha.2 n)) (by positivity)
  have hmem : (1:ℝ) ∈ Icc 0 R := ⟨zero_le_one,hR⟩
  have hratio : ContinuousOn (fun a => a / series P a) (Icc 0 R) :=
    continuousOn_id.div hc (fun a ha => (hpos a ha.1).ne')
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨1,hmem⟩ hratio
  have hm1 : 1 / series P 1 ≤ a / series P a := hm hmem
  have ha0 : 0 < a := by
    rcases ha.1.eq_or_lt with e|e
    · rw [← e, zero_div] at hm1
      exact False.elim ((not_le.mpr (one_div_pos.mpr (hpos 1 zero_le_one))) hm1)
    · exact e
  refine ⟨a,ha0,?_⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨a,ha0,rfl⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  change 0 < b at hb
  change b / series P b ≤ a / series P a
  by_cases h : b ≤ R
  · exact hm ⟨hb.le,h⟩
  have h' : 2*exp 1 / P 2 < b := by unfold R at h; linarith
  have hu : b * exp 1 ≤ series P b := by
    have hx := (div_lt_iff₀ hp).mp h'
    nlinarith [ht b hb.le, mul_lt_mul_of_pos_right hx hb]
  apply le_trans _ hm1
  rw [div_le_div_iff₀ (hpos b hb.le) (hpos 1 zero_le_one), one_mul]
  exact (mul_le_mul_of_nonneg_left (exp_bound hP zero_lt_one) hb.le).trans hu

/-- A ball strictly inside the unit ball has positive conditional mass. -/
theorem inner_mass {d : ℕ} (x : Space d) (hx : ‖x‖ = 3/4) :
    0 < ballLaw d (closedBall x (1/8)) := by
  have h : closedBall x (1/8) ⊆ closedBall (0 : Space d) 1 := by
    intro y hy
    have h' := dist_triangle y x 0
    rw [dist_zero_right x,hx] at h'
    rw [mem_closedBall] at hy ⊢
    linarith
  rw [ballLaw, cond_apply measurableSet_closedBall, inter_eq_self_of_subset_right h]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr measure_closedBall_lt_top.ne)
    (measure_closedBall_pos volume x (by norm_num : (0:ℝ) < 1/8)).ne')

/-- Two independent uniform points can land near opposite ends of a diameter. -/
theorem two_pos {d : ℕ} (hd : 1 ≤ d) : 0 < p (ballLaw d) 2 := by
  let i : Fin d := ⟨0,hd⟩
  let v : Space d := EuclideanSpace.single i (3/4 : ℝ)
  have hv : ‖v‖ = 3/4 := by norm_num [v,EuclideanSpace.norm_single]
  let f : Fin 2 → Set (Space d) := fun j => closedBall (if j = 0 then v else -v) (1/8)
  have hsub : Set.univ.pi f ⊆ (bad (Space d) 2)ᶜ := by
    intro x hx
    have h0 : dist (x 0) v ≤ 1/8 := by simpa [f,mem_closedBall] using hx 0 (mem_univ _)
    have h1 : dist (x 1) (-v) ≤ 1/8 := by simpa [f,mem_closedBall] using hx 1 (mem_univ _)
    have hvv : dist v (-v) = 3/2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, hv]
      norm_num
    have h01 : 1 < dist (x 0) (x 1) := by
      rw [dist_comm] at h0
      linarith [dist_triangle v (x 0) (-v), dist_triangle (x 0) (x 1) (-v)]
    rw [good_iff]
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | exact h01 | (rw [dist_comm]; exact h01)
  have hm : 0 < sample (ballLaw d) 2 (Set.univ.pi f) := by
    rw [sample, Measure.pi_pi]
    apply pos_iff_ne_zero.mpr
    refine Finset.prod_ne_zero_iff.mpr fun j _ => (inner_mass (if j = 0 then v else -v) ?_).ne'
    split <;> simp [hv]
  exact ENNReal.toReal_pos (ne_of_gt (hm.trans_le (measure_mono hsub))) (measure_ne_top _ _)

theorem ball_max {d : ℕ} (hd : 1 ≤ d) :
    ∃ a : ℝ, 0 < a ∧ opt (p (ballLaw d)) = a / series (p (ballLaw d)) a :=
  attained (ballLaw d) (two_pos hd)

/-- The quadratic bound uses the actual two-point avoidance probability. -/
theorem quadratic_bound {d : ℕ} (hd : 1 ≤ d) :
    opt (p (ballLaw d)) ≤ 1 / (1 + √(2 * p (ballLaw d) 2)) := by
  let μ := ballLaw d
  have hp := p_mem μ
  have hpos : 0 < p μ 2 := two_pos hd
  obtain ⟨a,ha,e⟩ := ball_max hd
  rw [e]
  have ht : 1 + a + p μ 2 * a^2 / 2 ≤ series (p μ) a := by
    have hh := (terms hp ha).sum_le_tsum (Finset.range 3) (by
      intro n _
      exact div_nonneg (mul_nonneg (hp n).1 (by positivity)) (by positivity))
    norm_num [Finset.sum_range_succ, p_zero, p_one, Nat.factorial] at hh
    exact hh
  exact (div_le_div_of_nonneg_left ha.le (by positivity) ht).trans (fps_quadratic ha hpos)

#print axioms inner_mass
#print axioms two_pos
#print axioms ball_max
#print axioms quadratic_bound
#print axioms good_iff
#print axioms marginal
#print axioms pair_law
#print axioms measurable_near
#print axioms fail_measure
#print axioms bad_measurable
#print axioms deficit
#print axioms p_zero
#print axioms p_one
#print axioms p_two
#print axioms p_mem
#print axioms coefficient_error
#print axioms coeff_limit
#print axioms ball_bound
#print axioms lens
#print axioms overlap_bound
#print axioms overlap_vanishes
#print axioms uniform_ball_fps_limit
#print axioms attained
end Paper3.FPSProbability
