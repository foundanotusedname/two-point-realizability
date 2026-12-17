import Pilot.Paper1Full.Resampling

/-! Complete cells of a finite torus.  After the partition is fixed, all
sites of a cell read a single label. Different cells read different labels. -/
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
namespace Paper1Full.CellVariance
open Paper1Full.Resampling
variable {I A : Type} [Fintype I] [MeasurableSpace A]

/-- No boundary error is needed on a torus. -/
theorem group_cells [DecidableEq I] (anchor : I → I) (x : I → ℝ) :
    (∑ i, x i) = ∑ z, ∑ i ∈ univ.filter (fun i => anchor i = z), x i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

omit [MeasurableSpace A] in
theorem group_square [DecidableEq I] (anchor : I → I) (X : I → A → ℝ)
    (ω : I → A) :
    (∑ i, X i (ω (anchor i)))^2 =
      (∑ z, ∑ i ∈ univ.filter (fun i => anchor i = z), X i (ω z))^2 := by
  rw [group_cells anchor]
  congr 1
  exact sum_congr rfl fun z _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

variable (μ : Measure A) [IsProbabilityMeasure μ]

omit [Fintype I] in
theorem coordinate_integral (F : A → ℝ) (hF : Measurable F) (z : I) :
    (∫ ω, F (ω z) ∂iid μ I) = ∫ x, F x ∂μ := by
  have h := integral_map (μ := iid μ I) (measurable_pi_apply z).aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [eval_law] at h
  exact h.symm

theorem iid_square (F : I → A → ℝ) (hm : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) (hc : ∀ i, (∫ x, F i x ∂μ) = 0) :
    (∫ ω, (∑ i, F i (ω i))^2 ∂iid μ I) = ∑ i, ∫ x, (F i x)^2 ∂μ := by
  classical
  let G := fun (i : I) (ω : I → A) => F i (ω i)
  have hg (i) : Measurable (G i) := (hm i).comp (measurable_pi_apply i)
  have hi (i j : I) : Integrable (fun ω => G i ω * G j ω) (iid μ I) := by
    refine (integrable_const (μ := iid μ I) (1:ℝ)).mono'
      ((hg i).mul (hg j)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (hb i (ω i)) (abs_nonneg _) (hb j (ω j))
  have hz (i j : I) (hne : j ≠ i) : (∫ ω, G i ω * G j ω ∂iid μ I) = 0 := by
    have hind : IndepFun (G i) (G j) (iid μ I) :=
      ((independent_labels μ I).indepFun hne.symm).comp (hm i) (hm j)
    have he := (indepFun_iff_map_prod_eq_prod_map_map (hg i).aemeasurable (hg j).aemeasurable).mp hind
    have hmul : Measurable (fun x : ℝ × ℝ => x.1 * x.2) := by fun_prop
    have eq := integral_map (μ := iid μ I) ((hg i).prodMk (hg j)).aemeasurable hmul.aestronglyMeasurable
    rw [he,integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x),
      integral_map (hg i).aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at eq
    have h0 : (∫ ω, G i ω ∂iid μ I) = 0 := (coordinate_integral μ _ (hm i) i).trans (hc i)
    refine eq.symm.trans ?_
    rw [h0,zero_mul]
  change (∫ ω, (∑ i, G i ω)^2 ∂iid μ I) = _
  simp_rw [sq,sum_mul,mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hi i j),sum_eq_single_of_mem i (mem_univ _)
    (fun j _ h => hz i j h)]
  exact coordinate_integral μ (fun x => F i x * F i x) ((hm i).mul (hm i)) i

theorem conditional_bound [DecidableEq I] (anchor : I → I) (X : I → A → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hc : ∀ i, (∫ x, X i x ∂μ) = 0)
    (hb : ∀ z x, |∑ i ∈ univ.filter (fun i => anchor i = z), X i x| ≤ 1)
    (hv : ∀ z, (∫ x, (∑ i ∈ univ.filter (fun i => anchor i = z), X i x)^2 ∂μ) ≤ 1/4) :
    (∫ ω, (∑ i, X i (ω (anchor i)))^2 ∂iid μ I) ≤ ((univ.image anchor).card : ℝ) / 4 := by
  let F := fun (z : I) (x : A) => ∑ i ∈ univ.filter (fun i => anchor i = z), X i x
  have hF (z) : Measurable (F z) := Finset.measurable_sum _ fun i _ => hm i
  have h0 (z) : (∫ x, F z x ∂μ) = 0 := by
    unfold F
    rw [integral_finset_sum _ (fun i _ => hi i)]
    exact sum_eq_zero fun i _ => hc i
  simp_rw [group_square anchor X]
  change (∫ ω, (∑ z, F z (ω z))^2 ∂iid μ I) ≤ _
  rw [iid_square μ F hF hb h0]
  rw [← sum_subset (subset_univ (univ.image anchor)) (f := fun z => ∫ x, (F z x)^2 ∂μ) (by
    intro z _ hz
    have he : univ.filter (fun i => anchor i = z) = ∅ := by
      ext i
      have hne : anchor i ≠ z := fun h => hz (mem_image.mpr ⟨i,mem_univ _,h⟩)
      simp [hne]
    simp [F,he])]
  refine le_trans (b := ∑ _z ∈ univ.image anchor, (1:ℝ)/4) (sum_le_sum (fun z _ => hv z)) ?_
  simp [div_eq_mul_inv]

theorem image_count [DecidableEq I] (a : I → I) :
    ((univ.image a).card : ℝ) = ∑ z, if z ∈ univ.image a then (1:ℝ) else 0 := by
  rw [← sum_filter]
  have he : univ.filter (fun z => z ∈ univ.image a) = univ.image a := by ext; simp
  simp [he]

theorem used_expectation {Ω : Type} [MeasurableSpace Ω] [DecidableEq I]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (a : Ω → I → I)
    (hm : ∀ z, MeasurableSet {ω | z ∈ univ.image (a ω)}) (b : ℝ)
    (hb : ∀ z, ν.real {ω | z ∈ univ.image (a ω)} ≤ b) :
    (∫ ω, ((univ.image (a ω)).card : ℝ) ∂ν) ≤ (Fintype.card I : ℝ) * b := by
  let E := fun z => {ω | z ∈ univ.image (a ω)}
  have hcard (ω) : ((univ.image (a ω)).card : ℝ) =
      ∑ z, (E z).indicator (fun _ => (1:ℝ)) ω := by
    rw [image_count]
    apply sum_congr rfl
    intro z _
    by_cases h : z ∈ univ.image (a ω)
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ E z from h)]
    · rw [if_neg h, Set.indicator_of_not_mem (show ω ∉ E z from h)]
  simp_rw [hcard]
  rw [integral_finset_sum _ (fun z _ => (integrable_const (μ := ν) (1:ℝ)).indicator (hm z))]
  refine le_trans (b := ∑ _z : I, b) (sum_le_sum (fun z _ => ?_)) (by simp)
  rw [integral_indicator (hm z),setIntegral_const,smul_eq_mul,mul_one]
  exact hb z

theorem average_bound {Ω : Type} [MeasurableSpace Ω] [DecidableEq I]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (a : Ω → I → I)
    (hm : ∀ z, MeasurableSet {ω | z ∈ univ.image (a ω)}) (b : ℝ)
    (hb : ∀ z, ν.real {ω | z ∈ univ.image (a ω)} ≤ b)
    (X : Ω → I → A → ℝ) (hX : ∀ w i, Measurable (X w i))
    (hi : ∀ w i, Integrable (X w i) μ) (hc : ∀ w i, (∫ x, X w i x ∂μ) = 0)
    (hB : ∀ w z x, |∑ i ∈ univ.filter (fun i => a w i = z), X w i x| ≤ 1)
    (hV : ∀ w z, (∫ x, (∑ i ∈ univ.filter (fun i => a w i = z), X w i x)^2 ∂μ) ≤ 1/4) :
    (∫ w, ∫ ω, (∑ i, X w i (ω (a w i)))^2 ∂iid μ I ∂ν) ≤ (Fintype.card I : ℝ) * b / 4 := by
  have hint : Integrable (fun w => ((univ.image (a w)).card : ℝ)) ν := by
    have he : (fun w => ((univ.image (a w)).card : ℝ)) =
        (fun w => ∑ z, {u | z ∈ univ.image (a u)}.indicator (fun _ => (1:ℝ)) w) := by
      funext w
      rw [image_count]
      exact sum_congr rfl fun z _ => by simp [Set.indicator]
    rw [he]
    exact integrable_finset_sum _ (fun z _ => (integrable_const _).indicator (hm z))
  refine le_trans (b := ∫ w, ((univ.image (a w)).card : ℝ) / 4 ∂ν) ?_ ?_
  · apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun w => integral_nonneg fun _ => sq_nonneg _
    · exact hint.div_const 4
    · exact Eventually.of_forall fun w => conditional_bound μ (a w) (X w) (hX w) (hi w)
        (hc w) (hB w) (hV w)
  · rw [integral_div]
    exact div_le_div_of_nonneg_right (used_expectation ν a hm b hb) (by norm_num)

#print axioms image_count
#print axioms average_bound
#print axioms used_expectation
#print axioms group_cells
#print axioms group_square
#print axioms coordinate_integral
#print axioms iid_square
#print axioms conditional_bound
end Paper1Full.CellVariance
end
