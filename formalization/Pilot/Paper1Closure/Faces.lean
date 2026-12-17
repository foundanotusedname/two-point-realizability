import Pilot.Paper1Full.Resampling
import Pilot.Paper1Phase.FluxReal

/-! Resampling a single uniform face in the full product measure.
All products and integrals below are over the infinite face field. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Faces
variable {I : Type} [DecidableEq I]
local instance : IsProbabilityMeasure uniform := uniform_prob

def replace (i : I) (p : (I → ℝ) × ℝ) (j : I) : ℝ := if j = i then p.2 else p.1 j

theorem replace_preserving (i : I) :
    MeasurePreserving (replace i) ((iid uniform I).prod uniform) (iid uniform I) := by
  have hm : Measurable (replace i) := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j = i
    · simpa only [replace,if_pos h] using
        (show Measurable (fun p : (I → ℝ) × ℝ => p.2) from measurable_snd)
    · simpa only [replace,if_neg h] using
        (show Measurable (fun p : (I → ℝ) × ℝ => p.1 j) from (measurable_pi_apply j).comp measurable_fst)
  refine ⟨hm,?_⟩
  apply Measure.eq_infinitePi (fun _ : I => uniform)
  intro s t ht
  have he : replace i ⁻¹' Set.pi (↑s) t = (Set.pi (↑(s.erase i)) t) ×ˢ
      (if i ∈ s then t i else Set.univ) := by
    ext p
    constructor
    · intro h
      constructor
      · intro j hj
        obtain ⟨hne,hm'⟩ := mem_erase.mp hj
        simpa only [replace,if_neg hne] using h (i:=j) hm'
      · split
        next hi => simpa only [replace,if_pos rfl] using h (i:=i) hi
        next => exact Set.mem_univ _
    · rintro ⟨h,g⟩ j hj
      by_cases he' : j = i
      · subst j
        simpa only [replace,if_pos rfl,if_pos (show i ∈ s from hj)] using g
      · simpa only [replace,if_neg he'] using h (i:=j) (mem_erase.mpr ⟨he',hj⟩)
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht),he,Measure.prod_prod,
    Measure.infinitePi_pi _ (fun j hj => ht j (mem_of_mem_erase hj))]
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    exact prod_erase_mul _ _ hi
  · rw [if_neg hi,measure_univ,mul_one,show s.erase i = s by ext j; by_cases h : j = i <;> simp [h,hi]]

theorem replace_integral (i : I) (G : (I → ℝ) → ℝ) (hg : Measurable G)
    (hb : ∀ U, |G U| ≤ 1) :
    (∫ U, G U ∂iid uniform I) =
      ∫ U, ∫ t, G (replace i (U,t)) ∂uniform ∂iid uniform I := by
  have hp := replace_preserving i
  have hi : Integrable G (iid uniform I) := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hb U)
  have he := integral_map (μ:=(iid uniform I).prod uniform) hp.measurable.aemeasurable
    hg.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.trans (integral_prod _ ((hp.integrable_comp hg.aestronglyMeasurable).mpr hi))

variable {x y u v : I}

def edge (a : ℝ) (x y : I) (U : I → ℝ) := center (a + (U x - U y))

omit [DecidableEq I] in
theorem edge_meas (a : ℝ) (x y : I) : Measurable (edge a x y) :=
  center_meas.comp (measurable_const.add ((measurable_pi_apply x).sub (measurable_pi_apply y)))

omit [DecidableEq I] in
theorem edge_bound (a : ℝ) (x y : I) (U : I → ℝ) : |edge a x y U| ≤ 1/2 := center_bound _

theorem positive_input (a : ℝ) (h : x ≠ y) (U : I → ℝ) (t : ℝ) :
    edge a x y (replace x (U,t)) = flux true (a-U y) t := by
  simp only [edge,replace,if_pos rfl,if_neg h.symm,flux,if_true]
  congr 1
  ring

theorem negative_input (a : ℝ) (h : x ≠ y) (U : I → ℝ) (t : ℝ) :
    edge a x y (replace y (U,t)) = flux false (a+U x) t := by
  simp only [edge,replace,if_pos rfl,if_neg h,flux,Bool.false_eq_true,if_false,if_true]
  congr 1
  ring

theorem edge_mean (a : ℝ) (h : x ≠ y) : (∫ U, edge a x y U ∂iid uniform I) = 0 := by
  rw [replace_integral x _ (edge_meas _ _ _) (fun U => (edge_bound _ _ _ U).trans (by norm_num))]
  simp only [positive_input a h,flux_mean,integral_zero]

theorem edge_second (a : ℝ) (h : x ≠ y) : (∫ U, edge a x y U ^ 2 ∂iid uniform I) = 1/12 := by
  have hb (U : I → ℝ) : |edge a x y U ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) ((edge_bound _ _ _ U).trans (by norm_num))
  rw [replace_integral x _ ((edge_meas _ _ _).pow_const 2) hb]
  simp only [positive_input a h,flux_variance,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

theorem edge_orthogonal (a b : ℝ) (h : x ≠ y)
    (hne : ¬ (x = u ∧ y = v)) (hs : ¬ (x = v ∧ y = u)) :
    (∫ U, edge a x y U * edge b u v U ∂iid uniform I) = 0 := by
  have hb (U : I → ℝ) : |edge a x y U * edge b u v U| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (edge_bound _ _ _ U) (edge_bound _ _ _ U) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hm := (edge_meas a x y).mul (edge_meas b u v)
  have he (i : I) (hi : u ≠ i) (hj : v ≠ i) (U : I → ℝ) (t : ℝ) :
      edge b u v (replace i (U,t)) = edge b u v U := by simp [edge,replace,hi,hj]
  have hp : (u ≠ x ∧ v ≠ x) ∨ (u ≠ y ∧ v ≠ y) := by
    by_cases hu : u = x
    · exact Or.inr ⟨hu ▸ h,fun hv => hne ⟨hu.symm,hv.symm⟩⟩
    by_cases hv : v = x
    · exact Or.inr ⟨fun hy => hs ⟨hv.symm,hy.symm⟩,hv ▸ h⟩
    exact Or.inl ⟨hu,hv⟩
  rcases hp with ⟨hu,hv⟩|⟨hu,hv⟩
  · rw [replace_integral x _ hm hb]
    simp only [he x hu hv,positive_input a h,integral_mul_const,flux_mean,zero_mul,integral_zero]
  · rw [replace_integral y _ hm hb]
    simp only [he y hu hv,negative_input a h,integral_mul_const,flux_mean,zero_mul,integral_zero]

#print axioms replace
#print axioms replace_preserving
#print axioms replace_integral
#print axioms edge
#print axioms edge_meas
#print axioms edge_bound
#print axioms positive_input
#print axioms negative_input
#print axioms edge_mean
#print axioms edge_second
#print axioms edge_orthogonal
end Paper1.Closure.Faces
end
