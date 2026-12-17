import Mathlib

/-!
# Multiplicative determining families on compact spaces

For the application the functions are exponentials of nonnegative test
integrals. Products correspond to adding kernels. The multiplier algebra
allows the Stone-Weierstrass argument without presuming convergence on any
additional products.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 3000000
variable {K I : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [OpensMeasurableSpace K]

omit [T2Space K] in
theorem compact_determining (e : I → C(K,ℝ)) (h1 : ∃ i, e i = 1)
    (hm : ∀ i j, ∃ k, e i * e j = e k)
    (hs : ∀ x y : K, x ≠ y → ∃ i, e i x ≠ e i y)
    (μ : ProbabilityMeasure K) (ν : ℕ → ProbabilityMeasure K)
    (h : ∀ i, Tendsto (fun n => ∫ x, e i x ∂(ν n : Measure K)) atTop
      (𝓝 (∫ x, e i x ∂(μ : Measure K)))) : Tendsto ν atTop (𝓝 μ) := by
  classical
  let L (p : ProbabilityMeasure K) (f : C(K,ℝ)) := ∫ x, f x ∂(p : Measure K)
  have hi (p : ProbabilityMeasure K) (f : C(K,ℝ)) : Integrable f (p : Measure K) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha (p : ProbabilityMeasure K) (f g : C(K,ℝ)) : L p (f + g) = L p f + L p g :=
    integral_add (hi p f) (hi p g)
  have hc (p : ProbabilityMeasure K) (a : ℝ) (f : C(K,ℝ)) :
      L p (algebraMap ℝ C(K,ℝ) a * f) = a * L p f := integral_const_mul _ _
  let Good (f : C(K,ℝ)) := ∀ i, Tendsto (fun n => L (ν n) (f * e i)) atTop (𝓝 (L μ (f * e i)))
  have hg1 : Good 1 := by
    intro i
    rw [one_mul]
    exact h i
  have hg0 : Good 0 := by
    intro i
    rw [zero_mul]
    simp only [L,ContinuousMap.zero_apply,integral_zero]
    exact tendsto_const_nhds
  have hga {f g : C(K,ℝ)} (hf : Good f) (hg : Good g) : Good (f+g) := by
    intro i
    simp only [add_mul,ha]
    exact (hf i).add (hg i)
  let A : Subalgebra ℝ C(K,ℝ) := {
    carrier := {f | ∀ g, Good g → Good (f*g)}
    zero_mem' := fun g _ => by rw [zero_mul]; exact hg0
    one_mem' := fun g hg => by rw [one_mul]; exact hg
    add_mem' := fun {f g} hf hg r hr => by rw [add_mul]; exact hga (hf r hr) (hg r hr)
    mul_mem' := fun {f g} hf hg r hr => by rw [mul_assoc]; exact hf _ (hg r hr)
    algebraMap_mem' := fun a g hg i => by
      simp only [mul_assoc,hc]
      exact tendsto_const_nhds.mul (hg i) }
  have hmem (i : I) : e i ∈ A := by
    intro g hg j
    obtain ⟨k,hk⟩ := hm i j
    rw [mul_comm (e i) g,mul_assoc,hk]
    exact hg k
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi'⟩ := hs x y hxy
    exact ⟨_,⟨e i,hmem i,rfl⟩,hi'⟩
  have hconv (g : A) : Tendsto (fun n => L (ν n) g.val) atTop (𝓝 (L μ g.val)) := by
    obtain ⟨i,hi'⟩ := h1
    have hgood : Good (g.val * 1) := g.property 1 hg1
    simpa only [hi',mul_one] using hgood i
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A hsep f f.continuous _ h3
  have hclose (p : ProbabilityMeasure K) :
      dist (L p g.val) (∫ x, f x ∂(p : Measure K)) ≤ ε/3 := by
    unfold L
    have hif : Integrable (fun x => f x) (p : Measure K) := hi p f.toContinuousMap
    rw [dist_eq_norm,← integral_sub (hi p g.val) hif]
    have he : (∫ _ : K, ε/3 ∂(p : Measure K)) = ε/3 := by simp
    exact (norm_integral_le_of_norm_le (integrable_const (ε/3))
      (ae_of_all _ fun x => (hg x).le)).trans he.le
  filter_upwards [Metric.tendsto_nhds.mp (hconv g) _ h3] with n hn
  refine lt_of_le_of_lt (dist_triangle _ (L (ν n) g.val) _) ?_
  have hleft := hclose (ν n)
  rw [dist_comm] at hleft
  have hr := dist_triangle (L (ν n) g.val) (L μ g.val) (∫ x, f x ∂(μ : Measure K))
  linarith [hclose μ]

#print axioms compact_determining

end Paper2.Period
