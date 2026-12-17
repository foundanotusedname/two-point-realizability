import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Diffuse projections of independent marks. Different windows may have
unrelated laws. The simultaneous event holds for all subsets of labels,
so selection by a random count or by thinning preserves both properties. -/
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Paper3.PoissonDiffuse
variable {ι E D T : Type*} [MeasurableSpace E] [MeasurableSpace D] [MeasurableSpace T]
variable (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

theorem marginal (i : ι) : (Measure.infinitePi μ).map (fun x => x i) = μ i := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have h := Measure.infinitePi_pi μ (s := {i}) (t := fun _ => s) (fun _ _ => hs)
  simpa [Set.pi, Set.preimage] using h

theorem independent :
    iIndepFun (fun i : ι => fun ω : ι → E => ω i) (Measure.infinitePi μ) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s t ht
  have eq : (⋂ i ∈ s, (fun x : ι → E => x i) ⁻¹' t i) = Set.pi (s : Set ι) t := by
    ext x
    simp [Set.mem_pi]
  rw [eq, Measure.infinitePi_pi _ ht]
  exact prod_congr rfl fun i hi => by
    rw [← Measure.map_apply (measurable_pi_apply i) (ht i hi), marginal]

theorem pair_law {i j : ι} (h : i ≠ j) :
    (Measure.infinitePi μ).map (fun ω => (ω i,ω j)) = (μ i).prod (μ j) := by
  have eq := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).mp ((independent μ).indepFun h)
  rw [marginal,marginal] at eq
  exact eq

/-- One diffuse marginal suffices to separate a pair of independent marks. -/
theorem ae_ne (f : E → D) (hf : Measurable f)
    (hd : MeasurableSet {p : D × D | p.1 = p.2})
    {i j : ι} (h : i ≠ j) (hn : NoAtoms ((μ j).map f)) :
    ∀ᵐ ω ∂Measure.infinitePi μ, f (ω i) ≠ f (ω j) := by
  let S := {p : E × E | f p.1 = f p.2}
  have hm : MeasurableSet S := ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd)) hd
  have hsingle (x : D) : MeasurableSet ({x} : Set D) := by
    have he : ({x} : Set D) = (fun y : D => (x,y)) ⁻¹' {p : D × D | p.1 = p.2} := by
      ext y
      simp [eq_comm]
    rw [he]
    exact (measurable_const.prodMk measurable_id) hd
  have hz : (μ i).prod (μ j) S = 0 := by
    rw [Measure.prod_apply hm]
    have hzero (a : E) : μ j (Prod.mk a ⁻¹' S) = 0 := by
      rw [show Prod.mk a ⁻¹' S = f ⁻¹' {f a} by ext b; simp [S,eq_comm],
        ← Measure.map_apply hf (hsingle _)]
      exact measure_singleton _
    simp [hzero]
  rw [← pair_law μ h,Measure.map_apply ((measurable_pi_apply i).prodMk
    (measurable_pi_apply j)) hm] at hz
  rw [ae_iff]
  simpa [S,Set.preimage] using hz

theorem ae_injective [Countable ι] (f : E → D) (hf : Measurable f)
    (hd : MeasurableSet {p : D × D | p.1 = p.2}) (hn : ∀ i, NoAtoms ((μ i).map f)) :
    ∀ᵐ ω ∂Measure.infinitePi μ, Function.Injective (fun i => f (ω i)) := by
  have hall : ∀ᵐ ω ∂Measure.infinitePi μ, ∀ i j : ι, f (ω i) = f (ω j) → i = j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact ae_of_all _ fun _ _ => h
    · exact (ae_ne μ f hf hd h (hn j)).mono fun _ hne he => False.elim (hne he)
  exact hall.mono fun _ h _ _ he => h _ _ he

theorem ae_two [Countable ι] (f : E → D) (g : E → T) (hf : Measurable f) (hg : Measurable g)
    (hd : MeasurableSet {p : D × D | p.1 = p.2}) (ht : MeasurableSet {p : T × T | p.1 = p.2})
    (hnf : ∀ i, NoAtoms ((μ i).map f)) (hng : ∀ i, NoAtoms ((μ i).map g)) :
    ∀ᵐ ω ∂Measure.infinitePi μ,
      Function.Injective (fun i => f (ω i)) ∧ Function.Injective (fun i => g (ω i)) :=
  (ae_injective μ f hf hd hnf).and (ae_injective μ g hg ht hng)

variable [Countable ι] (σ : ι → Measure D) (τ : ι → Measure T)
  [∀ i, IsProbabilityMeasure (σ i)] [∀ i, IsProbabilityMeasure (τ i)]
  [∀ i, NoAtoms (σ i)] [∀ i, NoAtoms (τ i)]

theorem product_marks (hd : MeasurableSet {p : D × D | p.1 = p.2})
    (ht : MeasurableSet {p : T × T | p.1 = p.2}) :
    ∀ᵐ ω ∂Measure.infinitePi (fun i => (σ i).prod (τ i)),
      Function.Injective (fun i => (ω i).1) ∧ Function.Injective (fun i => (ω i).2) := by
  apply ae_two _ Prod.fst Prod.snd measurable_fst measurable_snd hd ht
  · intro i
    rw [Measure.map_fst_prod,measure_univ,one_smul]
    infer_instance
  · intro i
    rw [Measure.map_snd_prod,measure_univ,one_smul]
    infer_instance

theorem selected_marks (hd : MeasurableSet {p : D × D | p.1 = p.2})
    (ht : MeasurableSet {p : T × T | p.1 = p.2}) :
    ∀ᵐ ω ∂Measure.infinitePi (fun i => (σ i).prod (τ i)), ∀ s : Set ι,
      Set.InjOn (fun i => (ω i).1) s ∧ Set.InjOn (fun i => (ω i).2) s := by
  filter_upwards [product_marks σ τ hd ht] with ω h s
  exact ⟨h.1.injOn,h.2.injOn⟩

theorem real_marks (ν κ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (κ i)]
    [∀ i, NoAtoms (ν i)] [∀ i, NoAtoms (κ i)] :
    ∀ᵐ ω ∂Measure.infinitePi (fun i => (ν i).prod (κ i)),
      Function.Injective (fun i => (ω i).1) ∧ Function.Injective (fun i => (ω i).2) :=
  product_marks ν κ (measurableSet_eq_fun measurable_fst measurable_snd)
    (measurableSet_eq_fun measurable_fst measurable_snd)

abbrev uniform : Measure ℝ := volume.restrict (Set.Ico 0 1)
local instance uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform,Real.volume_Ico]

theorem uniform_marks :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ × ℕ => uniform.prod uniform),
      Function.Injective (fun i => (ω i).1) ∧ Function.Injective (fun i => (ω i).2) :=
  real_marks (fun _ => uniform) (fun _ => uniform)

#print axioms marginal
#print axioms independent
#print axioms pair_law
#print axioms ae_ne
#print axioms ae_injective
#print axioms ae_two
#print axioms product_marks
#print axioms selected_marks
#print axioms real_marks
#print axioms uniform_prob
#print axioms uniform_marks
end Paper3.PoissonDiffuse
end
