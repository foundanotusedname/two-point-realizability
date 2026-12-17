import Pilot.Paper3Full.PoissonPair
import Mathlib.Probability.ProductMeasure

/-! A countable family of finite windows. A deletion preserves all other
windows, the order of all remaining labels, and repeated locations. -/
open MeasureTheory Paper3.PoissonSpatial Paper3.PoissonSample Paper3.PoissonInsertion
open scoped ENNReal NNReal
noncomputable section
namespace Paper3.PoissonSweep

abbrev Table (E : Type) := ℕ → Batch E
variable {E D W : Type} [MeasurableSpace E] [MeasurableSpace D] [MeasurableSpace W]

theorem size_meas : Measurable (fun x : Batch E => x.1) := by
  apply batch_meas
  intro n
  exact measurable_const

def readAt (x₀ : E) (n : ℕ) (x : Batch E) : Fin n → E :=
  fun i => if h : n = x.1 then x.2 (Fin.cast h i) else x₀

omit [MeasurableSpace E] in
theorem read_self (x₀ : E) (n : ℕ) (x : Fin n → E) : readAt x₀ n ⟨n,x⟩ = x := by
  funext j
  simp [readAt]

theorem read_meas (x₀ : E) (n : ℕ) : Measurable (readAt x₀ n) := by
  apply batch_meas
  intro m
  by_cases h : n = m
  · subst m
    simp_rw [read_self]
    exact measurable_id
  · have he (x : Fin m → E) : readAt x₀ n ⟨m,x⟩ = fun _ => x₀ := by
      funext j
      simp [readAt,h]
    simp_rw [he]
    exact measurable_const

theorem product_batch [Nonempty E] (f : W × Batch E → D)
    (hf : ∀ n, Measurable (fun p : W × (Fin n → E) => f (p.1,⟨n,p.2⟩))) : Measurable f := by
  let x₀ : E := Classical.choice inferInstance
  intro A hA
  let g (n : ℕ) (p : W × Batch E) := f (p.1,⟨n,readAt x₀ n p.2⟩)
  have hm (n : ℕ) : Measurable (g n) :=
    (hf n).comp (measurable_fst.prodMk ((read_meas x₀ n).comp measurable_snd))
  have he : f ⁻¹' A = ⋃ n : ℕ, {p : W × Batch E | p.2.1 = n} ∩ (g n ⁻¹' A) := by
    ext p
    rcases p with ⟨w,⟨n,x⟩⟩
    simp [g,read_self]
  rw [he]
  exact MeasurableSet.iUnion (fun n => ((size_meas.comp measurable_snd)
    (measurableSet_singleton n)).inter (hm n hA))

theorem change_meas (i : ℕ) : Measurable
    (fun p : Table E × Batch E => Function.update p.1 i p.2) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact measurable_snd
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

def visit (F : E → Table E → ℝ≥0∞) (i : ℕ) (ω : Table E) (z : Batch E) :=
  removeOne (fun n p => F p.1 (Function.update ω i ⟨n,p.2⟩)) z.1 z.2

def sweep (F : E → Table E → ℝ≥0∞) (ω : Table E) := ∑' i, visit F i ω (ω i)

theorem visit_meas [Nonempty E] {F : E → Table E → ℝ≥0∞} (hf : Measurable (Function.uncurry F))
    (i : ℕ) : Measurable (fun ω : Table E => visit F i ω (ω i)) := by
  have hm : Measurable (fun p : Table E × Batch E => visit F i p.1 p.2) := by
    apply product_batch
    intro n
    cases n with
    | zero => exact measurable_const
    | succ n =>
      change Measurable (fun p : Table E × (Fin (n+1) → E) =>
        ∑ j, F (p.2 j) (Function.update p.1 i (⟨n,rest j p.2⟩ : Batch E)))
      apply Finset.measurable_sum
      intro j _
      have hr : Measurable (rest (E:=E) j) :=
        measurable_pi_lambda _ (fun k => measurable_pi_apply (j.succAbove k))
      have ht : Measurable (fun p : Table E × (Fin (n+1) → E) =>
          Function.update p.1 i (⟨n,rest j p.2⟩ : Batch E)) :=
        (change_meas i).comp (measurable_fst.prodMk
          ((include_meas n).comp (hr.comp measurable_snd)))
      exact hf.comp (((measurable_pi_apply j).comp measurable_snd).prodMk ht)
  exact hm.comp (measurable_id.prodMk (measurable_pi_apply i))

theorem sweep_meas [Nonempty E] {F : E → Table E → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F)) : Measurable (sweep F) :=
  Measurable.ennreal_tsum (visit_meas hf)

omit [MeasurableSpace E] in
theorem visit_update (F : E → Table E → ℝ≥0∞) (i : ℕ) (ω : Table E) (z : Batch E) :
    visit F i (Function.update ω i z) ((Function.update ω i z) i) = visit F i ω z := by
  rw [Function.update_self]
  simp only [visit,Function.update_idem]

variable (μ : ℕ → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (r : ℕ → ℝ≥0)

abbrev windows (μ : ℕ → Measure E) (r : ℕ → ℝ≥0) := fun i => law (μ i) (r i)

abbrev joint := Measure.infinitePi (windows μ r)

theorem insert_window {F : E → Table E → ℝ≥0∞} (hf : Measurable (Function.uncurry F))
    (i : ℕ) (ω : Table E) :
    (∫⁻ z, visit F i ω z ∂windows μ r i) = (r i : ℝ≥0∞) *
      ∫⁻ a, ∫⁻ z, F a (Function.update ω i z) ∂windows μ r i ∂μ i := by
  let g : (n : ℕ) → E × (Fin n → E) → ℝ≥0∞ := fun n p =>
    F p.1 (Function.update ω i ⟨n,p.2⟩)
  have hg (n : ℕ) : Measurable (g n) := by
    have h : Measurable (fun p : E × (Fin n → E) => Function.update ω i (⟨n,p.2⟩ : Batch E)) :=
      (change_meas i).comp (measurable_const.prodMk ((include_meas n).comp measurable_snd))
    exact hf.comp (measurable_fst.prodMk h)
  exact ordered_insertion (μ i) (r i) g hg

#print axioms size_meas
#print axioms read_self
#print axioms read_meas
#print axioms product_batch
#print axioms change_meas
#print axioms visit_meas
#print axioms sweep_meas
#print axioms visit_update
#print axioms insert_window
end Paper3.PoissonSweep
end
