import Pilot.Paper3Full.PoissonFunctional
import Pilot.Paper3Full.PoissonMeasure
import Pilot.Paper3Full.PoissonSlotSum

/-! Void probabilities and closed supports for Poisson proposal tables. -/
open MeasureTheory Set Paper3.PoissonSample Paper3.PoissonSweep Paper3.PoissonSimple
  Paper3.PoissonSlotSum
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonVoid
variable {E : Type}

def avoid (A : Set E) : Set (Table E) := {ω | ∀ s : Slot ω, point ω s ∉ A}

theorem avoid_iff {A : Set E} {ω : Table E} :
    ω ∈ avoid A ↔ Disjoint (Set.range (point ω)) A := by
  rw [Set.disjoint_left]
  constructor
  · rintro h _ ⟨s,rfl⟩ hs
    exact h s hs
  · exact fun h s hs => h ⟨s,rfl⟩ hs

theorem product_avoid (A : Set E) (ω : Table E) :
    tableProduct (Aᶜ.indicator (fun _ => (1:ℝ))) ω = (avoid A).indicator (fun _ => (1:ℝ)) ω := by
  classical
  let f := Aᶜ.indicator (fun _ => (1:ℝ))
  by_cases h : ω ∈ avoid A
  · rw [indicator_of_mem h]
    have h1 (n : ℕ) : partialProduct f n ω = 1 := by
      apply Finset.prod_eq_one
      intro i _
      apply Finset.prod_eq_one
      intro j _
      exact indicator_of_mem (show point ω ⟨i,j⟩ ∈ Aᶜ from h ⟨i,j⟩) _
    change (⨅ n : ℕ, partialProduct f n ω) = 1
    simp only [h1,ciInf_const]
  · rw [indicator_of_not_mem h]
    change ¬ ∀ s : Slot ω, point ω s ∉ A at h
    push_neg at h
    obtain ⟨⟨i,j⟩,hij⟩ := h
    have hb (x : E) : f x ∈ Icc (0:ℝ) 1 := by
      by_cases hx : x ∈ A <;> simp [f,hx]
    have h0 : partialProduct f (i+1) ω = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self i))
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact indicator_of_not_mem (show point ω ⟨i,j⟩ ∉ Aᶜ from fun h => h hij) _
    change (⨅ n : ℕ, partialProduct f n ω) = 0
    have hlo : ∀ n : ℕ, 0 ≤ partialProduct f n ω := fun n => (partialProduct_mem hb n ω).1
    have hlow : BddBelow (Set.range (fun n => partialProduct f n ω)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨n,rfl⟩
      exact hlo n
    exact le_antisymm ((ciInf_le hlow (i+1)).trans_eq h0)
      (le_ciInf hlo)

variable [MeasurableSpace E]

theorem avoid_meas {A : Set E} (hA : MeasurableSet A) : MeasurableSet (avoid A) := by
  classical
  have hm := tableProduct_meas (show Measurable (Aᶜ.indicator (fun _ => (1:ℝ))) from
    measurable_const.indicator hA.compl)
  have he : avoid A = tableProduct (Aᶜ.indicator (fun _ => (1:ℝ))) ⁻¹' {(1:ℝ)} := by
    ext ω
    by_cases h : ω ∈ avoid A <;> simp [product_avoid,h]
  rw [he]
  exact hm (measurableSet_singleton _)

theorem avoid_count {A : Set E} (hA : MeasurableSet A) (ω : Table E) :
    ω ∈ avoid A ↔ counting ω A = 0 := by
  classical
  rw [counting_apply _ hA,sweep_eq_tsum,ENNReal.tsum_eq_zero]
  change (∀ s : Slot ω, point ω s ∉ A) ↔ _
  apply forall_congr'
  intro s
  by_cases h : point ω s ∈ A <;> simp [h]

variable [Nonempty E]

theorem avoid_real (ν : Measure E) [SigmaFinite ν] {A : Set E} (hA : MeasurableSet A)
    (hfin : ν A < ∞) : (processLaw ν).real (avoid A) = Real.exp (-ν.real A) := by
  classical
  let f := Aᶜ.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hA.compl
  have hb (x : E) : f x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ A <;> simp [f,hx]
  have hd : (fun x => 1 - f x) = A.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [f,hx]
  have hi : Integrable (fun x => 1 - f x) ν := by
    rw [hd,integrable_indicator_iff hA]
    exact integrableOn_const.mpr (Or.inr hfin)
  have h := product_functional ν hf hb hi
  have hprod : tableProduct f = (avoid A).indicator (fun _ => (1:ℝ)) :=
    funext (product_avoid A)
  rw [hprod,hd, integral_indicator (avoid_meas hA),integral_indicator hA,
    setIntegral_const,setIntegral_const] at h
  simpa only [smul_eq_mul,mul_one] using h

theorem avoid_prob (ν : Measure E) [SigmaFinite ν] {A : Set E} (hA : MeasurableSet A)
    (hfin : ν A < ∞) : processLaw ν (avoid A) = ENNReal.ofReal (Real.exp (-ν.real A)) := by
  rw [← avoid_real ν hA hfin,ofReal_measureReal]

omit [Nonempty E] in
theorem finite_points {A : Set E} (hA : MeasurableSet A) (ω : Table E)
    (hfin : counting ω A < ∞) : (Set.range (point ω) ∩ A).Finite := by
  rw [counting_apply _ hA,sweep_eq_tsum] at hfin
  have hf := ENNReal.finite_const_le_of_tsum_ne_top hfin.ne (one_ne_zero : (1:ℝ≥0∞) ≠ 0)
  apply (hf.image (point ω)).subset
  rintro x ⟨⟨s,rfl⟩,hs⟩
  refine ⟨s,?_,rfl⟩
  simp [hs]

variable [MetricSpace E] [BorelSpace E]

omit [Nonempty E] in
theorem closed_range (ω : Table E) (hω : ∀ A : Set E, Bornology.IsBounded A → counting ω A < ∞) :
    IsClosed (Set.range (point ω)) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hf := finite_points Metric.isOpen_ball.measurableSet ω
    (hω (Metric.ball x 1) Metric.isBounded_ball)
  have hx' : x ∈ closure (Set.range (point ω) ∩ Metric.ball x 1) := by
    rw [mem_closure_iff]
    intro U hU hxu
    obtain ⟨y,⟨hy,hyb⟩,hyr⟩ := mem_closure_iff.mp hx (U ∩ Metric.ball x 1)
      (hU.inter Metric.isOpen_ball) ⟨hxu,Metric.mem_ball_self zero_lt_one⟩
    exact ⟨y,hy,hyr,hyb⟩
  rw [hf.isClosed.closure_eq] at hx'
  exact hx'.1

theorem ae_closed_range [ProperSpace E] (ν : Measure E) [SigmaFinite ν] [IsLocallyFiniteMeasure ν] :
    ∀ᵐ ω ∂processLaw ν, IsClosed (Set.range (point ω)) := by
  filter_upwards [bounded_counts ν (Classical.arbitrary E)] with ω hω
  exact closed_range ω hω

#print axioms avoid_iff
#print axioms product_avoid
#print axioms avoid_meas
#print axioms avoid_count
#print axioms avoid_real
#print axioms avoid_prob
#print axioms finite_points
#print axioms closed_range
#print axioms ae_closed_range
end Paper3.PoissonVoid
end
