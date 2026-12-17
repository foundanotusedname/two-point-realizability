import Pilot.Paper1Closure.Reverse
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.Filter.Cofinite

/-! Strong mixing here is convergence of joint probabilities for every
pair of measurable events, as the lattice displacement escapes finite sets. -/
open MeasureTheory Filter Topology Set Function Paper1Full.Resampling Paper1Full.Conservation
open Paper1.Boxes Paper1.Closure
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1050000
variable {d : ℕ} {B : Type} [MeasurableSpace B] {μ : Measure (Grid d → B)}

def Decorrelates (μ : Measure (Grid d → B)) (A E : Set (Grid d → B)) : Prop :=
  Tendsto (fun z : Grid d => μ.real (A ∩ (shift z ⁻¹' E))) cofinite (𝓝 (μ.real A * μ.real E))

def Mixing (μ : Measure (Grid d → B)) : Prop :=
  ∀ A E, MeasurableSet A → MeasurableSet E → Decorrelates μ A E

def MixingCovariance (φ : ℝ) (C : Grid d → ℝ) : Prop :=
  ∃ μ, BinaryLaw φ C μ ∧ Mixing μ

theorem decorrelates_swap (hs : ∀ z, MeasurePreserving (shift z) μ μ)
    {A E : Set (Grid d → B)} (ha : MeasurableSet A) (he : MeasurableSet E)
    (h : Decorrelates μ A E) : Decorrelates μ E A := by
  have ht : Tendsto (fun z : Grid d => -z) cofinite cofinite := neg_injective.tendsto_cofinite
  have heq (z : Grid d) : μ.real (E ∩ (shift z ⁻¹' A)) = μ.real (A ∩ (shift (-z) ⁻¹' E)) := by
    rw [← (hs z).measureReal_preimage (ha.inter (he.preimage (hs (-z)).measurable)).nullMeasurableSet]
    have hi : shift (-z) ∘ shift z = (id : (Grid d → B) → _) := by
      funext x j; simp [shift,← add_assoc]
    rw [preimage_inter,← preimage_comp,hi,preimage_id,inter_comm]
  unfold Decorrelates at *
  simp_rw [heq]
  rw [mul_comm (μ.real E)]
  exact h.comp ht

theorem real_disjoint_union {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {s : ℕ → Set Ω} (hd : Pairwise (Disjoint on s)) (hm : ∀ j, MeasurableSet (s j)) :
    ν.real (⋃ j, s j) = ∑' j, ν.real (s j) := by
  simp only [measureReal_def,measure_iUnion hd hm,ENNReal.tsum_toReal_eq (fun j => measure_ne_top ν (s j))]

theorem decorrelates_all [IsProbabilityMeasure μ] (hs : ∀ z, MeasurePreserving (shift z) μ μ)
    {A : Set (Grid d → B)} (ha : MeasurableSet A)
    (hc : ∀ E ∈ measurableCylinders (fun _ : Grid d => B), Decorrelates μ A E) :
    ∀ E, MeasurableSet E → Decorrelates μ A E := by
  intro E he
  refine MeasurableSpace.induction_on_inter (C := fun s _ => Decorrelates μ A s)
    (generateFrom_measurableCylinders (α := fun _ : Grid d => B)).symm
    isPiSystem_measurableCylinders ?_ hc ?_ ?_ E he
  · simp [Decorrelates]
    exact tendsto_const_nhds
  · intro s hm ih
    have hd (z : Grid d) : μ.real (A ∩ (shift z ⁻¹' sᶜ)) = μ.real A - μ.real (A ∩ (shift z ⁻¹' s)) := by
      rw [preimage_compl,← diff_eq,eq_sub_iff_add_eq]
      exact measureReal_diff_add_inter (hm.preimage (hs z).measurable)
    unfold Decorrelates at *
    simp_rw [hd]
    rw [measureReal_compl hm,show μ.real univ = 1 by simp [measureReal_def],mul_sub,mul_one]
    exact tendsto_const_nhds.sub ih
  · intro s hd hm ih
    let F (z : Grid d) (j : ℕ) := A ∩ (shift z ⁻¹' s j)
    have hf (z : Grid d) (j) : MeasurableSet (F z j) := ha.inter ((hm j).preimage (hs z).measurable)
    have hdis (z : Grid d) : Pairwise (Disjoint on F z) := by
      intro a b hab
      exact ((hd hab).preimage _).mono inter_subset_right inter_subset_right
    have hf' (z : Grid d) : μ.real (A ∩ (shift z ⁻¹' ⋃ j, s j)) = ∑' j, μ.real (F z j) := by
      rw [preimage_iUnion,inter_iUnion]
      exact real_disjoint_union (hdis z) (hf z)
    unfold Decorrelates
    simp_rw [hf']
    rw [real_disjoint_union hd hm,← tsum_mul_left]
    apply tendsto_tsum_of_dominated_convergence (summable_measure_toReal (μ:=μ) hm hd) ih
    exact Eventually.of_forall fun z j => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono inter_subset_right).trans_eq ((hs z).measureReal_preimage (hm j).nullMeasurableSet)

#print axioms decorrelates_swap
#print axioms real_disjoint_union
#print axioms decorrelates_all
end Paper1.RankPhase
end
