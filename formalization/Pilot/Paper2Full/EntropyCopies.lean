import Pilot.Paper2Full.WindowEntropy
import Pilot.Paper2Full.EntropyPacking

/-! Translate a small window of the observation back to the origin. -/
open MeasureTheory InformationTheory ProbabilityTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 500000
variable {d : ℕ} {Ω Ψ I : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {P : Measure Ω} {Q : Measure Ψ} {Z : Ω → Measure (Space d)} {Y : Ψ → Measure (Space d)}
variable {ρ α : ℝ} {k g : Space d → ℝ} {D A : Set (Space d)}

def copy (D : Set (Space d)) (v : Space d) (μ : Measure (Space d)) :=
  (μ.map (fun u => v+u)).restrict D

theorem copy_meas (hd : MeasurableSet D) (v : Space d) : Measurable (copy D v) :=
  marginal_meas (Measure.measurable_map _ (measurable_const.add measurable_id)) hd

theorem copy_eq (hd : MeasurableSet D) {v : Space d}
    (hs : (fun u => v+u) ⁻¹' D ⊆ A) (μ : Measure (Space d)) :
    copy D v (μ.restrict A) = copy D v μ := by
  let F := fun u => v+u
  have hf : Measurable F := measurable_const.add measurable_id
  ext E he
  rw [copy,copy,Measure.restrict_apply he,Measure.restrict_apply he,
    Measure.map_apply hf (he.inter hd),Measure.map_apply hf (he.inter hd),
    Measure.restrict_apply (hf (he.inter hd))]
  exact congrArg μ (inter_eq_left.mpr ((preimage_mono inter_subset_right).trans hs))

theorem copy_law (h : IsPair P Z ρ g) (hd : MeasurableSet D) (ha : MeasurableSet A)
    {v : Space d} (hs : (fun u => v+u) ⁻¹' D ⊆ A) :
    (marginal P Z A).map (copy D v) = marginal P Z D := by
  let restrictD := fun μ : Measure (Space d) => μ.restrict D
  let shift := fun μ : Measure (Space d) => μ.map (fun u => v+u)
  have hm : Measurable restrictD := marginal_meas measurable_id hd
  have hv : Measurable shift := Measure.measurable_map _ (measurable_const.add measurable_id)
  unfold marginal
  rw [Measure.map_map (copy_meas hd v) (marginal_meas h.measurable ha)]
  calc
    _ = P.map (fun z => copy D v (Z z)) := congrArg P.map (funext fun z => copy_eq hd hs (Z z))
    _ = (P.map (fun z => shift (Z z))).map restrictD := (Measure.map_map hm (hv.comp h.measurable)).symm
    _ = (P.map Z).map restrictD := congrArg (fun μ => μ.map restrictD) (h.stationary v)
    _ = _ := Measure.map_map hm h.measurable

theorem window_packing [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hm : (∫ x, k x) = 1) (hD : D ∈ 𝓝 (0 : Space d)) (hd : MeasurableSet D)
    (h : IsPair P Z ρ (fun x => 1+α*targetKernel k x)) (j : IsPair Q Y ρ (fun _ => 1)) :
    ∃ a : ℝ, 0 < a ∧ ∀ (A : Set (Space d)) (S : Finset I) (v : I → Space d),
      MeasurableSet A → (∀ i ∈ S, (fun u => v i+u) ⁻¹' D ⊆ A) →
      iIndepFun (fun i => copy D (v i)) (marginal Q Y A) →
      ENNReal.ofReal (S.card*a) ≤ klDiv (marginal P Z A) (marginal Q Y A) := by
  haveI : IsProbabilityMeasure (marginal P Z D) := isProbabilityMeasure_map
    (marginal_meas h.measurable hd).aemeasurable
  haveI : IsProbabilityMeasure (marginal Q Y D) := isProbabilityMeasure_map
    (marginal_meas j.measurable hd).aemeasurable
  have hh := marginal_positive hr ha hs hc hm hD hd h j
  have hn : marginal P Z D ≠ marginal Q Y D := fun he => hh.ne' (klDiv_eq_zero_iff.mpr he)
  obtain ⟨a,hp,ht⟩ := packing_cost (X:=Measure (Space d)) (I:=I) hn
  refine ⟨a,hp,?_⟩
  intro A S v hmA hv hi
  haveI : IsProbabilityMeasure (marginal P Z A) := isProbabilityMeasure_map
    (marginal_meas h.measurable hmA).aemeasurable
  haveI : IsProbabilityMeasure (marginal Q Y A) := isProbabilityMeasure_map
    (marginal_meas j.measurable hmA).aemeasurable
  exact ht _ _ S (fun i => copy D (v i)) (fun i => copy_meas hd (v i)) hi
    (fun i hi => copy_law h hd hmA (hv i hi)) (fun i hi => copy_law j hd hmA (hv i hi))

#print axioms copy
#print axioms copy_meas
#print axioms copy_eq
#print axioms copy_law
#print axioms window_packing
end Paper2.Rare
end
