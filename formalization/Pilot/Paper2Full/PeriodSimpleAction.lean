import Pilot.Paper2Full.PeriodSimpleSpace

/-! Stationarity and ergodicity on the exact sample space of simple point fields. -/
open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2500000
variable {d : ℕ} {B : Measure (SimpleSpace d)} {P : Measure (Measure (Space d))}

theorem simpleShift_preserving (hb : B.map Subtype.val = P)
    (hp : ∀ w : Space d, P.map (fun ξ => ξ.map (fun y => w+y)) = P)
    (x : Fin d → ℝ) : MeasurePreserving (simpleShift x) B B := by
  have hm : Measurable (simpleShift x) := (simpleShift_measurable d).comp
    (measurable_const.prodMk measurable_id)
  refine ⟨hm,simple_space_law_injective ?_⟩
  let w := -(EuclideanSpace.equiv (Fin d) ℝ).symm x
  let R (ξ : Measure (Space d)) := ξ.map (fun y => w+y)
  have hr : Measurable R := Measure.measurable_map _ (measurable_const.add measurable_id)
  rw [Measure.map_map measurable_subtype_coe hm]
  change B.map (R ∘ Subtype.val) = B.map Subtype.val
  rw [← Measure.map_map hr measurable_subtype_coe,hb]
  exact hp w

theorem simpleShift_ergodic (hb : B.map Subtype.val = P)
    (he : ∀ C : Set (Measure (Space d)), MeasurableSet C →
      (∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' C =ᵐ[P] C) →
      P C = 0 ∨ P Cᶜ = 0)
    (A : Set (SimpleSpace d)) (ha : MeasurableSet A)
    (hi : ∀ x, simpleShift x ⁻¹' A =ᵐ[B] A) : B A = 0 ∨ B Aᶜ = 0 := by
  obtain ⟨C,hc,rfl⟩ := ha
  have hraw (w : Space d) : (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' C =ᵐ[P] C := by
    let R (ξ : Measure (Space d)) := ξ.map (fun y => w+y)
    have hr : Measurable R := Measure.measurable_map _ (measurable_const.add measurable_id)
    have hm : MeasurableSet {ξ | (R ⁻¹' C) ξ = C ξ} := by
      have heq : {ξ | (R ⁻¹' C) ξ = C ξ} = ((R ⁻¹' C) ∩ C) ∪ ((R ⁻¹' C)ᶜ ∩ Cᶜ) := by
        ext ξ
        change ((R ξ ∈ C) = (ξ ∈ C)) ↔ (R ξ ∈ C ∧ ξ ∈ C) ∨ (R ξ ∉ C ∧ ξ ∉ C)
        rw [eq_iff_iff]
        tauto
      rw [heq]
      exact ((hr hc).inter hc).union ((hr hc).compl.inter hc.compl)
    rw [← hb]
    apply (ae_map_iff measurable_subtype_coe.aemeasurable hm).mpr
    let e := EuclideanSpace.equiv (Fin d) ℝ
    have hw : -e.symm (e (-w)) = w := by rw [e.symm_apply_apply,neg_neg]
    have H := hi (e (-w))
    change (fun u : SimpleSpace d => u.val.map (fun y => -e.symm (e (-w)) + y)) ⁻¹' C =ᵐ[B]
      Subtype.val ⁻¹' C at H
    rw [hw] at H
    exact H
  have h := he C hc hraw
  rw [← hb,Measure.map_apply measurable_subtype_coe hc,
    Measure.map_apply measurable_subtype_coe hc.compl,preimage_compl] at h
  exact h

#print axioms simpleShift_preserving
#print axioms simpleShift_ergodic
end Paper2.Period
