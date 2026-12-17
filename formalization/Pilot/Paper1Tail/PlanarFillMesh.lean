import Pilot.Paper1Tail.PlanarFillGeometry
import Pilot.Paper1Tail.PlanarFillAssemble

/-! From the four counts to the output on the bottom cells of the nested net. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1.Boxes Paper1.Closure
open Paper1Full.Conservation (shift)
open Paper1.Boxes.Mixed (realBit kernel)
open Paper1Tail.Kernel Paper1Tail.Planar.Lattice
open scoped Real
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 3000000
local instance meshSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance meshCellSpace : MeasurableSpace (Finset Site) := ⊤
variable {A Ω : Type} [MeasurableSpace A] [MeasurableSpace Ω]
  {ν : Measure A} [IsProbabilityMeasure ν] {γ : Measure Priorities} [IsProbabilityMeasure γ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {read : (Site → A) → Priorities × Ω}
  {M : Priorities → Ω → Site → ℝ} {φ ε Λ S B R : ℝ} {r : (Site → A) → ℕ}
local notation "oB" => bottomOwner B
local notation "cB" => bottomSites B

theorem mesh_assemble (hp : MeasurePreserving read (iid ν Site) (γ.prod μ))
    (hB : 100 ≤ B) (hφ : 0 < φ) (h₁ : φ < 1)
    (hg : ∀ᵐ g ∂γ, regular B g) (h₀ : 0 < γ {g | Planar.mesh point B g 1 0})
    (hshift : ∀ u b, (read (shift b u)).1 = translated b (read u).1)
    (hm : ∀ a, Measurable (fun z : Priorities × Ω => M z.1 z.2 a))
    (hm' : ∀ u b c, M (read u).1 (read u).2 (b+c) = M (read (shift b u)).1 (read (shift b u)).2 c)
    (he : 0 < ε) (ht : closedBall Planar.equilateral ε ⊆ {u | Planar.Good u})
    (hs : 0 < S) (hl : 0 ≤ Λ)
    (hf : ∀ᵐ g ∂γ, ∀ a, (cB g a).Nonempty → ∀ᵐ ω ∂μ, Feasible (cB g a).card (M g ω a))
    (hz : ∀ᵐ g ∂γ, ∀ a, (cB g a).Nonempty → (∫ ω, M g ω a - φ*(cB g a).card ∂μ) = 0)
    (hv : ∀ᵐ g ∂γ, ∀ a b, (cB g a).Nonempty → (cB g b).Nonempty →
      (∫ ω, (M g ω a - φ*(cB g a).card)*(M g ω b - φ*(cB g b).card) ∂μ) =
        countForm ε S Λ (cB g) a b)
    (hb : ∀ᵐ g ∂γ, ∀ᵐ ω ∂μ, |M g ω (oB g 0) - φ*(cB g (oB g 0)).card| ≤ R)
    (hR : R^2 < π/16*B^2 * (φ*(1-φ)))
    (hr : Measurable r)
    (hw : ∀ᵐ u ∂iid ν Site, oB (read u).1 0 ∈ box 2 (r u) ∧
      ∀ v, (∀ i ∈ box 2 (r u), u i = v i) → let a := oB (read u).1 0
        r u = r v ∧ a = oB (read v).1 0 ∧ cB (read u).1 a = cB (read v).1 a ∧
        M (read u).1 (read u).2 a = M (read v).1 (read v).2 a) :
    let Y := process read oB cB M 0
    let K := averaged γ ε S Λ φ oB cB
    Readable (iid (source ν) Site) Y ∧ (∫ w, realBit Y w ∂iid (source ν) Site) = φ ∧
    kernel (source ν) Y φ = K ∧ FinitaryCovariance φ K ∧ K 0 = φ*(1-φ) ∧
    (Function.support K).Finite ∧ HasSum K 0 ∧
    (∀ y, 2*S+8*B < ‖point y‖ → K y = 0) ∧ (∀ y, y ≠ 0 → K y ≤ 0) ∧
    (∀ y, ‖point y‖ = 1 → K y < 0) ∧
    (∀ᵐ w ∂iid (source ν) Site, ∀ w', (∀ i ∈ box 2 (r (Prod.fst ∘ w)), w i = w' i) →
      r (Prod.fst ∘ w) = r (Prod.fst ∘ w') ∧ Y w = Y w') ∧
    (∀ s : ℝ, (iid (source ν) Site).real {w | s < (r (Prod.fst ∘ w) : ℝ)} =
      (iid ν Site).real {u | s < (r u : ℝ)}) := by
  have hvar : ∀ᵐ g ∂γ, R^2 < (cB g (oB g 0)).card * (φ*(1-φ)) := by
    filter_upwards [hg] with g h
    have hh : (cB g (oB g 0)).Nonempty := ⟨0,(bottom_partition hB g 0 _).mpr rfl⟩
    exact hR.trans_le (mul_le_mul_of_nonneg_right (bottom_size hB h _ hh)
      (mul_nonneg hφ.le (sub_nonneg.mpr h₁.le)))
  have hu (y : Site) (hy : ‖point y‖ = 1) : 0 < γ {g | oB g 0 = oB g y} := by
    refine lt_of_lt_of_le h₀ (measure_mono_ae ?_)
    filter_upwards [hg] with g h h0
    exact bottom_unit hB h h0 y hy
  refine assemble (M:=M) (owner:=oB) (cell:=cB) hp (bottom_owner_meas B) (bottom_sites_meas B)
    hm ?_ ?_ hm' (ae_of_all _ (bottom_partition hB)) ?_ ?_ he ht hs hl hf hz hv hb hvar hu hr hw
  · intro u b x
    rw [hshift]
    exact bottom_owner_shift B _ b x
  · intro u b a
    rw [hshift]
    exact bottom_sites_shift hB _ b a
  · exact hg.mono fun _ h => bottom_diameter hB h
  · exact hg.mono fun _ h => bottom_two hB h 0

#print axioms mesh_assemble
end Paper1Tail.PlanarFill
end
