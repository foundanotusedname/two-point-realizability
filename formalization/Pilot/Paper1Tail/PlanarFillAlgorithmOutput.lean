import Pilot.Paper1Tail.PlanarReadAlgorithm
import Pilot.Paper1Tail.PlanarFillAlgorithmShift
import Pilot.Paper1Tail.PlanarFillAlgorithmMeas
import Pilot.Paper1Tail.PlanarFillRadius
import Pilot.Paper1Tail.PlanarFillMesh
import Pilot.Paper1Tail.PlanarLatticeStationary

/-! The planar process on one iid field, with a measurable integer
reading radius. Only count-level input remains in this assembly. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1.Boxes Paper1.Closure
open Paper1Full.Conservation (shift)
open Paper1.Boxes.Mixed (realBit kernel)
open Paper1Tail.Kernel Paper1Tail.Planar.Lattice Paper1Phase.FluxReal
open Paper1Tail.Planar (rows)
open scoped Real
noncomputable section
namespace Paper1Tail.PlanarFill
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local instance finalSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
abbrev Extras := Algorithm.Marks × Algorithm.Aux

def count (B J ε φ Λ : ℝ) (k : ℕ) (g : Priorities) (w : Extras) :=
  Algorithm.total B J ε φ Λ g w.1 k w.2

def outputAt (B J ε φ Λ : ℝ) (k : ℕ) :=
  process decode (bottomOwner B) (bottomSites B) (count B J ε φ Λ k)

def outputRadius (A B : ℝ) (w : Input 2 Stream) := radius A B (Prod.fst ∘ w)

variable {A B J ε φ Λ R : ℝ} {k : ℕ}
local notation "massAt" => count B J ε φ Λ k
local notation "oB" => bottomOwner B
local notation "cB" => bottomSites B
local notation "γ" => rows Site
local notation "ν" => source streamLaw

theorem algorithm_shift (hB : 100 ≤ B) (u : Inputs) (b c : Site) :
    massAt (decode u).1 (decode u).2 (b+c) = massAt (decode (shift b u)).1 (decode (shift b u)).2 c :=
  Algorithm.total_shift J ε φ Λ (decode u).1 (decode u).2.1 (decode u).2.2 hB b k c

theorem outputRadius_meas (A B : ℝ) : Measurable (outputRadius A B) :=
  (radius_meas A B).comp (forget streamLaw 2).measurable

theorem outputRadius_bound (hA : 1 ≤ A) (hB : 100 ≤ B) {s : ℝ} (hs : 0 ≤ s) :
    (iid ν Site).real {w | s < (outputRadius A B w : ℝ)} ≤ tailCost A B / (1+s)^2 :=
  (radius_tail streamLaw (radius_meas A B) s).trans_le (radius_bound hA hB hs)

theorem count_window (hA : Algorithm.enlargement J ≤ A) (hJ : 0 < J) (hB : 100 ≤ B) :
    ∀ᵐ u ∂iid streamLaw Site, ∀ v, (∀ i ∈ box 2 (radius A B u), u i = v i) →
      let a := oB (decode u).1 0
      massAt (decode u).1 (decode u).2 a = massAt (decode v).1 (decode v).2 a := by
  have h₁ : ∀ᵐ u ∂iid streamLaw Site, regular B (decode u).1 :=
    decode_law.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (regular_ae hB))
  have h₂ := head_law.quasiMeasurePreserving.ae (readGood_ae (Algorithm.enlargement_min hJ hA) hB)
  filter_upwards [h₁,h₂] with u hu hw
  intro v hv
  exact Algorithm.total_fixed (r:=(decode u).1) (r':=(decode v).1)
    (w:=(decode u).2.1) (w':=(decode v).2.1) (v:=(decode u).2.2) (v':=(decode v).2.2)
    hB hJ hA hu hw (decode_local hv) k ε φ Λ

theorem algorithm_output (ha : Algorithm.enlargement J ≤ A) (hJ : 0 < J) (hB : 100 ≤ B) (hφ : 0 < φ) (h₁ : φ < 1)
    (he : 0 < ε) (ht : closedBall Planar.equilateral ε ⊆ {u | Planar.Good u})
    (hl : 0 ≤ Λ)
    (hf : ∀ᵐ g ∂γ, ∀ a, (cB g a).Nonempty → ∀ᵐ ω ∂extraLaw, Feasible (cB g a).card (massAt g ω a))
    (hz : ∀ᵐ g ∂γ, ∀ a, (cB g a).Nonempty → (∫ ω, massAt g ω a - φ*(cB g a).card ∂extraLaw) = 0)
    (hv : ∀ᵐ g ∂γ, ∀ a b, (cB g a).Nonempty → (cB g b).Nonempty →
      (∫ ω, (massAt g ω a - φ*(cB g a).card)*(massAt g ω b - φ*(cB g b).card) ∂extraLaw) =
        countForm ε (J*B) Λ (cB g) a b)
    (hb : ∀ᵐ g ∂γ, ∀ᵐ ω ∂extraLaw, |massAt g ω (oB g 0) - φ*(cB g (oB g 0)).card| ≤ R)
    (hR : R^2 < π/16*B^2 * (φ*(1-φ))) :
    let Y := outputAt B J ε φ Λ k 0
    let K := averaged γ ε (J*B) Λ φ oB cB
    Readable (iid ν Site) Y ∧ (∫ w, realBit Y w ∂iid ν Site) = φ ∧
    kernel ν Y φ = K ∧ FinitaryCovariance φ K ∧ K 0 = φ*(1-φ) ∧
    (Function.support K).Finite ∧ HasSum K 0 ∧
    (∀ y, 2*(J*B)+8*B < ‖point y‖ → K y = 0) ∧ (∀ y, y ≠ 0 → K y ≤ 0) ∧
    (∀ y, ‖point y‖ = 1 → K y < 0) ∧ Measurable (outputRadius A B) ∧
    (∀ᵐ w ∂iid ν Site, ∀ w', (∀ i ∈ box 2 (outputRadius A B w), w i = w' i) →
      outputRadius A B w = outputRadius A B w' ∧ Y w = Y w') ∧
    (∀ s : ℝ, 0 ≤ s → (iid ν Site).real {w | s < (outputRadius A B w : ℝ)} ≤
      tailCost A B / (1+s)^2) := by
  have hA := Algorithm.enlargement_min hJ ha
  have hs : 0 < J*B := mul_pos hJ (by linarith)
  have hw := count_window (k:=k) (φ:=φ) (ε:=ε) (Λ:=Λ) ha hJ hB
  have hlc : ∀ᵐ u ∂iid streamLaw Site, oB (decode u).1 0 ∈ box 2 (radius A B u) ∧
      ∀ v, (∀ i ∈ box 2 (radius A B u), u i = v i) → let a := oB (decode u).1 0
        radius A B u = radius A B v ∧ a = oB (decode v).1 0 ∧ cB (decode u).1 a = cB (decode v).1 a ∧
        massAt (decode u).1 (decode u).2 a = massAt (decode v).1 (decode v).2 a := by
    filter_upwards [radius_window hA hB,hw] with u hu hw'
    refine ⟨hu.1,fun v h => ?_⟩
    obtain ⟨h₀,h₂,h₃⟩ := hu.2 v h
    exact ⟨h₀,h₂,h₃,hw' v h⟩
  obtain ⟨hr,hm,hk,hf',hd,hfin,hzero,hout,hneg,hunit,hwin,_⟩ := mesh_assemble (M:=massAt)
    decode_law hB hφ h₁ (regular_ae hB) (origin_center hB) decode_shift
    (Algorithm.total_meas B J ε φ Λ k) (algorithm_shift hB) he ht hs hl hf hz hv hb hR
    (radius_meas A B) hlc
  exact ⟨hr,hm,hk,hf',hd,hfin,hzero,hout,hneg,hunit,outputRadius_meas A B,hwin,
    fun _ h => outputRadius_bound (by linarith : 1 ≤ A) hB h⟩

#print axioms algorithm_shift
#print axioms outputRadius_meas
#print axioms outputRadius_bound
#print axioms count_window
#print axioms algorithm_output
end Paper1Tail.PlanarFill
end
