import Pilot.Paper1Tail.PlanarFillFactor
import Pilot.Paper1Tail.PlanarFillAverage
import Pilot.Paper1Boxes.Proposition

/-! Assembly for arbitrary iid input marks. The only moment hypotheses
are on the integer counts. The covariance, support, signs and unchanged
reading radius refer to the same binary output. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1.Boxes Paper1.Closure
open Paper1Full.Conservation (shift)
open Paper1.Closure.Tiling (tr)
open Paper1.Boxes.Mixed (realBit kernel)
open Paper1Tail.Kernel Paper1Tail.Planar.Lattice
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 2800000
local instance assSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance assCellSpace : MeasurableSpace (Finset Site) := ⊤
variable {A G Ω : Type} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Ω]
  {ν : Measure A} [IsProbabilityMeasure ν] {γ : Measure G} [IsProbabilityMeasure γ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {read : (Site → A) → G × Ω}
  {owner : G → Site → Site} {cell : G → Site → Finset Site}
  {M : G → Ω → Site → ℝ} {φ ε Λ S B R : ℝ} {r : (Site → A) → ℕ}

theorem assemble (hp : MeasurePreserving read (iid ν Site) (γ.prod μ))
    (ho : ∀ x, Measurable (fun g => owner g x)) (ha : ∀ a, Measurable (fun g => cell g a))
    (hm : ∀ a, Measurable (fun z : G × Ω => M z.1 z.2 a))
    (ho' : ∀ u b x, owner (read u).1 (b+x) = b + owner (read (shift b u)).1 x)
    (ha' : ∀ u b c, cell (read u).1 (b+c) = tr b (cell (read (shift b u)).1 c))
    (hm' : ∀ u b c, M (read u).1 (read u).2 (b+c) = M (read (shift b u)).1 (read (shift b u)).2 c)
    (hc : ∀ᵐ g ∂γ, ∀ u b, u ∈ cell g b ↔ owner g u = b)
    (hd : ∀ᵐ g ∂γ, ∀ a, ∀ u ∈ region (cell g a), ∀ v ∈ region (cell g a), dist u v ≤ 4*B)
    (hn : ∀ᵐ g ∂γ, 2 ≤ (cell g (owner g 0)).card)
    (he : 0 < ε) (ht : closedBall Planar.equilateral ε ⊆ {u | Planar.Good u})
    (hs : 0 < S) (hl : 0 ≤ Λ)
    (hf : ∀ᵐ g ∂γ, ∀ a, (cell g a).Nonempty → ∀ᵐ ω ∂μ, Feasible (cell g a).card (M g ω a))
    (hz : ∀ᵐ g ∂γ, ∀ a, (cell g a).Nonempty → (∫ ω, M g ω a - φ*(cell g a).card ∂μ) = 0)
    (hv : ∀ᵐ g ∂γ, ∀ a b, (cell g a).Nonempty → (cell g b).Nonempty →
      (∫ ω, (M g ω a - φ*(cell g a).card)*(M g ω b - φ*(cell g b).card) ∂μ) =
        countForm ε S Λ (cell g) a b)
    (hb : ∀ᵐ g ∂γ, ∀ᵐ ω ∂μ, |M g ω (owner g 0) - φ*(cell g (owner g 0)).card| ≤ R)
    (hR : ∀ᵐ g ∂γ, R^2 < (cell g (owner g 0)).card * (φ*(1-φ)))
    (hu : ∀ y, ‖point y‖ = 1 → 0 < γ {g | owner g 0 = owner g y})
    (hr : Measurable r)
    (hw : ∀ᵐ u ∂iid ν Site, owner (read u).1 0 ∈ box 2 (r u) ∧
      ∀ v, (∀ i ∈ box 2 (r u), u i = v i) → let a := owner (read u).1 0
        r u = r v ∧ a = owner (read v).1 0 ∧ cell (read u).1 a = cell (read v).1 a ∧
        M (read u).1 (read u).2 a = M (read v).1 (read v).2 a) :
    let Y := process read owner cell M 0
    let K := averaged γ ε S Λ φ owner cell
    Readable (iid (source ν) Site) Y ∧ (∫ w, realBit Y w ∂iid (source ν) Site) = φ ∧
    kernel (source ν) Y φ = K ∧ FinitaryCovariance φ K ∧ K 0 = φ*(1-φ) ∧
    (Function.support K).Finite ∧ HasSum K 0 ∧
    (∀ y, 2*S+8*B < ‖point y‖ → K y = 0) ∧ (∀ y, y ≠ 0 → K y ≤ 0) ∧
    (∀ y, ‖point y‖ = 1 → K y < 0) ∧
    (∀ᵐ w ∂iid (source ν) Site, ∀ w', (∀ i ∈ box 2 (r (Prod.fst ∘ w)), w i = w' i) →
      r (Prod.fst ∘ w) = r (Prod.fst ∘ w') ∧ Y w = Y w') ∧
    (∀ s : ℝ, (iid (source ν) Site).real {w | s < (r (Prod.fst ∘ w) : ℝ)} =
      (iid ν Site).real {u | s < (r u : ℝ)}) := by
  intro Y K
  have hvar : ∀ᵐ g ∂γ, countForm ε S Λ (cell g) (owner g 0) (owner g 0) <
      (cell g (owner g 0)).card * (φ*(1-φ)) := by
    filter_upwards [hc,hv,hb,hR] with g c v a b
    have h₀ : (cell g (owner g 0)).Nonempty := ⟨0,(c _ _).mpr rfl⟩
    rw [← v _ _ h₀ h₀]
    exact (variance_bound ((hm _).comp (measurable_const.prodMk measurable_id)) a).trans_lt b
  have hmean := process_mean hp ho ha hm hc hf hz 0
  have hker := process_kernel hp ho ha hm hc hf hz hv ho' ha' hm'
  have hi := fun y => (process_cross hp ho ha hm hc hf hz hv 0 y).2
  obtain ⟨hdg,hfin,hzero,hout,hneg,hunit⟩ := averaged_rows he ht hs hl hc hd hn hvar hi
  have hread : Readable (iid (source ν) Site) Y :=
    readable (owner:=fun u => owner (read u).1) (cell:=fun u => cell (read u).1)
      (total:=fun u => M (read u).1 (read u).2) (r:=r)
      (fun x => (ho x).comp hp.measurable.fst) (fun a => (ha a).comp hp.measurable.fst)
      (fun a => (hm a).comp hp.measurable) hw
  refine ⟨hread,hmean,hker,finitary_of_readable hfin hzero hread hmean hker,hdg,hfin,hzero,hout,hneg,
    fun y hy => hunit y ?_ (hu y hy),?_,radius_tail ν hr⟩
  · intro e
    simp [e,point_zero] at hy
  · exact certificate (owner:=fun u => owner (read u).1) (cell:=fun u => cell (read u).1)
      (total:=fun u => M (read u).1 (read u).2) (r:=r) hw

#print axioms assemble
end Paper1Tail.PlanarFill
end
