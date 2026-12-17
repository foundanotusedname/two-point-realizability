import Pilot.Paper1Tail.PlanarFillArray
import Pilot.Paper1Tail.PlanarFillChoice
import Pilot.Paper1Tail.PlanarLatticePositions
import Pilot.Paper1Tail.PlanarPriority
import Pilot.Paper1Tail.PlanarSlots
import Pilot.Paper1Boxes.IndependentLayers

/-! A single iid label supplies all the randomness before filling.
Priorities use one coordinate per level, votes use color and level, and
the remaining three arrays use one coordinate per color. -/
open MeasureTheory Paper1Full.Resampling Paper1Phase.FluxReal
open Paper1Full.Conservation (shift)
open Paper1Tail.Planar (rows Pool poolLaw)
open Paper1Tail.Planar.Lattice Paper1.Boxes.Layers
noncomputable section
namespace Paper1Tail.PlanarFill
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 190000
abbrev Colors := Fin 4
abbrev Stream := (ℕ → ℝ) × ((Colors × ℕ → ℝ) × (Colors → Jitter)) × CountMarks Colors
abbrev streamLaw := (iid uniform ℕ).prod
  (((iid uniform (Colors × ℕ)).prod (iid jitterLaw Colors)).prod (countLaw Colors))
abbrev extraLaw := ((poolLaw Site).prod cloudLaw).prod (countLaw (Colors × Site))
abbrev Inputs := Site → Stream
abbrev State := Priorities × (Pool Site × Cloud) × CountMarks (Colors × Site)

def decode (u : Inputs) : State :=
  (fun j x => (u x).1 j,
    ((fun p => (u p.2.2).2.1.1 (p.1,p.2.1)), fun p => (u p.2).2.1.2 p.1),
    (fun p => (u p.2).2.2.1 p.1),fun p => (u p.2).2.2.2 p.1)

theorem separate {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun w : Site → X × Y => (Prod.fst ∘ w,Prod.snd ∘ w))
      (iid (μ.prod ν) Site) ((iid μ Site).prod (iid ν Site)) :=
  MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow X Y Site).symm (join_law μ ν Site)

theorem decode_law : MeasurePreserving decode (iid streamLaw Site) ((rows Site).prod extraLaw) := by
  have hprior := transpose_law uniform Site ℕ
  let g := fun p : Colors × ℕ × Site => (p.2.2,p.1,p.2.1)
  have hg : Function.Injective g := by
    intro p q h
    exact Prod.ext (congrArg (fun z => z.2.1) h)
      (Prod.ext (congrArg (fun z => z.2.2) h) (congrArg Prod.fst h))
  have hvote := flatten_as uniform g hg
  have hspot := flatten_as jitterLaw (Equiv.prodComm Colors Site) (Equiv.prodComm Colors Site).injective
  have hrest := flatten_as uniform (Equiv.prodComm Colors Site) (Equiv.prodComm Colors Site).injective
  have hgraph := (hvote.prod hspot).comp (separate (iid uniform (Colors × ℕ)) (iid jitterLaw Colors))
  have hcount := (hrest.prod hrest).comp (separate (iid uniform Colors) (iid uniform Colors))
  have hextra := (hgraph.prod hcount).comp (separate
    ((iid uniform (Colors × ℕ)).prod (iid jitterLaw Colors)) (countLaw Colors))
  exact (hprior.prod hextra).comp (separate (iid uniform ℕ)
    (((iid uniform (Colors × ℕ)).prod (iid jitterLaw Colors)).prod (countLaw Colors)))

def head (u : Inputs) := ((decode u).1,(decode u).2.1.1)

theorem head_law : MeasurePreserving head (iid streamLaw Site) ((rows Site).prod (poolLaw Site)) := by
  have h₁ : MeasurePreserving Prod.fst extraLaw ((poolLaw Site).prod cloudLaw) :=
    ⟨measurable_fst,by rw [extraLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩
  have h₂ : MeasurePreserving Prod.fst ((poolLaw Site).prod cloudLaw) (poolLaw Site) :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  exact ((MeasurePreserving.id (rows Site)).prod (h₂.comp h₁)).comp decode_law

theorem decode_shift (u : Inputs) (b : Site) : (decode (shift b u)).1 = translated b (decode u).1 := rfl

theorem decode_local {u v : Inputs} {n : ℕ} (h : ∀ x ∈ box 2 n, u x = v x) (x : Site) (hx : x ∈ box 2 n) :
    (∀ i, (decode u).1 i x = (decode v).1 i x) ∧
    (∀ c j, (decode u).2.1.1 (c,j,x) = (decode v).2.1.1 (c,j,x)) ∧
    (∀ c, (decode u).2.1.2 (c,x) = (decode v).2.1.2 (c,x)) ∧
    (∀ c, (decode u).2.2.1 (c,x) = (decode v).2.2.1 (c,x)) ∧
    (∀ c, (decode u).2.2.2 (c,x) = (decode v).2.2.2 (c,x)) := by
  simp [decode,h x hx]

#print axioms separate
#print axioms decode_law
#print axioms head_law
#print axioms decode_shift
#print axioms decode_local
end Paper1Tail.PlanarFill
end
