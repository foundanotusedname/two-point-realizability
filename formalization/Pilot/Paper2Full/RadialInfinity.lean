import Mathlib.Topology.Compactification.OnePoint
import Mathlib.Topology.Compactness.SigmaCompact
import Pilot.Paper3Full.PoissonLocal

/-! Compact coordinates for a countable listing of particles. The unused
slots at infinity have the same topology as points leaving every compact set. -/
open TopologicalSpace Set Filter Paper3.PoissonMarked
open scoped Topology OnePoint Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1600000
variable {d : ℕ}

theorem countable_infinity (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [T2Space X] : SecondCountableTopology (OnePoint X) := by
  let j : X → OnePoint X := OnePoint.some
  let K := CompactExhaustion.choice X
  let B : Set (Set (OnePoint X)) := (fun s => j '' s) '' (countableBasis X) ∪
    range (fun n : ℕ => (j '' K n)ᶜ)
  have hc : B.Countable := ((countable_countableBasis X).image _).union (countable_range _)
  have hb : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ (⟨s,hs,rfl⟩ | ⟨n,rfl⟩)
      · exact OnePoint.isOpen_image_coe.mpr (isOpen_of_mem_countableBasis hs)
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed,K.isCompact n⟩
    · rw [OnePoint.forall]
      constructor
      · intro U hu ho
        obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact ((OnePoint.isOpen_def.mp ho).1 hu)
        refine ⟨(j '' K n)ᶜ,Or.inr ⟨n,rfl⟩,OnePoint.infty_not_mem_image_coe,?_⟩
        rw [Set.subset_def,OnePoint.forall]
        refine ⟨fun _ => hu,?_⟩
        intro x hx
        by_contra h
        exact hx ⟨x,hn h,rfl⟩
      · intro x U hx ho
        obtain ⟨s,hs,hx',hu⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
          (((OnePoint.isOpen_def.mp ho).2).mem_nhds (show x ∈ j ⁻¹' U from hx))
        exact ⟨j '' s,Or.inl ⟨s,hs,rfl⟩,⟨x,hx',rfl⟩,image_subset_iff.mpr hu⟩
  exact ⟨⟨B,hc,hb.eq_generateFrom⟩⟩

scoped instance slotSecond (d : ℕ) : SecondCountableTopology (OnePoint (Space d)) :=
  countable_infinity _
scoped instance slotMeasurable (d : ℕ) : MeasurableSpace (OnePoint (Space d)) :=
  borel _
scoped instance slotBorel (d : ℕ) : BorelSpace (OnePoint (Space d)) := ⟨rfl⟩

abbrev Listings (d : ℕ) := ℕ → OnePoint (Space d)

def atSlot (f : Space d → ℝ) : OnePoint (Space d) → ℝ
  | OnePoint.infty => 0
  | OnePoint.some x => f x

theorem atSlot_continuous {f : Space d → ℝ} (hf : Continuous f) (hK : HasCompactSupport f) :
    Continuous (atSlot f) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_,hf⟩
  change Tendsto f (coclosedCompact (Space d)) (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [hasBasis_coclosedCompact.mem_of_mem (i:=tsupport f)
    ⟨isClosed_tsupport _,hK⟩] with x hx
  symm
  by_contra h
  exact hx (subset_tsupport f (Function.mem_support.mpr h))

#print axioms countable_infinity
#print axioms atSlot_continuous
end Paper2.Selection
end
