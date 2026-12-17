import Pilot.Paper3Full.PoissonVoid
import Pilot.Paper3Full.PoissonBits
import Pilot.Paper3Full.PoissonTransfer

/-! A countable family of bounded windows detects the entire closed proposal
set. Its joint law is unchanged by a measure preserving homeomorphism. -/
open MeasureTheory Set TopologicalSpace Paper3.PoissonSweep Paper3.PoissonSimple
open Paper3.PoissonVoid Paper3.PoissonBits
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonCode
variable {E : Type} [MetricSpace E] [SecondCountableTopology E]

abbrev Idx (E : Type) [MetricSpace E] [SecondCountableTopology E] :=
  {U : countableBasis E // Bornology.IsBounded (U.1 : Set E)}

def cell (i : Idx E) : Set E := i.1.1

theorem cell_open (i : Idx E) : IsOpen (cell i) := isOpen_of_mem_countableBasis i.1.2

theorem cell_basis {U : Set E} (hu : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ i : Idx E, x ∈ cell i ∧ cell i ⊆ U := by
  obtain ⟨s,hs,hx',hsub⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open
    (show x ∈ U ∩ Metric.ball x 1 from ⟨hx, Metric.mem_ball_self zero_lt_one⟩)
    (hu.inter Metric.isOpen_ball)
  exact ⟨⟨⟨s,hs⟩,Metric.isBounded_ball.subset (hsub.trans inter_subset_right)⟩,
    hx',hsub.trans inter_subset_left⟩

open Classical in
def code (e : E → E) (ω : Table E) (i : Idx E) : Bool :=
  if ω ∈ avoid (e ⁻¹' cell i) then true else false

theorem code_true (e : E → E) (ω : Table E) (i : Idx E) :
    code e ω i = true ↔ ω ∈ avoid (e ⁻¹' cell i) := by
  classical
  simp [code]

theorem code_inter (e : E → E) (s : Finset (Idx E)) :
    (code e) ⁻¹' positive s = avoid (e ⁻¹' (⋃ i ∈ s, cell i)) := by
  ext ω
  simp only [mem_preimage,positive,mem_setOf_eq,code_true,avoid,mem_iUnion]
  constructor
  · rintro h t ⟨i,hi,hit⟩
    exact h i hi t hit
  · exact fun h i hi t hit => h t ⟨i,hi,hit⟩

theorem code_subset {e f : E → E} {ω η : Table E} (he : code e ω = code f η)
    (hc : IsClosed (range (f ∘ point η))) : range (e ∘ point ω) ⊆ range (f ∘ point η) := by
  rintro _ ⟨s,rfl⟩
  by_contra hn
  obtain ⟨i,hi,hsub⟩ := cell_basis hc.isOpen_compl (mem_compl hn)
  have hf : code f η i = true := (code_true f η i).mpr (fun t ht => hsub ht ⟨t,rfl⟩)
  rw [← he] at hf
  exact (code_true e ω i).mp hf s hi

theorem match_slots {e : E ≃ₜ E} {ω η : Table E} (he : code e ω = code id η)
    (hω : IsClosed (range (point ω))) (hη : IsClosed (range (point η)))
    (iω : Function.Injective (point ω)) (iη : Function.Injective (point η)) :
    ∃ a : Slot ω ≃ Slot η, ∀ s, e (point ω s) = point η (a s) := by
  have hc : IsClosed (range (e ∘ point ω)) := by
    rw [Set.range_comp]
    exact e.isClosedMap _ hω
  have hp : ∀ s, ∃ t, point η t = e (point ω s) := fun s =>
    code_subset he hη (mem_range_self s)
  choose a ha using hp
  have ia : Function.Injective a := fun s t h => iω (e.injective (by rw [← ha,← ha,h]))
  have sa : Function.Surjective a := by
    intro t
    obtain ⟨s,hs⟩ := code_subset he.symm hc (mem_range_self t)
    exact ⟨s,iη ((ha s).trans hs)⟩
  exact ⟨Equiv.ofBijective a ⟨ia,sa⟩,fun s => (ha s).symm⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem code_meas {e : E → E} (he : Measurable e) : Measurable (code e) := by
  classical
  apply measurable_pi_lambda
  intro i
  exact Measurable.ite (avoid_meas (he (cell_open i).measurableSet)) measurable_const measurable_const

variable [Nonempty E] [ProperSpace E] {ν : Measure E} [SigmaFinite ν] [IsLocallyFiniteMeasure ν]

theorem code_law {e : E → E} (he : MeasurePreserving e ν ν) :
    (processLaw ν).map (code e) = (processLaw ν).map (code id) := by
  apply same_law _ (code_meas he.measurable) (code_meas measurable_id)
  intro s
  let U := ⋃ i ∈ s, cell i
  have hm : MeasurableSet U := s.finite_toSet.measurableSet_biUnion fun i _ => (cell_open i).measurableSet
  have hfin : ν U < ∞ := by
    apply measure_biUnion_lt_top s.finite_toSet
    intro i _
    exact (measure_mono (subset_closure (s:=cell i))).trans_lt
      i.2.isCompact_closure.measure_lt_top
  have hpre : ν (e ⁻¹' U) = ν U := by rw [← Measure.map_apply he.measurable hm,he.map_eq]
  rw [code_inter,code_inter,preimage_id,avoid_prob ν (he.measurable hm) (hpre.trans_lt hfin),
    avoid_prob ν hm hfin,measureReal_def,measureReal_def,hpre]

theorem invariant {e : E ≃ₜ E} (he : MeasurePreserving e ν ν)
    (hs : ∀ᵐ ω ∂processLaw ν, Function.Injective (point ω))
    {F G : Table E → ℝ≥0∞} (hf : Measurable F) (hg : Measurable G)
    (h : ∀ ω η, ∀ a : Slot ω ≃ Slot η, (∀ s, e (point ω s) = point η (a s)) → F ω = G η) :
    (∫⁻ ω, F ω ∂processLaw ν) = ∫⁻ ω, G ω ∂processLaw ν := by
  apply PoissonTransfer.transfer_integral ((ae_closed_range ν).and hs) (code_meas he.measurable)
    (code_meas measurable_id) (code_law he) hf hg
  intro ω η hω hη heq
  obtain ⟨a,ha⟩ := match_slots (e:=e) heq hω.1 hη.1 hω.2 hη.2
  exact h ω η a ha

#print axioms cell_open
#print axioms cell_basis
#print axioms code_true
#print axioms code_inter
#print axioms code_subset
#print axioms match_slots
#print axioms code_meas
#print axioms code_law
#print axioms invariant
end Paper3.PoissonCode
end
