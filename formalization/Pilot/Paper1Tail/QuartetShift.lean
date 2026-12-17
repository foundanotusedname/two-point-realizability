import Pilot.Paper1Tail.QuartetRequest
import Pilot.Paper1Tail.QuartetTranslate

/-! The thresholds used for the thinning are translation invariant because
the joint law of the first two fields is invariant. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity Paper1Full.Conservation
open Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Request
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
variable {d K : ℕ} {s : ℝ} {S T : Finset (Grid d)} {r r' : Grid d → Fin 5}

def moveInput (b : Grid d) : Sample d × Marks d → Sample d × Marks d :=
  Prod.map (shift b) (shift b)

def move (b : Grid d) : Fields d → Fields d := Prod.map (moveInput b) (shift b)

theorem input_shift (b : Grid d) : MeasurePreserving (moveInput b) (inputs d) (inputs d) := by
  haveI : IsProbabilityMeasure (law d) := by infer_instance
  refine ⟨(shift_meas b).prodMap (shift_meas b),?_⟩
  have h : MeasurePreserving (shift b) (iid uniformMark (Grid d)) (iid uniformMark (Grid d)) :=
    ⟨shift_meas b,injective_law uniformMark (fun i => b+i) (fun _ _ he => add_left_cancel he)⟩
  rw [moveInput,inputs,← Measure.map_prod_map _ _ (shift_meas b) (shift_meas b),
    (sample_shift b).map_eq,h.map_eq]

theorem source_shift (b : Grid d) : MeasurePreserving (move b) (source d) (source d) := by
  haveI : IsProbabilityMeasure (inputs d) := by infer_instance
  refine ⟨(input_shift b).measurable.prodMap (shift_meas b),?_⟩
  have h : MeasurePreserving (shift b) (iid uniformMark (Grid d)) (iid uniformMark (Grid d)) :=
    ⟨shift_meas b,injective_law uniformMark (fun i => b+i) (fun _ _ he => add_left_cancel he)⟩
  rw [move,source,← Measure.map_prod_map _ _ (input_shift b).measurable (shift_meas b),
    (input_shift b).map_eq,h.map_eq]

theorem candidate_shift (K : ℕ) (x b : Grid d) (hs : 0 ≤ s)
    (ht : ∀ a, b+a ∈ T ↔ a ∈ S) (hr : ∀ a, r' (b+a) = r a) :
    candidate K (b+x) T r' s = moveInput b ⁻¹' candidate K x S r s := by
  ext ω
  simp only [candidate,Set.mem_prod,Set.mem_preimage,Set.mem_iInter,moveInput,Prod.map_fst,Prod.map_snd]
  exact and_congr (all_translate b ht fun a => start_shift a b 3 (seed ω.1))
    (eligible_shift K x b hs ht hr ω.2)

theorem keep_shift (K : ℕ) (x b : Grid d) (hs : 0 ≤ s)
    (ht : ∀ a, b+a ∈ T ↔ a ∈ S) (hr : ∀ a, r' (b+a) = r a) (u : ℝ) :
    keep K (b+x) T r' s u = move b ⁻¹' keep K x S r s u := by
  have hm : MeasurableSet (candidate K x S r s) :=
    (MeasurableSet.biInter S.countable_toSet fun a _ => reserved_meas a).prod (eligible_meas K x S r s)
  rw [keep,thin,candidate_shift K x b hs ht hr,(input_shift b).measureReal_preimage hm.nullMeasurableSet]
  rfl

#print axioms input_shift
#print axioms source_shift
#print axioms candidate_shift
#print axioms keep_shift
end Paper1Tail.Request
end
