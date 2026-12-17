import Pilot.Paper1Tail.PlanarFill
import Pilot.Paper1Full.LocalFill
import Mathlib.MeasureTheory.Function.Floor

/-! A variable cell and its real-valued count can be read from the old
marks. Only one extra, independent coordinate is read at its center. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Closure
open Paper1Full.LocalFill (select_meas)
open Paper1Full.Conservation (shift)
open Paper1.Closure.Tiling (tr)
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 1800000
local instance readSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance readCellSpace (d : ℕ) : MeasurableSpace (Finset (Grid d)) := ⊤
local instance readCellSingle (d : ℕ) : MeasurableSingletonClass (Finset (Grid d)) := ⟨fun _ => trivial⟩
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem bit_measurable {w : Ω → Marks d} {c : Ω → Grid d} {A : Ω → Finset (Grid d)}
    {m : Ω → ℝ} (x : Grid d) (hw : Measurable w) (hc : Measurable c) (ha : Measurable A)
    (hm : Measurable m) : Measurable fun s => bit (c s) (A s) (m s) x (w s) := by
  let g := fun s : Ω => fun i : Grid d × Finset (Grid d) => bit i.1 i.2 (m s) x (w s)
  apply select_meas g (hc.prodMk ha) measurable_id
  intro i
  have he (s : Ω) : g s i = bit i.1 i.2 (⌊m s⌋₊:ℝ) x (w s) := by
    have htk : ticket i.2.card (m s) = ticket i.2.card (⌊m s⌋₊:ℝ) := by
      apply Fin.ext
      change min ⌊m s⌋₊ i.2.card = min ⌊(⌊m s⌋₊:ℝ)⌋₊ i.2.card
      rw [Nat.floor_natCast]
    unfold g bit
    rw [htk]
  simp_rw [he]
  exact select_meas (fun z (k : ℕ) => bit i.1 i.2 (k:ℝ) x z) hm.nat_floor hw (fun k => bit_meas _ _ _ _)

theorem value_measurable {w : Ω → Marks d} {c : Ω → Grid d} {A : Ω → Finset (Grid d)}
    {m : Ω → ℝ} (x : Grid d) (hw : Measurable w) (hc : Measurable c) (ha : Measurable A)
    (hm : Measurable m) : Measurable fun s => value (c s) (A s) (m s) x (w s) :=
  (measurable_of_finite (fun b : Bool => if b then (1:ℝ) else 0)).comp
    (bit_measurable x hw hc ha hm)

abbrev Input (d : ℕ) (B : Type) := Grid d → B × AllMarks.Label
variable {B : Type} [MeasurableSpace B] {ν : Measure B} [IsProbabilityMeasure ν]
  {owner : (Grid d → B) → Grid d → Grid d}
  {cell : (Grid d → B) → Grid d → Finset (Grid d)}
  {total : (Grid d → B) → Grid d → ℝ}

def output (owner : (Grid d → B) → Grid d → Grid d)
    (cell : (Grid d → B) → Grid d → Finset (Grid d))
    (total : (Grid d → B) → Grid d → ℝ) (x : Grid d) (w : Input d B) : Bool :=
  let u := Prod.fst ∘ w
  let c := owner u x
  bit c (cell u c) (total u c) x (Prod.snd ∘ w)

theorem output_meas (ho : ∀ x, Measurable (fun u => owner u x))
    (ha : ∀ c, Measurable (fun u => cell u c)) (hm : ∀ c, Measurable (fun u => total u c))
    (x : Grid d) : Measurable (output owner cell total x) := by
  have hu : Measurable (fun w : Input d B => Prod.fst ∘ w) :=
    measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)
  have hw : Measurable (fun w : Input d B => Prod.snd ∘ w) :=
    measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i)
  have hc := (ho x).comp hu
  exact bit_measurable x hw hc (select_meas cell hc hu ha) (select_meas total hc hu hm)

omit [MeasurableSpace B] in
theorem output_shift (ho : ∀ u b x, owner u (b+x) = b + owner (shift b u) x)
    (ha : ∀ u b c, cell u (b+c) = tr b (cell (shift b u) c))
    (hm : ∀ u b c, total u (b+c) = total (shift b u) c)
    (b x : Grid d) (w : Input d B) :
    output owner cell total (b+x) w = output owner cell total x (shift b w) := by
  unfold output
  dsimp only
  rw [ho,ha,hm,bit_shift]
  rfl

omit [MeasurableSpace B] in
theorem output_window (x : Grid d) (w w' : Input d B) (D : Finset (Grid d))
    (ho : owner (Prod.fst ∘ w) x ∈ D)
    (ha : ∀ u, (∀ i ∈ D, (w i).1 = u i) →
      let c := owner (Prod.fst ∘ w) x
      c = owner u x ∧ cell (Prod.fst ∘ w) c = cell u c ∧ total (Prod.fst ∘ w) c = total u c)
    (hw : ∀ i ∈ D, w i = w' i) : output owner cell total x w = output owner cell total x w' := by
  obtain ⟨hc,hs,ht⟩ := ha (Prod.fst ∘ w') (fun i hi => congrArg Prod.fst (hw i hi))
  unfold output
  dsimp only
  rw [← hc,hs,ht]
  exact bit_read x (congrArg Prod.snd (hw _ ho))

#print axioms bit_measurable
#print axioms value_measurable
#print axioms output_meas
#print axioms output_shift
#print axioms output_window
end Paper1Tail.PlanarFill
end
