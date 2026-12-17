import Pilot.Paper1Tail.QuartetRows
import Pilot.Paper1Tail.QuartetTicketAt

/-! Countable family of rooted groups in the reserved part. The two short
edge types and the two kinds of long requests have different labels. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch Paper1Tail.Pairing
open scoped Classical
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 1600000
variable {d K : ℕ} {i j : Fin d} {x : Grid d} {ω : Fields d} {A L : ℝ} {P : Grid d → ℝ}

abbrev Kind (d : ℕ) := Bool ⊕ (Grid d × Option (Grid d))

def endpoint (t : Ticket d) (x : Grid d) := x = t.1 ∨ x = t.1+t.2.1

def upright (i : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (x : Grid d) : Set (Fields d) :=
  {ω | ∃ t, ω ∈ chosen K A L (unitVec i) P t ∧ endpoint t (x-unitVec i)}

def root (i j : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) : Kind d → Grid d → Set (Fields d)
  | .inl false => rows j (idle K A L (unitVec i) P)
  | .inl true => upright i K A L P
  | .inr v => requestRows j K A L (unitVec i) P v

theorem endpoint_mem {t : Ticket d} (h : endpoint t x) : x ∈ footprint t := by
  rcases t with ⟨a,u,_|v⟩
  · exact duo_mem.mpr h
  · rcases h with ha|ha
    · exact trio_mem.mpr (Or.inl ha)
    · exact trio_mem.mpr (Or.inr (Or.inl ha))

theorem upright_meas (i : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (x : Grid d) :
    MeasurableSet (upright i K A L P x) := by
  simp only [upright,Set.setOf_exists,Set.setOf_and]
  exact MeasurableSet.iUnion fun _ => (chosen_meas _ _ _ _ _ _).inter (MeasurableSet.const _)

theorem root_meas (i j : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (g : Kind d) (x : Grid d) :
    MeasurableSet (root i j K A L P g x) := by
  rcases g with (_|_)|v
  · exact rows_meas _ (idle_meas _ _ _ _ _) _
  · exact upright_meas _ _ _ _ _ _
  · exact rows_meas j (E:=fun a => chosen K A L (unitVec i) P (a,v)) (fun _ => chosen_meas _ _ _ _ _ _) x

theorem endpoint_slide (b x : Grid d) (t : Ticket d) : endpoint (slide b t) (b+x) ↔ endpoint t x := by
  simp [endpoint,slide,add_assoc]

theorem upright_shift (hl : 0 ≤ L) (i : Fin d) (K : ℕ) (A : ℝ) (P : Grid d → ℝ) (x b : Grid d) :
    upright i K A L P (b+x) = move b ⁻¹' upright i K A L P x := by
  ext ω
  constructor
  · rintro ⟨t,ht,hx⟩
    let u := slide (-b) t
    have hh : slide b u = t := by simp [u,slide]
    rw [← hh,chosen_shift hl] at ht
    rw [← hh,add_sub_assoc,endpoint_slide] at hx
    exact ⟨u,ht,hx⟩
  · rintro ⟨t,ht,hx⟩
    refine ⟨slide b t,?_,?_⟩
    · rw [chosen_shift hl]; exact ht
    · rw [add_sub_assoc,endpoint_slide]; exact hx

theorem root_shift (hl : 0 ≤ L) (i j : Fin d) (K : ℕ) (A : ℝ) (P : Grid d → ℝ) (g : Kind d)
    (x b : Grid d) : root i j K A L P g (b+x) = move b ⁻¹' root i j K A L P g x := by
  rcases g with (_|_)|v
  · exact rows_shift _ (idle_shift hl _ _ _ _) _ _
  · exact upright_shift hl _ _ _ _ _ _
  · exact rows_shift j (E:=fun a => chosen K A L (unitVec i) P (a,v))
      (fun a b => chosen_shift hl K A _ _ (a,v) b) x b

#print axioms endpoint_mem
#print axioms upright_meas
#print axioms root_meas
#print axioms endpoint_slide
#print axioms upright_shift
#print axioms root_shift
end Paper1Tail.Square
end
