import Pilot.Paper1Tail.PlanarLocal
import Pilot.Paper1Tail.PlanarPacking

/-! The hierarchy before nearest-center assignment. Stage i selects the
(i+1)st set of candidates using a fresh row of the table of priorities. -/
open MeasureTheory Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} (q : I → Plane) (B : ℝ) (r : ℕ → I → ℝ)

def conflict (j : ℕ) (x y : I) := dist (q x) (q y) ≤ B*100^j

def mesh : ℕ → I → Prop
  | 0, _ => True
  | j+1, x => chosen (conflict q B j) (mesh j) (r j) x

theorem mesh_meas [Countable I] (j : ℕ) (x : I) : MeasurableSet {w | mesh q B w j x} := by
  induction j generalizing x with
  | zero => simp [mesh]
  | succ j ih =>
    exact chosen_meas _ (fun w => mesh q B w j) (fun w => w j) ih
      (fun y => (measurable_pi_apply y).comp (measurable_pi_apply j)) x

theorem mesh_nested {j : ℕ} {x : I} (hx : mesh q B r (j+1) x) : mesh q B r j x :=
  chosen_mem (conflict q B j) (mesh q B r j) (r j) x hx

theorem mesh_sep {j : ℕ} (hr : Function.Injective (r j)) {x y : I}
    (hx : mesh q B r (j+1) x) (hy : mesh q B r (j+1) y) (hn : x ≠ y) :
    B*100^j < dist (q x) (q y) := by
  refine lt_of_not_ge (greedy_separated (conflict q B j) (mesh q B r j) (r j) ?_ hr hx hy hn)
  intro x y h
  simpa [conflict,dist_comm] using h

theorem mesh_cover (hb : 0 ≤ B) (j : ℕ) (x : I) (hx : mesh q B r j x)
    (hs : ∃ n, ¬descends (conflict q B j) (mesh q B r j) (r j) n x) :
    ∃ y, mesh q B r (j+1) y ∧ dist (q x) (q y) ≤ B*100^j := by
  rcases greedy_cover _ _ _ hx hs with h|⟨y,hy,h⟩
  · exact ⟨x,h,by rw [dist_self]; positivity⟩
  · exact ⟨y,h,hy⟩

theorem mesh_before (j k : ℕ) (hj : j ≤ k) (u : I → ℝ) :
    mesh q B (Function.update r k u) j = mesh q B r j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [mesh,mesh,ih (by omega),Function.update_of_ne (by omega : j ≠ k)]

theorem mesh_equiv (e : I ≃ I) (hq : ∀ x y, dist (q x) (q y) = dist (q (e x)) (q (e y)))
    (r' : ℕ → I → ℝ) (hr : ∀ j x, r j x = r' j (e x)) (j : ℕ) (x : I) :
    mesh q B r j x ↔ mesh q B r' j (e x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    exact chosen_equiv (conflict q B j) (mesh q B r j) (mesh q B r' j) (r j) (r' j) e
      (fun a b => by rw [conflict,conflict,hq]) ih (hr j) x

theorem descends_meas [Countable I] (E : I → I → Prop) (j n : ℕ) (x : I) :
    MeasurableSet {w | descends E (mesh q B w j) (w j) n x} := by
  induction n generalizing x with
  | zero => exact mesh_meas q B j x
  | succ n ih =>
    have hm (y : I) := (measurable_pi_apply y).comp
      (measurable_pi_apply (X:=fun _ : ℕ => I → ℝ) j)
    have he (y : I) : MeasurableSet {w | earlier E (mesh q B w j) (w j) x y} := by
      by_cases h : E x y
      · simpa [earlier,h,Set.setOf_and,Function.comp_def] using
          (mesh_meas q B j y).inter (measurableSet_lt (hm y) (hm x))
      · simp [earlier,h]
    simp only [descends,Set.setOf_and,Set.setOf_exists]
    exact (mesh_meas q B j x).inter (MeasurableSet.iUnion fun y => (he y).inter (ih y))

#print axioms mesh_meas
#print axioms mesh_nested
#print axioms mesh_sep
#print axioms mesh_cover
#print axioms mesh_before
#print axioms mesh_equiv
#print axioms descends_meas
end Paper1Tail.Planar
end
