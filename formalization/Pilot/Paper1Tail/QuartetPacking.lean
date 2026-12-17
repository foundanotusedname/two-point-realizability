import Pilot.Paper1Tail.QuartetEvents
import Pilot.Paper1Tail.QuartetConflict
import Pilot.Paper1Tail.QuartetFootprint

/-! The thinned tickets pack disjoint collections of reserved starts.
The assertion is simultaneous for all requests and every input. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Tail.QuartetMesh Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Request
variable {K d : ℕ} {L A : ℝ} {e : Grid d} {P : Grid d → ℝ}

def targetRate (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (t : Ticket d) :=
  match t.2.2 with
  | none => P t.2.1 / 2
  | some y => weight A L e t.2.1 y / 2

def chosen (K : ℕ) (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (t : Ticket d) :=
  keep K t.1 (footprint t) (assign t) (size L t.2.1) (targetRate A L e P t)

theorem chosen_meas (K : ℕ) (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (t : Ticket d) :
    MeasurableSet (chosen K A L e P t) := keep_meas _ _ _ _ _ _

theorem chosen_reserved {t : Ticket d} {ω : Fields d} (ht : ω ∈ chosen K A L e P t) :
    ∀ a ∈ footprint t, ω.1.1 ∈ reserved a := (keep_info ht).2.1

theorem chosen_bounds (hl : 200000 ≤ L) (he : ‖e‖ ≤ 1) (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖)
    {t : Ticket d} {ω : Fields d} (ht : ω ∈ chosen K A L e P t) :
    apart t ∧ ∀ a ∈ footprint t, ‖a-t.1‖ < 2 * size L t.2.1 := by
  have h := (keep_info ht).1
  rcases t with ⟨x,z,_|y⟩
  · change 0 < P z / 2 at h
    have hz := hp z (by linarith)
    obtain ⟨hs,_,hf⟩ := size_bounds (by linarith : 1 ≤ L) hz
    refine ⟨⟨by change 6 < ‖z‖; linarith,by simp⟩,?_⟩
    change ∀ a ∈ duo x z, ‖a-x‖ < 2 * size L z
    intro a ha
    rcases duo_mem.mp ha with rfl|rfl <;> simp only [sub_self,norm_zero,add_sub_cancel_left] <;> linarith
  · change 0 < weight A L e z y / 2 at h
    have hz : L ≤ ‖z‖ ∧ near e z y := by
      by_contra hn
      simp [weight,hn] at h
    obtain ⟨hs,_,hf⟩ := size_bounds (by linarith : 1 ≤ L) hz.1
    obtain ⟨hy,hy',hz',_⟩ := middle_bounds he (hl.trans hz.1) hz.2
    refine ⟨⟨by change 6 < ‖z‖;linarith [hz.1],?_⟩,?_⟩
    · intro b hb
      cases hb
      exact ⟨hy,hz'⟩
    · change ∀ a ∈ trio x z y, ‖a-x‖ < 2 * size L z
      intro a ha
      rcases trio_mem.mp ha with rfl|rfl|rfl <;>
        simp only [sub_self,norm_zero,add_sub_cancel_left] <;> linarith

theorem packing (hd : 0 < d) (hl : 200000 ≤ L) (he : ‖e‖ ≤ 1) (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖)
    {t u : Ticket d} {ω : Fields d} (ht : ω ∈ chosen K A L e P t) (hu : ω ∈ chosen K A L e P u)
    {z : Grid d} (hz : z ∈ footprint t) (hw : z ∈ footprint u) : t = u := by
  obtain ⟨ha,hs⟩ := chosen_bounds hl he hp ht
  obtain ⟨hb,hr⟩ := chosen_bounds hl he hp hu
  obtain ⟨_,h1,h2⟩ := same_support hd (show 0 < L by linarith) hs hr hz hw
    (keep_info ht).2.2 (keep_info hu).2.2
  exact unique_request ha hb h1 h2

#print axioms chosen_meas
#print axioms chosen_reserved
#print axioms chosen_bounds
#print axioms packing
end Paper1Tail.Request
end
