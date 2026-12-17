import Pilot.Paper1Tail.QuartetEligibility
import Pilot.Paper1Tail.QuartetThinning
import Pilot.Paper1Tail.QuartetTile

/-! Reserved, isolated, independently thinned requests on the actual
three independent fields. The target can be any rate below capacity. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.RiskSummability Paper1Tail.QuartetMesh Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Request
variable {d K : ℕ} {s B R u : ℝ}

abbrev Marks (d : ℕ) := Grid d → ℝ
abbrev Fields (d : ℕ) := (Sample d × Marks d) × Marks d
abbrev inputs (d : ℕ) := (law d).prod (iid uniformMark (Grid d))
abbrev source (d : ℕ) := (inputs d).prod (iid uniformMark (Grid d))

def candidate (K : ℕ) (x : Grid d) (S : Finset (Grid d)) (r : Grid d → Fin 5) (s : ℝ) :=
  (⋂ a ∈ S, reserved a) ×ˢ eligible K x S r s

def keep (K : ℕ) (x : Grid d) (S : Finset (Grid d)) (r : Grid d → Fin 5) (s u : ℝ) :=
  thin (inputs d) x (candidate K x S r s) u

theorem keep_meas (K : ℕ) (x : Grid d) (S : Finset (Grid d)) (r : Grid d → Fin 5) (s u : ℝ) :
    MeasurableSet (keep K x S r s u) :=
  thin_meas _ _ ((MeasurableSet.biInter S.countable_toSet fun a _ => reserved_meas a).prod
    (eligible_meas K x S r s)) _

theorem keep_prob (hd : 0 < d) (hs : 1 ≤ s) (hk : 2*(K:ℝ) ≤ s)
    {x : Grid d} {S : Finset (Grid d)} (hx : x ∈ S) (r : Grid d → Fin 5)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → 6 < ‖b-a‖) (hR : s ≤ R)
    (hb : B ≤ K * gain d ^ S.card) (hu : 0 ≤ u) (ht : u ≤ B/(R^S.card)^d / 2) :
    (source d).real (keep K x S r s u) = u := by
  apply thin_prob _ _ hu
  rw [candidate,inputs,product_mass,reserved_joint S (fun a ha b hb' hn => far_from_box (hsep a ha b hb' hn))]
  have h := eligible_prob hd hs hk x hx r
  refine (ht.trans (capacity (by linarith : 0 < s) hR hb)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  exact le_of_eq (by ring)

theorem keep_info {x : Grid d} {S : Finset (Grid d)} {r : Grid d → Fin 5} {ω : Fields d}
    (h : ω ∈ keep K x S r s u) :
    0 < u ∧ (∀ y ∈ S, ω.1.1 ∈ reserved y) ∧ ω.1.2 ∈ eligible K x S r s :=
  ⟨(thin_mono h).2,Set.mem_iInter₂.mp h.1.1,h.1.2⟩

#print axioms keep_meas
#print axioms keep_prob
#print axioms keep_info
end Paper1Tail.Request
end
