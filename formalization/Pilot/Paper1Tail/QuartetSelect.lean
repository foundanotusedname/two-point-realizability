import Pilot.Paper1Tail.QuartetPacking
import Pilot.Paper1Tail.QuartetShift

/-! Chosen tickets give a measurable translation-equivariant allocation
of the reserved starts, with the exact two requested intensities. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Tail.QuartetMesh Paper1Tail.Pairing
open scoped Classical
noncomputable section
namespace Paper1Tail.Request
variable {K d : ℕ} {L A : ℝ} {e : Grid d} {P : Grid d → ℝ}

theorem chosen_shift (hl : 0 ≤ L) (K : ℕ) (A : ℝ) (e : Grid d) (P : Grid d → ℝ)
    (t : Ticket d) (b : Grid d) :
    chosen K A L e P (slide b t) = move b ⁻¹' chosen K A L e P t :=
  keep_shift K t.1 b (show 0 ≤ size L t.2.1 by unfold size; positivity)
    (footprint_shift b t) (assign_shift b t) _

theorem chosen_prob (hd : 0 < d) (hl : 200000 ≤ L) (hk : 2*(K:ℝ) ≤ L)
    (hc : A ≤ K * (gain d)^3) (hb : 5^d*A ≤ K * (gain d)^2) (hA : 0 ≤ A) (he : ‖e‖ ≤ 1)
    (hp : ∀ h, 0 ≤ P h ∧ P h ≤ 5^d * (A/(‖h‖^2)^d)) (hr : ∀ h, P h ≠ 0 → L ≤ ‖h‖)
    (t : Ticket d) : (source d).real (chosen K A L e P t) = targetRate A L e P t := by
  rcases t with ⟨x,h,_|y⟩
  · exact longEdge_prob hd hl hk hb P x h (hp h).1 (hp h).2 (hr h)
  · exact four_prob hd hl hk hc hA he x h y

def usedAt (K : ℕ) (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (x : Grid d) :=
  {ω : Fields d | ∃ t : Ticket d, x ∈ footprint t ∧ ω ∈ chosen K A L e P t}

theorem usedAt_meas (K : ℕ) (A L : ℝ) (e : Grid d) (P : Grid d → ℝ) (x : Grid d) :
    MeasurableSet (usedAt K A L e P x) := by
  have h : usedAt K A L e P x = ⋃ t : Ticket d, ⋃ _ : x ∈ footprint t, chosen K A L e P t := by
    ext ω
    simp [usedAt]
  rw [h]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => chosen_meas _ _ _ _ _ _

theorem usedAt_reserved {ω : Fields d} {x : Grid d} (h : ω ∈ usedAt K A L e P x) :
    ω.1.1 ∈ reserved x := by
  obtain ⟨t,ht,hw⟩ := h
  exact chosen_reserved hw x ht

theorem usedAt_shift (hl : 0 ≤ L) (K : ℕ) (A : ℝ) (e : Grid d) (P : Grid d → ℝ)
    (x b : Grid d) : usedAt K A L e P (b+x) = move b ⁻¹' usedAt K A L e P x := by
  ext ω
  constructor
  · rintro ⟨t,ht,hw⟩
    let u := slide (-b) t
    have heq : slide b u = t := by simp [u,slide]
    rw [← heq] at ht hw
    rw [chosen_shift hl] at hw
    exact ⟨u,(footprint_shift b u x).mp ht,hw⟩
  · rintro ⟨t,ht,hw⟩
    exact ⟨slide b t,(footprint_shift b t x).mpr ht,by rw [chosen_shift hl];exact hw⟩

#print axioms chosen_shift
#print axioms chosen_prob
#print axioms usedAt_meas
#print axioms usedAt_reserved
#print axioms usedAt_shift
end Paper1Tail.Request
end
