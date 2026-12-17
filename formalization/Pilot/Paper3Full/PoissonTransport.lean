import Pilot.Paper3Full.PoissonLocal

/-! Isometries of physical space preserve space-time intensity, time-dependent
pass rules and radial edge tests. Projection commutes with spatial pushforward. -/
open MeasureTheory Paper3.PoissonPartition Paper3.PoissonMarked Paper3.PoissonExponent
noncomputable section
namespace Paper3.PoissonTransport
variable {d : ℕ} {b : Space d → ℝ}

def spaceTimeMap (e : Space d ≃ᵢ Space d) : SpaceTime d ≃ₜ SpaceTime d :=
  e.toHomeomorph.prodCongr (Homeomorph.refl ℝ)

theorem spaceTimeMap_apply (e : Space d ≃ᵢ Space d) (a : SpaceTime d) :
    spaceTimeMap e a = (e a.1, a.2) := rfl

theorem volume_preserving (e : Space d ≃ᵢ Space d) : MeasurePreserving e volume volume := by
  have h := (measurePreserving_add_right volume (e 0)).comp e.toRealLinearIsometryEquiv.measurePreserving
  have he : (fun x => x + e 0) ∘ e.toRealLinearIsometryEquiv = (e : Space d → Space d) := by
    funext x
    simp
  rw [he] at h
  exact h

theorem intensity_preserving (e : Space d ≃ᵢ Space d) :
    MeasurePreserving (spaceTimeMap e) (intensity d) (intensity d) :=
  (volume_preserving e).prod (MeasurePreserving.id (volume.restrict (Set.Ici (0:ℝ))))

theorem radial_sub (e : Space d ≃ᵢ Space d) (hb : ∀ x y, ‖x‖ = ‖y‖ → b x = b y)
    (x y : Space d) : b (e x - e y) = b (x - y) := by
  apply hb
  rw [← dist_eq_norm,← dist_eq_norm,e.dist_eq]

theorem escape_invariant (e : Space d ≃ᵢ Space d) (hb : ∀ x y, ‖x‖ = ‖y‖ → b x = b y)
    (a c : SpaceTime d) : escape b (spaceTimeMap e a) (spaceTimeMap e c) = escape b a c := by
  simp only [escape, PoissonTime.hazard, spaceTimeMap_apply, radial_sub e hb]

theorem projected_map (e : Space d ≃ᵢ Space d) (p : ℝ → ℝ) (b : Space d → ℝ)
    (z : Sample (SpaceTime d)) :
    projected (fun a => e a.1) (fun a => p a.2) (escape b) z = (output p b z).map e := by
  classical
  have hm : Measurable e := e.continuous.measurable
  ext A hA
  rw [Measure.map_apply hm hA,output,projected_apply _ _ _ _ hA,projected_apply _ _ _ _ (hm hA)]
  unfold sum_one
  apply tsum_congr
  intro s
  simp only [Set.indicator_apply,Set.mem_preimage]

#print axioms spaceTimeMap_apply
#print axioms volume_preserving
#print axioms intensity_preserving
#print axioms radial_sub
#print axioms escape_invariant
#print axioms projected_map
end Paper3.PoissonTransport
end
