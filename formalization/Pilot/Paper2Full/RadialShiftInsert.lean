import Pilot.Paper2Full.RadialGNZLaw

/-! Transport the finite-volume insertion identity by a deterministic
change of origin. The reference measure is transported along with the
particles and no interior condition is imposed on the window. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3000000
variable {d : ℕ}

def rateField (v : Space d → ℝ) :=
  field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)

theorem translated_particles (t : Space d) (x : Box (Space d)) :
    (particlesOf x).map (fun y => y-t) = fromOrigin t x := by
  have h : particlesOf x = fromOrigin 0 x := by simp [particlesOf,fromOrigin]
  rw [h]
  have he : (fun y : Space d => y-t) = (fun y => -t+y) := by funext y; abel
  rw [he,fromOrigin_shift,neg_neg,add_zero]

theorem translated_rate {v : Space d → ℝ} (hv : Continuous v) (t a : Space d)
    (ξ : Measure (Space d)) :
    rateField v (ξ.map (fun y => y-t)) (a-t) = rateField v ξ a := by
  have hg : Measurable (fun y : Space d => ENNReal.ofReal (v (a-t-y))) :=
    (hv.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  simp only [rateField,field,lintegral_zero]
  have hm : Measurable (fun y : Space d => y-t) := measurable_id.sub measurable_const
  rw [lintegral_map hg hm]
  simp only [sub_sub_sub_cancel_right]

theorem translated_insert (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (t : Space d)
    {s : Set (Space d)} (hs : MeasurableSet s) {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    let P := law μ z (fun _ => 1) (repulsion v)
    let B := (fun y => y-t) ⁻¹' s
    (∫⁻ x, fromOrigin t x s * H (fromOrigin t x) ∂P) =
      ∫⁻ a in B, ∫⁻ x, z * rateField v (fromOrigin t x) (a-t) *
        H (fromOrigin t x + Measure.dirac (a-t)) ∂P ∂μ := by
  intro P B
  have hm : Measurable (fun y : Space d => y-t) := measurable_id.sub measurable_const
  have ht : Measurable (fun ξ : Measure (Space d) => H (ξ.map (fun y => y-t))) :=
    hh.comp (Measure.measurable_map _ hm)
  have he := repulsive_window_insert μ hz hv hr (hs.preimage hm) ht
  refine Eq.trans ?_ (he.trans ?_)
  · apply lintegral_congr
    intro x
    rw [← translated_particles,Measure.map_apply hm hs]
    rfl
  · apply lintegral_congr
    intro a
    apply lintegral_congr
    intro x
    rw [← translated_particles,translated_rate hv,Measure.map_add _ _ hm,Measure.map_dirac hm]
    rfl

#print axioms translated_particles
#print axioms translated_rate
#print axioms translated_insert
end Paper2.Selection
end
