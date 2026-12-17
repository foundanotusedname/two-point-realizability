import Pilot.Paper2Full.RadialLimitCount
import Pilot.Paper2Full.RadialGNZLaw
import Pilot.Paper2Full.BoltzmannCampbell
import Pilot.Paper2Full.PeriodCountingLaw

/-!
# The DLR equation on the law of counting measures

The insertion equation passes to the law by evaluating the insertion field
at a fixed site. Integer window counts then recover the full specification.
-/
open MeasureTheory Set Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Selection
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3400000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem coordinate_law_resamples (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ u, ∀ K : Set (Fin d → ℝ), IsCompact K → (X u ∩ K).Finite)
    (hm : Measurable (fun u => (coordinateConfig (X u) (hx u)).val))
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {s : Set (Space d)} (hs : MeasurableSet s)
    (hb : Bornology.IsBounded s)
    (hd : Resamples P (fun u => (coordinateConfig (X u) (hx u)).val) s (volume.restrict s) z
      (field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)) (repulsion v)) :
    Resamples (P.map (fun u => (coordinateConfig (X u) (hx u)).val)) id s (volume.restrict s) z
      (field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)) (repulsion v) := by
  let Z (u : Ω) := (coordinateConfig (X u) (hx u)).val
  have hl : ∀ᵐ u ∂P, IsLocallyFiniteMeasure (Z u) :=
    ae_of_all _ fun u => (coordinateConfig (X u) (hx u)).property
  have hsimple : ∀ᵐ u ∂P, ∃ S : Set (Space d), S.Countable ∧ Z u = Measure.count.restrict S :=
    ae_of_all _ fun u => ⟨_,locally_countable (euclidean_finite (X u) (hx u)),rfl⟩
  refine mapped_radial_resamples P hm hl hsimple hs hb.isCompact_closure subset_closure hv hr hz ?_
  intro G hg
  let p (x y : Space d) := ENNReal.ofReal (v (x-y))
  let q (_ _ : Space d) : ℝ≥0∞ := 0
  have hp : Measurable (Function.uncurry p) :=
    (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hq : Measurable (Function.uncurry q) := measurable_const
  have hsp (a b : Space d) : p a b = p b a := congrArg ENNReal.ofReal (hr _ _ (norm_sub_rev _ _))
  let F (a : Space d) (ξ : Measure (Space d)) := s.indicator (fun _ => G ξ) a
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun t : Space d × Measure (Space d) => s.indicator (fun _ => G t.2) t.1)
    exact Measurable.ite (hs.preimage measurable_fst) (hg.comp measurable_snd) measurable_const
  have ho : ∀ a ∉ s, ∀ ξ, F a ξ = 0 := fun _ ha _ => indicator_of_not_mem ha _
  have he := boltzmann_campbell (P:=P) (Z:=Z) (z:=z) hm hl hs hp hq hsp (fun _ _ => rfl) hd hF ho
  have hlhs (ξ : Measure (Space d)) : (∫⁻ a, F a ξ ∂ξ) = ξ s * G ξ := by
    unfold F
    rw [lintegral_indicator_const hs,mul_comm]
  have htest : Measurable (fun ξ : Measure (Space d) => ξ s * G ξ) := (Measure.measurable_coe hs).mul hg
  rw [lintegral_map htest hm]
  simp only [hlhs] at he
  refine he.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem hs] with a ha
  have ht : Measurable (fun ξ : Measure (Space d) => z * field p q ξ a * G (ξ + Measure.dirac a)) :=
    (measurable_const.mul (window_field_measurable hv a)).mul (hg.comp (measurable_id.add measurable_const))
  simp only [F,indicator_of_mem ha]
  exact (lintegral_map ht hm).symm

#print axioms coordinate_law_resamples
end Paper2.Period
