import Pilot.Paper2Full.SaturationExtrema

/-! Expectations on the full orbit, including tests which need no a priori
bound outside this orbit. The endpoints are attained by actual orientations. -/
open TopologicalSpace Set Matrix Filter Metric MeasureTheory Paper2.Period
open scoped Topology Classical
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 2400000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Set (Fin d → ℝ)}

theorem saturation_expectation [Nonempty (Fin d)] [Nonempty (Fin m)] (hv : generic V)
    (hZ : Measurable (fun ω => Measure.count.restrict (X ω)))
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Measure.count.restrict (X ω)).map (v + ·)) =
      P.map (fun ω => Measure.count.restrict (X ω)))
    (hsupp : ∀ᵐ ω ∂P, supported V (X ω))
    (he : intensity P (fun ω => Measure.count.restrict (X ω)) = density V)
    (F : Set (Fin d → ℝ) → ℝ) (hc : ContinuousOn (fun z => F (orbitAt V z)) (params d)) :
    Integrable (fun ω => F (X ω)) P ∧ ∃ A ∈ rotations d, ∃ B ∈ rotations d,
      (∀ Q ∈ rotations d, phaseMean F V Q ∈ Icc (phaseMean F V A) (phaseMean F V B)) ∧
      (∫ ω, F (X ω) ∂P) ∈ Icc (phaseMean F V A) (phaseMean F V B) := by
  obtain ⟨M,hM⟩ := (params_compact d).exists_bound_of_continuousOn hc
  obtain ⟨A,hA,B,hB,hAB⟩ := phase_extrema hc
  let H := fun Y : Set (Fin d → ℝ) => readRecord V F (record Y)
  let G := fun μ : Measure (Fin d → ℝ) => readRecord V F
    (fun i => measureProbe (denseSeq (Fin d → ℝ) i) μ)
  have hread := readRecord_measurable hv hc
  have hG : Measurable G := hread.comp (measurable_pi_lambda _ fun _ => measureProbe_measurable _)
  have hrep (Y : Set (Fin d → ℝ)) : G (Measure.count.restrict Y) = H Y := by
    exact congrArg (readRecord V F) (funext fun i : ℕ =>
      measureProbe_count Y (denseSeq (Fin d → ℝ) i))
  have hb (Y : Set (Fin d → ℝ)) : |H Y| ≤ max M 0 := by
    unfold H readRecord
    split
    · rename_i h
      rw [← Real.norm_eq_abs]
      exact (hM _ (Classical.choose_spec h).1).trans (le_max_left _ _)
    · rw [abs_zero]
      exact le_max_right _ _
  have hg : Measurable (Function.uncurry fun ω x => H (view (X ω) x)) := by
    exact hread.comp (measurable_pi_lambda _ fun i => probe_joint hZ (denseSeq (Fin d → ℝ) i))
  have hcopy (Q : Matrix (Fin d) (Fin d) ℝ) (hq : Qᵀ * Q = 1) (b : Fin d → ℝ) :
      H (copySet V Q b) = F (copySet V Q b) := by
    obtain ⟨u,hu,h⟩ := reduce_copy hv hq b
    rw [h]
    exact readRecord_eq hv F (z:=(Q,u)) ⟨hq,hu⟩
  have hmeas (Q : Matrix (Fin d) (Fin d) ℝ) : Measurable (fun b => H (copySet V Q b)) := by
    refine hread.comp (measurable_pi_lambda (fun b => record (copySet V Q b)) ?_)
    intro i
    have h (b : Fin d → ℝ) : record (copySet V Q b) i =
        probe (copySet V Q 0) (-b + denseSeq (Fin d → ℝ) i) := by
      rw [← probe_view,view_copy,zero_sub,neg_neg]
      rfl
    simp only [h]
    exact ((continuous_probe _).comp (continuous_neg.add continuous_const)).measurable
  have hfull := saturation_support hv hZ hs hsupp he
  have heq : (fun ω => F (X ω)) =ᵐ[P] fun ω => H (X ω) := by
    filter_upwards [hfull] with ω hω
    obtain ⟨z,hz,he'⟩ := hω
    rw [he']
    exact (readRecord_eq hv F hz).symm
  have hh : Measurable (fun ω => H (X ω)) := by
    simp_rw [← hrep]
    exact hG.comp hZ
  have hi : Integrable (fun ω => H (X ω)) P := by
    apply (integrable_const (max M 0)).mono' hh.aestronglyMeasurable
    exact ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hb _)
  refine ⟨hi.congr heq.symm,A,hA,B,hB,hAB,?_⟩
  rw [integral_congr_ae heq]
  have hinv := view_stationary hv hZ hs hsupp H G hG (fun Y _ => hrep Y)
  refine spatial_interval (k:=id) hg (fun _ _ => hb _) hinv ?_
  filter_upwards [hfull] with ω hω
  obtain ⟨⟨Q,u⟩,⟨hq,hu⟩,he'⟩ := hω
  have hp : phaseMean H V Q = phaseMean F V Q := by
    unfold phaseMean
    exact integral_congr_ae (ae_of_all _ fun _ => hcopy Q hq _)
  refine ⟨phaseMean F V Q,hAB Q hq,?_⟩
  rw [he',← hp]
  exact view_average hv hq H (hmeas Q) (fun _ => hb _) _

#print axioms saturation_expectation
end Paper2.Saturation
end
