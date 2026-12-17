import Pilot.Paper2Full.RadialResampling
import Pilot.Paper2Full.RadialView
import Pilot.Paper2Full.WindowRate

/-!
# Finite tuple lift of a resampled window

The lifted tuple counts all points in the window, including multiplicities.
Integrating the normalized conditional law over the exterior gives a probability
measure on the disjoint union of the finite ordered tuple spaces.
-/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper2.Selection Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3400000
variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]

theorem tuple_kernel_measurable (μ : Measure E) [SigmaFinite μ] (z : ℝ≥0∞)
    {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hu : Measurable (Function.uncurry U)) (hk : Measurable (Function.uncurry K)) :
    Measurable (fun η => law μ z (U η) K) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let H : Box E → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hh : Measurable H := measurable_const.indicator hA
  let G : ∀ n : ℕ, (Fin n → E) → ℝ≥0∞ := fun n x => H ⟨n,x⟩
  have hg (n : ℕ) : Measurable (G n) := hh.comp (stratum_meas n)
  have he (η : Measure E) : law μ z (U η) K A = FiniteGNZ.average μ z (U η) K G := by
    rw [← lintegral_indicator_one hA]
    exact law_integral μ z (hu.comp (measurable_const.prodMk measurable_id)) hk hg
  simp only [he,FiniteGNZ.average]
  refine (partition_family_meas μ z hu hk).inv.mul (Measurable.ennreal_tsum fun n => ?_)
  exact measurable_const.mul (((Paper2.Canonical.weight_family_meas hu hk n).mul
    ((hg n).comp measurable_snd)).lintegral_prod_right' (ν:=tuples μ n))

theorem tuple_restrict_fill (μ : Measure E) [SigmaFinite μ] {s : Set E} (hs : MeasurableSet s)
    (η : Measure E) (n : ℕ) :
    ∀ᵐ x ∂tuples (μ.restrict s) n, (fill (η.restrict sᶜ) x).restrict s = fill 0 x := by
  have hi (i : Fin n) : ∀ᵐ x ∂tuples (μ.restrict s) n, x i ∈ s :=
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => μ.restrict s) (i:=i)).eventually (ae_restrict_mem hs)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  ext A hA
  rw [Measure.restrict_apply hA,fill,Measure.add_apply,Measure.restrict_apply (hA.inter hs),
    show A ∩ s ∩ sᶜ = ∅ by ext y; simp [and_assoc],measure_empty,zero_add,fill,zero_add,
    Measure.finset_sum_apply,Measure.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.dirac_apply' _ (hA.inter hs),Measure.dirac_apply' _ hA]
  simp only [indicator,mem_inter_iff,hx i,and_true]

theorem tuple_marginal_with_law (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Measure E)
    (hm : Measurable Z) (μ : Measure E) [SigmaFinite μ] {s : Set E} (hs : MeasurableSet s)
    {z : ℝ≥0∞} {U V : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hv : Measurable (Function.uncurry V)) (hk : Measurable (Function.uncurry K))
    (he : ∀ᵐ ω ∂P, V ((Z ω).restrict sᶜ) = U ((Z ω).restrict sᶜ))
    (hd : Resamples P Z s (μ.restrict s) z U K) :
    ∃ B : Measure (Box E), IsProbabilityMeasure B ∧
      (∀ H : Box E → ℝ≥0∞, Measurable H →
        (∫⁻ x, H x ∂B) = ∫⁻ ω, ∫⁻ x, H x ∂law (μ.restrict s) z (U ((Z ω).restrict sᶜ)) K ∂P) ∧
      B.map (fun x => fill 0 x.2) = (P.map Z).map (fun ξ => ξ.restrict s) := by
  let T (ω : Ω) := law (μ.restrict s) z (V ((Z ω).restrict sᶜ)) K
  have ht : Measurable T := (tuple_kernel_measurable (μ.restrict s) z hv hk).comp
    ((exterior_map_meas hs).comp hm)
  have hp : IsProbabilityMeasure (P.bind T) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ ht.aemeasurable]
    refine (lintegral_congr_ae (g:=fun _ => 1) ?_).trans (by simp)
    filter_upwards [he,hd.1] with ω hω hpart
    have hfinite : partition (μ.restrict s) z (V ((Z ω).restrict sᶜ)) K ≠ ∞ := by rwa [hω]
    haveI : IsProbabilityMeasure (T ω) := law_probability _
      (hv.comp (measurable_const.prodMk measurable_id)) hk hfinite
    exact measure_univ
  have hres : Measurable (fun ξ : Measure E => ξ.restrict s) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.restrict_apply hA]
    exact Measure.measurable_coe (hA.inter hs)
  have hfill : Measurable (fun x : Box E => fill 0 x.2) := by
    rw [measurable_iff_comap_le]
    apply le_iInf
    intro n
    rw [← measurable_iff_le_map,measurable_iff_comap_le,MeasurableSpace.comap_comp]
    exact (fill_meas (0 : Measure E) n).comap_le
  refine ⟨P.bind T,hp,?_,?_⟩
  · intro H hH
    rw [Measure.lintegral_bind ht.aemeasurable hH.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [he] with ω hω
    dsimp only [T]
    rw [hω]
  ext A hA
  let H : Measure E → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hh : Measurable H := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA,← lintegral_indicator_one hA]
  change (∫⁻ ξ, H ξ ∂(P.bind T).map (fun x => fill 0 x.2)) = ∫⁻ ξ, H ξ ∂(P.map Z).map (fun ξ => ξ.restrict s)
  have hfillH : Measurable (fun x : Box E => H (fill 0 x.2)) := hh.comp hfill
  have hresH : Measurable (fun ξ : Measure E => H (ξ.restrict s)) := hh.comp hres
  rw [lintegral_map hh hfill,Measure.lintegral_bind ht.aemeasurable hfillH.aemeasurable,
    lintegral_map hh hres,lintegral_map hresH hm,
    hd.2 (fun ξ => H (ξ.restrict s)) (hh.comp hres)]
  apply lintegral_congr_ae
  filter_upwards [he] with ω hω
  have hvω : Measurable (V ((Z ω).restrict sᶜ)) := hv.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ p, H (fill 0 p.2) ∂law (μ.restrict s) z (V ((Z ω).restrict sᶜ)) K) = _
  rw [law_integral _ z hvω hk (G:=fun _ x => H (fill 0 x)) (fun n => hh.comp (fill_meas _ n)),hω]
  unfold FiniteGNZ.average
  apply congrArg (fun t => (partition (μ.restrict s) z (U ((Z ω).restrict sᶜ)) K)⁻¹ * t)
  apply tsum_congr
  intro n
  apply congrArg (fun t => coeff z n * t)
  apply lintegral_congr_ae
  filter_upwards [tuple_restrict_fill μ hs (Z ω) n] with x hx
  rw [hx]

theorem tuple_marginal (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Measure E)
    (hm : Measurable Z) (μ : Measure E) [SigmaFinite μ] {s : Set E} (hs : MeasurableSet s)
    {z : ℝ≥0∞} {U V : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hv : Measurable (Function.uncurry V)) (hk : Measurable (Function.uncurry K))
    (he : ∀ᵐ ω ∂P, V ((Z ω).restrict sᶜ) = U ((Z ω).restrict sᶜ))
    (hd : Resamples P Z s (μ.restrict s) z U K) :
    ∃ B : Measure (Box E), IsProbabilityMeasure B ∧
      B.map (fun x => fill 0 x.2) = (P.map Z).map (fun ξ => ξ.restrict s) := by
  obtain ⟨B,hB,_,hb⟩ := tuple_marginal_with_law P Z hm μ hs hv hk he hd
  exact ⟨B,hB,hb⟩

#print axioms tuple_marginal_with_law
#print axioms tuple_kernel_measurable
#print axioms tuple_restrict_fill
#print axioms tuple_marginal
end Paper2.Period
