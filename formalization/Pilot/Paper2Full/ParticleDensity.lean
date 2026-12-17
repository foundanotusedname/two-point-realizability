import Pilot.Paper2Full.ParticlePairs

/-! An absolutely continuous second factorial measure forces simplicity,
even when several particles at the same site are allowed initially. -/
open MeasureTheory Set Paper3.PoissonPartition Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Particles
set_option maxHeartbeats 1500000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ}

def HasMoments (P : Measure Ω) (Z : Ω → Measure (Space d)) (ρ : ℝ) (g : Space d → ℝ) : Prop :=
  0 ≤ ρ ∧ (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Measurable Z ∧
  (∀ᵐ z ∂P, IsLocallyFiniteMeasure (Z z)) ∧ (∀ᵐ z ∂P, counting (Z z)) ∧
  (∀ v : Space d, P.map (fun z => (Z z).map (fun x => v+x)) = P.map Z) ∧
  (∀ A, MeasurableSet A → (∫⁻ z, Z z A ∂P) = volume A * ENNReal.ofReal ρ) ∧
  ∀ w : Space d → Space d → ℝ≥0∞, Measurable (Function.uncurry w) →
    AEMeasurable (fun z => indexedTwo (Z z) w) P ∧
    (∫⁻ z, indexedTwo (Z z) w ∂P) = ∫⁻ x, ∫⁻ y, w x y * ENNReal.ofReal (ρ^2 * g (x-y))

theorem moments_of_pair (h : IsPair P Z ρ g) : HasMoments P Z ρ g := by
  refine ⟨h.intensity_nonneg,h.corr_nonneg,h.corr_measurable,h.measurable,h.locallyFinite,
    ?_,h.stationary,h.first,?_⟩
  · filter_upwards [h.simple] with z hz
    obtain ⟨S,hS,he⟩ := hz
    rw [he]
    exact count_restricted S hS
  · intro w hw
    have he : (fun z => indexedTwo (Z z) w) =ᵐ[P] fun z => factorialTwo (Z z) w := by
      filter_upwards [h.simple] with z hz
      obtain ⟨_,_,e⟩ := hz
      exact simple_indexed e w
    obtain ⟨hm,hv⟩ := h.second w hw
    exact ⟨hm.congr he.symm,(lintegral_congr_ae he).trans hv⟩

theorem pair_of_moments [NeZero d] (h : HasMoments P Z ρ g) : IsPair P Z ρ g := by
  obtain ⟨hr,hn,hg,hm,hl,hc,hs,hf,h2⟩ := h
  let D : Space d → Space d → ℝ≥0∞ := fun x y => if x = y then 1 else 0
  have hd : Measurable (Function.uncurry D) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const measurable_const
  obtain ⟨hD,eD⟩ := h2 D hd
  have hz : (∫⁻ z, indexedTwo (Z z) D ∂P) = 0 := by
    rw [eD]
    have he (x : Space d) : (∫⁻ y, D x y * ENNReal.ofReal (ρ^2 * g (x-y))) = 0 := by
      have ha : ∀ᵐ y ∂volume, y ≠ x := by simp [ae_iff]
      refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) lintegral_zero
      filter_upwards [ha] with y hy
      simp [D,Ne.symm hy]
    simp only [he,lintegral_zero]
  have hsimple : ∀ᵐ z ∂P, ∃ S : Set (Space d), S.Countable ∧ Z z = Measure.count.restrict S := by
    filter_upwards [hc,(lintegral_eq_zero_iff' hD).mp hz] with z hc' he
    apply no_multiplicity hc'
    change indexedTwo (Z z) D = 0 at he
    unfold indexedTwo at he
    simpa only [D,if_true,mul_one] using (add_eq_zero.mp he).2
  refine ⟨hr,hn,hg,hm,hl,hsimple,hs,hf,?_⟩
  intro w hw
  have he : (fun z => indexedTwo (Z z) w) =ᵐ[P] fun z => factorialTwo (Z z) w := by
    filter_upwards [hsimple] with z hz'
    obtain ⟨_,_,e⟩ := hz'
    exact simple_indexed e w
  obtain ⟨hm',hv⟩ := h2 w hw
  exact ⟨hm'.congr he,(lintegral_congr_ae he.symm).trans hv⟩

#print axioms moments_of_pair
#print axioms pair_of_moments
end Paper2.Particles
end
