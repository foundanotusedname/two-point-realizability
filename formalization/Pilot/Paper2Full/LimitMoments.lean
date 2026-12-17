import Pilot.Paper2Full.ParticleDensity

/-! The limit law in the approximation theorem is assumed to have the
prescribed factorial moments. Translation invariance of that law is unused. -/
open MeasureTheory Set Paper3.PoissonPartition Paper3.PoissonMarked Paper2.PairProcess Paper2.Particles
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Limit
set_option maxHeartbeats 1700000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ}

def LimitMoments (P : Measure Ω) (Z : Ω → Measure (Space d)) (ρ : ℝ) (g : Space d → ℝ) : Prop :=
  0 ≤ ρ ∧ (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Measurable Z ∧
  (∀ᵐ z ∂P, IsLocallyFiniteMeasure (Z z)) ∧ (∀ᵐ z ∂P, counting (Z z)) ∧
  (∀ A, MeasurableSet A → (∫⁻ z, Z z A ∂P) = volume A * ENNReal.ofReal ρ) ∧
  ∀ w : Space d → Space d → ℝ≥0∞, Measurable (Function.uncurry w) →
    AEMeasurable (fun z => indexedTwo (Z z) w) P ∧
    (∫⁻ z, indexedTwo (Z z) w ∂P) = ∫⁻ x, ∫⁻ y, w x y * ENNReal.ofReal (ρ^2 * g (x-y))

theorem forget_stationarity (h : HasMoments P Z ρ g) : LimitMoments P Z ρ g := by
  obtain ⟨hr,hn,hg,hm,hl,hc,_,hf,h2⟩ := h
  exact ⟨hr,hn,hg,hm,hl,hc,hf,h2⟩

structure LimitTests (P : Measure Ω) (Z : Ω → Measure (Space d)) (ρ : ℝ) (g : Space d → ℝ) : Prop where
  intensity_nonneg : 0 ≤ ρ
  measurable : Measurable Z
  simple : ∀ᵐ z ∂P, ∃ S : Set (Space d), S.Countable ∧ Z z = Measure.count.restrict S
  first : ∀ A, MeasurableSet A → (∫⁻ z, Z z A ∂P) = volume A * ENNReal.ofReal ρ
  second : ∀ w : Space d → Space d → ℝ≥0∞, Measurable (Function.uncurry w) →
    AEMeasurable (fun z => factorialTwo (Z z) w) P ∧
    (∫⁻ z, factorialTwo (Z z) w ∂P) = ∫⁻ x, ∫⁻ y, w x y * ENNReal.ofReal (ρ^2 * g (x-y))

theorem tests_of_limit [NeZero d] (h : LimitMoments P Z ρ g) : LimitTests P Z ρ g := by
  obtain ⟨hr,_,_,hm,_,hc,hf,h2⟩ := h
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
  refine ⟨hr,hm,hsimple,hf,?_⟩
  intro w hw
  have he : (fun z => indexedTwo (Z z) w) =ᵐ[P] fun z => factorialTwo (Z z) w := by
    filter_upwards [hsimple] with z hz'
    obtain ⟨_,_,e⟩ := hz'
    exact simple_indexed e w
  obtain ⟨hm',hv⟩ := h2 w hw
  exact ⟨hm'.congr he,(lintegral_congr_ae he.symm).trans hv⟩

#print axioms forget_stationarity
#print axioms tests_of_limit
end Paper2.Limit
end
