import Pilot.Paper2Full.CanonicalUpdate
import Pilot.Paper2Full.WindowCampbell

/-! Use a single globally measurable statistic, valid on locally finite
configurations, for both the input process and the resampling strata. -/
open Paper2.Rare
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2100000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ} {p q : Space d → ℝ≥0∞}
  {s : Set (Space d)} {N : Ω → ℕ}

theorem measurable_forbidden (hp : Measurable p) :
    ∃ G : Measure (Space d) → ℝ≥0∞, Measurable G ∧ ∀ ξ, IsLocallyFiniteMeasure ξ →
      G ξ = factorialTwo ξ (fun a b => if p (a-b) = ∞ then 1 else 0) := by
  let w := fun a b : Space d => if a = b then (0 : ℝ≥0∞) else if p (a-b) = ∞ then 1 else 0
  have hw : Measurable (Function.uncurry w) := Measurable.ite
    (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
    (Measurable.ite ((hp.comp (measurable_fst.sub measurable_snd)) (measurableSet_singleton ∞))
      measurable_const measurable_const)
  obtain ⟨V,hV,eV⟩ := measurable_version (measurable_fst (α:=Measure (Space d)) (β:=Space d))
    (f:=fun t y => w t.2 y) (hw.comp (measurable_fst.snd.prodMk measurable_snd))
  obtain ⟨G,hG,eG⟩ := measurable_version (measurable_id (α:=Measure (Space d)))
    (f:=fun ξ x => V (ξ,x)) hV
  refine ⟨G,hG,?_⟩
  intro ξ hξ
  rw [eG _ hξ]
  apply lintegral_congr
  intro x
  rw [eV (ξ,x) hξ]
  apply lintegral_congr
  intro y
  by_cases hxy : x = y <;> by_cases ht : p (x-y) = ∞ <;> simp [w,hxy,ht]

omit [IsProbabilityMeasure P] in
theorem no_forbidden_update (h : IsPair P Z ρ g) (hp : Measurable p) (hq : Measurable q)
    (hs : ∀ a, p (-a) = p a) (hS : MeasurableSet s) (hu : CanonicalUpdate P Z p q s N) :
    (∫⁻ ω, factorialTwo (Z ω) (forbidden p s) ∂P) = 0 := by
  obtain ⟨G,hG,eG⟩ := measurable_forbidden hp
  have hl (ω) (hω : IsLocallyFiniteMeasure (Z ω)) (b : Set (Space d)) :
      IsLocallyFiniteMeasure ((Z ω).restrict b) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨D,hD,hf⟩ := (Z ω).finiteAt_nhds x
    exact ⟨D,hD,lt_of_le_of_lt (Measure.restrict_le_self (s:=b) D) hf⟩
  refine Eq.trans ?_ ((hu.2.2 G hG).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [h.locallyFinite] with ω hω
    rw [restricted_pairs hS,eG _ (hl ω hω s)]
  · refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) lintegral_zero
    filter_upwards [h.locallyFinite,hu.2.1] with ω hω hcount
    haveI : IsLocallyFiniteMeasure ((Z ω).restrict sᶜ) := hl ω hω _
    refine Eq.trans ?_ (forbidden_count_zero hp hq hs ((Z ω).restrict sᶜ) (N ω) hcount.2.2)
    apply lintegral_congr
    intro x
    exact eG _ (fill_finite (by infer_instance) x)

omit [IsProbabilityMeasure P] in
theorem potential_finite_ae (h : IsPair P Z ρ g) (hr : 0 < ρ) (hg : ∀ u, 0 < g u)
    (hp : Measurable p) (hq : Measurable q) (hs : ∀ a, p (-a) = p a)
    (hu : ∀ n : ℕ, ∃ N, CanonicalUpdate P Z p q (cube d (2*((n : ℝ)+1))) N) :
    ∀ᵐ u ∂volume, p u ≠ ∞ := by
  apply no_forbidden_sites hr h hg hp
  intro n
  obtain ⟨N,hN⟩ := hu n
  exact no_forbidden_update h hp hq hs (cube_open _).measurableSet hN

#print axioms measurable_forbidden
#print axioms no_forbidden_update
#print axioms potential_finite_ae
end Paper2.Canonical
end
