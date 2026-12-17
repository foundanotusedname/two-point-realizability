import Pilot.Paper2Full.RadialCompactMoment

/-! Truncating nonnegative observables under a uniform fourth moment.
The limit law needs no separate moment assumption for a lower bound. -/
open Set MeasureTheory Filter Paper3.PoissonMarked
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2100000
variable {X : Type} [MeasurableSpace X]

theorem cap_pointwise (a R : ℝ≥0∞) (hr : 1 ≤ R) (ht : R ≠ ∞) :
    a ≤ min a R + R⁻¹ * a^4 := by
  rcases le_total a R with h|h
  · rw [min_eq_left h]
    exact le_add_right le_rfl
  refine le_trans ?_ (le_add_left le_rfl)
  rw [← ENNReal.div_eq_inv_mul,ENNReal.le_div_iff_mul_le (Or.inl (zero_lt_one.trans_le hr).ne') (Or.inl ht)]
  calc
    a * R ≤ a * a := mul_le_mul' le_rfl h
    _ = a^2 := (sq a).symm
    _ ≤ a^4 := pow_le_pow_right₀ (hr.trans h) (by decide)

theorem cap_integral {μ : Measure X} {F : X → ℝ≥0∞} (hf : Measurable F)
    {B : ℝ≥0∞} (h4 : (∫⁻ x, (F x)^4 ∂μ) ≤ B) {R : ℝ≥0∞} (hr : 1 ≤ R) (ht : R ≠ ∞) :
    (∫⁻ x, F x ∂μ) ≤ (∫⁻ x, min (F x) R ∂μ) + R⁻¹ * B := by
  refine (lintegral_mono fun x => cap_pointwise (F x) R hr ht).trans ?_
  rw [lintegral_add_left (hf.min measurable_const),lintegral_const_mul _ (hf.pow_const 4)]
  exact add_le_add le_rfl (mul_le_mul' le_rfl h4)

theorem cap_pass_lower (P : ℕ → Measure X) (Q : Measure X) {F : X → ℝ≥0∞} (hf : Measurable F)
    {B : ℝ≥0∞} (hb : B ≠ ∞) (h4 : ∀ n, (∫⁻ x, (F x)^4 ∂P n) ≤ B)
    {a : ℝ≥0∞} {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (hl : ∀ n, a ≤ (∫⁻ x, F x ∂P n) + e n)
    (hw : ∀ k : ℕ, Tendsto (fun n => ∫⁻ x, min (F x) ((k:ℝ≥0∞)+1) ∂P n) atTop
      (𝓝 (∫⁻ x, min (F x) ((k:ℝ≥0∞)+1) ∂Q))) : a ≤ ∫⁻ x, F x ∂Q := by
  have hh (k : ℕ) : a ≤ (∫⁻ x, F x ∂Q) + ((k:ℝ≥0∞)+1)⁻¹ * B := by
    let R : ℝ≥0∞ := (k:ℝ≥0∞)+1
    have hr : 1 ≤ R := le_add_left le_rfl
    have ht : R ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
    have h := ((hw k).add (tendsto_const_nhds (x:=R⁻¹ * B))).add he
    rw [add_zero] at h
    refine le_trans (ge_of_tendsto h ?_) (add_le_add (lintegral_mono (fun x => min_le_left (F x) R)) le_rfl)
    exact Eventually.of_forall fun n => (hl n).trans (add_le_add (cap_integral hf (h4 n) hr ht) le_rfl)
  have htop : Tendsto (fun k : ℕ => (k:ℝ≥0∞)+1) atTop (𝓝 ∞) := by
    apply tendsto_order.2
    refine ⟨?_,fun b hb => False.elim ((not_lt_of_ge le_top) hb)⟩
    intro b hb
    obtain ⟨n,hn⟩ := exists_nat_gt b.toReal
    filter_upwards [eventually_ge_atTop n] with k hk
    have hh : b < (k:ℝ≥0∞) := (ENNReal.toReal_lt_toReal hb.ne (ENNReal.natCast_ne_top k)).mp
      (by rw [ENNReal.toReal_natCast]; exact hn.trans_le (Nat.cast_le.mpr hk))
    exact hh.trans_le (le_add_right le_rfl)
  have h0 : Tendsto (fun k : ℕ => ((k:ℝ≥0∞)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [ENNReal.inv_top] using (ENNReal.tendsto_inv_iff.mpr htop)
  have hm : Tendsto (fun k : ℕ => ((k:ℝ≥0∞)+1)⁻¹ * B) atTop (𝓝 (0 * B)) := by
    have hc : Continuous (fun x : ℝ≥0∞ => x * B) := ENNReal.continuous_mul_const hb
    exact (hc.tendsto _).comp h0
  have h := (tendsto_const_nhds (x:=(∫⁻ x, F x ∂Q))).add hm
  rw [zero_mul,add_zero] at h
  exact ge_of_tendsto h (Eventually.of_forall hh)

theorem compact_observable_fourth {d : ℕ} {K : Set (Space d)} (hk : IsCompact K)
    {f : Space d → ℝ≥0∞} {C : ℝ≥0∞} (hc : C ≠ ∞) (hf : ∀ y, f y ≤ C)
    (hs : ∀ y, f y ≠ 0 → y ∈ K) (P : Measure (Measure (Space d)))
    {B : ℝ≥0∞} (h : (∫⁻ ξ, (ξ K)^4 ∂P) ≤ B) :
    (∫⁻ ξ, (∫⁻ x, f x ∂ξ)^4 ∂P) ≤ C^4 * B := by
  have hb (ξ : Measure (Space d)) : (∫⁻ x, f x ∂ξ) ≤ C * ξ K := by
    calc
      _ ≤ ∫⁻ x, K.indicator (fun _ => C) x ∂ξ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx]
          exact hf x
        · rw [indicator_of_not_mem hx, show f x = 0 from Classical.byContradiction fun hne => hx (hs x hne)]
      _ = _ := by rw [lintegral_indicator hk.measurableSet, setLIntegral_const]
  refine le_trans ?_ (mul_le_mul' (le_refl (C^4)) h)
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
  exact lintegral_mono fun ξ => (pow_le_pow_left' (hb ξ) 4).trans_eq (mul_pow _ _ _)

#print axioms cap_pointwise
#print axioms cap_integral
#print axioms cap_pass_lower
#print axioms compact_observable_fourth
end Paper2.Selection
end
