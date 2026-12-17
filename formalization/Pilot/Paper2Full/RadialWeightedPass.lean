import Pilot.Paper2Full.RadialCapError

/-! Comparing a converging sequence of expected local counts with a
continuous statistic on the limit law. Both inequalities are proved via
bounded caps. Only the upper approximation needs a uniform moment bound. -/
open Set MeasureTheory Filter
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2100000
variable {X : Type} [MeasurableSpace X]

theorem lower_cap_comparison (P : ℕ → Measure X) (Q : Measure X) {F : X → ℝ≥0∞}
    (hf : Measurable F) {l : ℝ≥0∞} {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 l))
    (hb : ∀ n, (∫⁻ x, F x ∂P n) ≤ a n)
    (hw : ∀ k : ℕ, Tendsto (fun n => ∫⁻ x, min (F x) ((k:ℝ≥0∞)+1) ∂P n) atTop
      (𝓝 (∫⁻ x, min (F x) ((k:ℝ≥0∞)+1) ∂Q))) : (∫⁻ x, F x ∂Q) ≤ l := by
  let G (k : ℕ) (x : X) := min (F x) ((k:ℝ≥0∞)+1)
  have hm (k : ℕ) : Measurable (G k) := hf.min measurable_const
  have hmono : Monotone G := by
    intro i j hij x
    exact min_le_min le_rfl (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  have he (x : X) : F x = ⨆ k, G k x := by
    apply le_antisymm _ (iSup_le fun k => min_le_left _ _)
    apply le_of_not_gt
    intro h
    have ht : (⨆ k, G k x) ≠ ∞ := (lt_of_lt_of_le h le_top).ne
    obtain ⟨k,hk⟩ := exists_nat_gt (⨆ j, G j x).toReal
    have hlt : (⨆ j, G j x) < (k:ℝ≥0∞) :=
      (ENNReal.toReal_lt_toReal ht (ENNReal.natCast_ne_top k)).mp (by rwa [ENNReal.toReal_natCast])
    exact (not_lt_of_ge (le_iSup (fun j => G j x) k)) (lt_min h (hlt.trans_le (le_add_right le_rfl)))
  have heq : F = fun x => ⨆ k, G k x := funext he
  rw [heq]
  rw [lintegral_iSup hm hmono]
  exact iSup_le fun k => le_of_tendsto_of_tendsto' (hw k) ha fun n =>
    (lintegral_mono (fun x => min_le_left (F x) ((k:ℝ≥0∞)+1))).trans (hb n)

theorem upper_cap_comparison (P : ℕ → Measure X) (Q : Measure X) {F : X → ℝ≥0∞}
    (hf : Measurable F) {l : ℝ≥0∞} {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 l))
    (hb : ∀ n, a n ≤ ∫⁻ x, F x ∂P n) {B : ℝ≥0∞} (ht : B ≠ ∞)
    (h4 : ∀ n, (∫⁻ x, (F x)^4 ∂P n) ≤ B)
    (hw : ∀ k : ℕ, Tendsto (fun n => ∫⁻ x, min (F x) ((k:ℝ≥0∞)+1) ∂P n) atTop
      (𝓝 (∫⁻ x, min (F x) ((k:ℝ≥0∞)+1) ∂Q))) : l ≤ ∫⁻ x, F x ∂Q := by
  have hh (k : ℕ) : l ≤ (∫⁻ x, F x ∂Q) + ((k:ℝ≥0∞)+1)⁻¹ * B := by
    have hr : 1 ≤ (k:ℝ≥0∞)+1 := le_add_left le_rfl
    have htop : (k:ℝ≥0∞)+1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
    have h := (hw k).add (tendsto_const_nhds (x:=((k:ℝ≥0∞)+1)⁻¹ * B))
    refine le_trans (le_of_tendsto_of_tendsto' ha h ?_) (add_le_add (lintegral_mono (fun x => min_le_left _ _)) le_rfl)
    exact fun n => (hb n).trans (cap_integral hf (h4 n) hr htop)
  have hi : Tendsto (fun k : ℕ => (k:ℝ≥0∞)+1) atTop (𝓝 ∞) := by
    apply tendsto_order.2
    refine ⟨?_,fun b hb => False.elim ((not_lt_of_ge le_top) hb)⟩
    intro b hb
    obtain ⟨n,hn⟩ := exists_nat_gt b.toReal
    filter_upwards [eventually_ge_atTop n] with k hk
    have h : b < (k:ℝ≥0∞) := (ENNReal.toReal_lt_toReal hb.ne (ENNReal.natCast_ne_top k)).mp
      (by rw [ENNReal.toReal_natCast]; exact hn.trans_le (Nat.cast_le.mpr hk))
    exact h.trans_le (le_add_right le_rfl)
  have he : Tendsto (fun k : ℕ => ((k:ℝ≥0∞)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [ENNReal.inv_top] using ENNReal.tendsto_inv_iff.mpr hi
  have he' : Tendsto (fun k : ℕ => ((k:ℝ≥0∞)+1)⁻¹ * B) atTop (𝓝 (0 * B)) :=
    ((ENNReal.continuous_mul_const ht).tendsto 0).comp he
  have h := (tendsto_const_nhds (x:=(∫⁻ x, F x ∂Q))).add he'
  rw [zero_mul,add_zero] at h
  exact ge_of_tendsto h (Eventually.of_forall hh)

#print axioms lower_cap_comparison
#print axioms upper_cap_comparison
end Paper2.Selection
end
