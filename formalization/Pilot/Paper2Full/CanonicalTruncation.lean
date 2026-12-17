import Pilot.Paper2Full.CanonicalEscape

/-! Infinite mass of a bounded nonnegative potential forces its sum over
particles to be infinite almost surely. The tests are genuine spatial
truncations and do not require stationarity beyond the factorial moments. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p : Space d → ℝ≥0∞}

theorem large_test (hp : Measurable p) (hb : ∀ x, p x ≤ 1) (hi : (∫⁻ x, p x) = ∞)
    (a : ℝ) (ha : 0 ≤ a) : ∃ f : Space d → ℝ, Measurable f ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x ≤ 1) ∧ (∀ x, ENNReal.ofReal (f x) ≤ p x) ∧ a < ∫ x, f x := by
  let B := fun n : ℕ => Metric.ball (0 : Space d) (n : ℝ)
  let F := fun n : ℕ => (B n).indicator p
  have hm (n : ℕ) : Measurable (F n) := hp.indicator Metric.isOpen_ball.measurableSet
  have hl (n : ℕ) (x : Space d) : F n x ≤ p x := by
    by_cases hx : x ∈ B n
    · exact (indicator_of_mem hx p).le
    · simp [F,hx]
  have ht : Monotone F := by
    intro m n h x
    by_cases hx : x ∈ B m
    · have hx' : x ∈ B n := Metric.ball_subset_ball (by exact_mod_cast h) hx
      simp only [F,indicator_of_mem hx,indicator_of_mem hx',le_refl]
    · simp [F,hx]
  have he : (fun x => ⨆ n, F n x) = p := by
    funext x
    apply le_antisymm (iSup_le fun n => hl n x)
    obtain ⟨n,hn⟩ := exists_nat_gt (dist x (0 : Space d))
    have hx : x ∈ B n := Metric.mem_ball.mpr hn
    exact (indicator_of_mem hx p).symm.le.trans (le_iSup (fun n => F n x) n)
  have hh : (⨆ n, ∫⁻ x, F n x) = ∞ := by
    rw [← lintegral_iSup hm ht,he,hi]
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp (show ENNReal.ofReal a < ⨆ n, ∫⁻ x, F n x by
    rw [hh]; exact ENNReal.ofReal_lt_top)
  have hfin : (∫⁻ x, F n x) ≠ ∞ := by
    unfold F
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine ne_of_lt ((lintegral_mono (fun x => hb x)).trans_lt ?_)
    rw [setLIntegral_one]
    exact measure_ball_lt_top
  have hs (x) := (hl n x).trans (hb x)
  refine ⟨fun x => (F n x).toReal,(hm n).ennreal_toReal,
    integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable hfin,
    fun _ => ENNReal.toReal_nonneg,fun x => ?_,fun x => ?_,?_⟩
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hs x)
  · rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hs x))]
    exact hl n x
  · rw [integral_toReal (hm n).aemeasurable (ae_lt_top (hm n) hfin)]
    exact (ENNReal.ofReal_lt_iff_lt_toReal ha hfin).mp hn

theorem infinite_particle_sum (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hb : ∀ x, p x ≤ 1) (hi : (∫⁻ x, p x) = ∞) :
    ∀ᵐ ω ∂P, (∫⁻ x, p x ∂Z ω) = ∞ := by
  choose f hf hfi h0 h1 hle hmass using fun n : ℕ => large_test hp hb hi ((n : ℝ)/ρ) (by positivity)
  have hm (n : ℕ) := shot_general h (hf n) (hfi n) (h0 n)
  have hv (n : ℕ) := canonical_variance ha hs hc hn hk h (hf n) (hfi n) (h0 n) (h1 n)
  have hl : Tendsto (fun n => ∫ ω, shot Z (f n) ω ∂P) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    rw [(hm n).2,mul_comm]
    exact ((div_lt_iff₀ hr).mp (hmass n)).le
  have he := escape_levels (X:=fun n => shot Z (f n)) (C:=1+ρ*α)
    (fun n => (hm n).1) (fun n => (hv n).1) (fun n => by
      refine (hv n).2.trans_eq ?_
      rw [(hm n).2]
      ring) hl
  filter_upwards [he] with ω hω
  by_contra ht
  obtain ⟨m,hm'⟩ := exists_nat_gt (∫⁻ x, p x ∂Z ω).toReal
  obtain ⟨n,hn'⟩ := hω m
  exact (not_lt_of_ge (ENNReal.toReal_mono ht (lintegral_mono (hle n)))) (hm'.trans hn')

#print axioms large_test
#print axioms infinite_particle_sum
end Paper2.Canonical
end
