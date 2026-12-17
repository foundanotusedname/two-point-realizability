import Pilot.Paper2Full.RadialOriginMass

/-! A finite-volume density estimate for the actual observed law, with a
boundary loss uniform over positions of the interior particles. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Filter
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2300000
variable {d : ℕ}

theorem observed_density_error (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {M : ℕ} (hm : 0 < M) {G : Set (Space d)} (hg : MeasurableSet G)
    {f : Space d → ℝ≥0∞} (hf : Measurable f) (hf1 : (∫⁻ x, f x) = 1)
    (h : ∀ x ∈ G, ∀ y, f y ≠ 0 → -y+x ∈ latticeBox A M)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) :
    let S := latticeBox A M
    let P := law (volume.restrict S) z (fun _ => 1) (repulsion v)
    IsProbabilityMeasure P →
    (volume S)⁻¹ * (∫⁻ x, (x.1:ℝ≥0∞) ∂P) ≤
      (∫⁻ ξ, ∫⁻ p, f p ∂ξ ∂observedLaw A M P) + (volume S)⁻¹ * (z * volume (S \ G)) := by
  intro S P hP
  haveI : IsProbabilityMeasure P := hP
  haveI : IsFiniteMeasure (volume.restrict S) := by
    constructor
    rw [Measure.restrict_apply_univ,show S = latticeBox A M from rfl,latticeBox_volume A ha]
    exact ENNReal.ofReal_lt_top
  have hb := interior_total_bound (S:=S) hg hz hv hr
  refine le_trans (mul_le_mul' le_rfl hb) ?_
  rw [mul_add]
  exact add_le_add (observed_interior_mass A ha hm P hf hf1 h) le_rfl

theorem observed_density_errors (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {f : Space d → ℝ≥0∞} (hf : Measurable f) (hf1 : (∫⁻ x, f x) = 1)
    (hK : HasCompactSupport f) {r : ℝ} {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    let S := fun n => latticeBox A (ψ n+1)
    let P := fun n => law (volume.restrict (S n)) z (fun _ => 1) (repulsion v)
    (∀ n, IsProbabilityMeasure (P n)) →
    (∀ n, r ≤ (∫⁻ x, (x.1:ℝ≥0∞) ∂P n).toReal / (volume (S n)).toReal) →
    ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ n, ENNReal.ofReal r ≤
      (∫⁻ ξ, ∫⁻ p, f p ∂ξ ∂observedLaw A (ψ n+1) (P n)) + e n := by
  intro S P hp hd
  obtain ⟨G,hg,ht⟩ := boundary_loss A ha ((show IsCompact (tsupport f) from hK).image (continuous_neg : Continuous (fun y : Space d => -y)))
  have hψ' : Tendsto (fun n => ψ n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (ψ n)) hψ.tendsto_atTop
  have he : Tendsto (fun n => (volume (S n))⁻¹ * (z * volume (S n \ G (ψ n+1))))
      atTop (𝓝 0) := by
    have haux := (tendsto_const_nhds (x:=z.toReal)).mul (ht.comp hψ')
    rw [mul_zero] at haux
    have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp haux
    rw [ENNReal.ofReal_zero] at h0
    apply h0.congr'
    filter_upwards with n
    have hn : volume (S n) ≠ ∞ := by unfold S; rw [latticeBox_volume A ha]; exact ENNReal.ofReal_ne_top
    have hf' : volume (S n \ G (ψ n+1)) ≠ ∞ := ne_top_of_le_ne_top hn (measure_mono diff_subset)
    change ENNReal.ofReal (z.toReal * ((volume (S n \ G (ψ n+1))).toReal / (volume (S n)).toReal)) = _
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hz,
      ENNReal.ofReal_div_of_pos,ENNReal.ofReal_toReal hf',ENNReal.ofReal_toReal hn,div_eq_mul_inv]
    · ac_rfl
    · have ha' := abs_pos.mpr ha.ne_zero
      unfold S
      rw [latticeBox_volume A ha, ENNReal.toReal_ofReal (by positivity)]
      positivity
  refine ⟨_,he,?_⟩
  intro n
  have hi (x : Space d) (hx : x ∈ G (ψ n+1)) (y : Space d) (hy : f y ≠ 0) :
      -y+x ∈ latticeBox A (ψ n+1) :=
    (hg _).2.2 _ hx _ ⟨y,subset_tsupport f (Function.mem_support.mpr hy),rfl⟩
  refine le_trans ?_ (observed_density_error A ha (Nat.succ_pos (ψ n)) (hg _).1 hf hf1 hi hz hv hr (hp n))
  have h := ENNReal.ofReal_le_ofReal (hd n)
  rw [div_eq_mul_inv,← ENNReal.toReal_inv,← ENNReal.toReal_mul,mul_comm] at h
  exact h.trans ENNReal.ofReal_toReal_le

#print axioms observed_density_error
#print axioms observed_density_errors
end Paper2.Selection
end
