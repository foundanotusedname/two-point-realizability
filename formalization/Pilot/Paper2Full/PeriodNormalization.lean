import Pilot.Paper2Full.PeriodFirst

/-!
# Intensity and normalization of the selected sequence

A mass-one first moment test gives the intensity of each template. A sequence
of selected positive intensities whose errors tend to zero can be normalized
by a dilation converging to the identity.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Period

variable {d : Type} [Fintype d] [DecidableEq d]

theorem template_density_limit {m : ℕ → ℕ} (V : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ)
    (hv : ∀ l, IsUnit (basis (V l)).det)
    {φ : (d → ℝ) → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hu : (∫ x, φ x ∂volume) = 1) {ρ : ℝ}
    (h : Tendsto (fun l => average (fun y : Fin 1 → d → ℝ => φ (y 0)) id (V l))
      atTop (𝓝 ρ)) :
    Tendsto (fun l => (m l : ℝ) / |(basis (V l)).det|) atTop (𝓝 ρ) := by
  simpa only [average_first (hv _) hc hs, hu, mul_one, Fintype.card_fin] using h

def dilution (n : ℕ) (ρ b : ℝ) : ℝ := (b / ρ) ^ ((n : ℝ)⁻¹)

theorem dilution_exact {n : ℕ} (hn : 0 < n) {ρ b : ℝ} (hr : 0 < ρ) (hb : 0 < b) :
    0 < dilution n ρ b ∧ b / (dilution n ρ b)^n = ρ := by
  unfold dilution
  have hx : 0 < b / ρ := div_pos hb hr
  refine ⟨Real.rpow_pos_of_pos hx _, ?_⟩
  have hne : (n : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_mul_natCast hx.le, inv_mul_cancel₀ hne, Real.rpow_one]
  field_simp

theorem dilution_limit {n : ℕ} {ρ : ℝ} (hr : 0 < ρ) {b : ℕ → ℝ}
    (h : Tendsto b atTop (𝓝 ρ)) :
    Tendsto (fun l => dilution n ρ (b l)) atTop (𝓝 1) := by
  have ht : Tendsto (fun l => b l / ρ) atTop (𝓝 1) := by
    simpa only [div_self hr.ne'] using h.div_const ρ
  have hc : ContinuousAt (fun x : ℝ => x ^ ((n : ℝ)⁻¹)) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  simpa only [Real.one_rpow] using hc.tendsto.comp ht

theorem selected_density {m : ℕ → ℕ} [Nonempty d]
    (V : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ)
    (hv : ∀ l, IsUnit (basis (V l)).det)
    {φ : (d → ℝ) → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hu : (∫ x, φ x ∂volume) = 1) {ρ : ℝ} (hr : 0 < ρ)
    (h : Tendsto (fun l => average (fun y : Fin 1 → d → ℝ => φ (y 0)) id (V l))
      atTop (𝓝 ρ)) {b : ℕ → ℝ}
    (he : Tendsto (fun l => b l - (m l : ℝ) / |(basis (V l)).det|) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 ρ) ∧
      Tendsto (fun l => dilution (Fintype.card d) ρ (b l)) atTop (𝓝 1) ∧
      ∀ᶠ l in atTop, 0 < b l ∧ 0 < dilution (Fintype.card d) ρ (b l) ∧
        b l / (dilution (Fintype.card d) ρ (b l)) ^ Fintype.card d = ρ := by
  have hb : Tendsto b atTop (𝓝 ρ) := by
    simpa only [sub_add_cancel,zero_add] using he.add (template_density_limit V hv hc hs hu h)
  refine ⟨hb,dilution_limit hr hb,?_⟩
  filter_upwards [hb.eventually (lt_mem_nhds hr)] with l hl
  exact ⟨hl,dilution_exact Fintype.card_pos hr hl⟩

#print axioms template_density_limit
#print axioms dilution
#print axioms dilution_exact
#print axioms dilution_limit
#print axioms selected_density

end Paper2.Period
