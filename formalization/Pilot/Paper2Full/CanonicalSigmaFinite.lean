import Pilot.Paper2Full.CubeEntropy

/-! A positive insertion density forces sigma-finiteness of its reference
measure. No integrability of the pair potential is assumed in this step. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1400000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ}

theorem exp_weight_sigma {E : Type} [MeasurableSpace E] {σ : Measure E} {V : E → ℝ}
    (hv : Measurable V) (hi : (∫⁻ ξ, ENNReal.ofReal (Real.exp (-V ξ)) ∂σ) ≠ ∞) :
    SigmaFinite σ := by
  let D (n : ℕ) := {ξ | V ξ ≤ (n:ℝ)}
  have hd (n : ℕ) : MeasurableSet (D n) := measurableSet_le hv measurable_const
  have hb (n : ℕ) : σ (D n) < ∞ := by
    let c := ENNReal.ofReal (Real.exp (-(n:ℝ)))
    have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hle : c * σ (D n) ≤ ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V ξ)) ∂σ := by
      rw [← setLIntegral_const,← lintegral_indicator (hd n)]
      apply lintegral_mono
      intro ξ
      by_cases hh : ξ ∈ D n
      · rw [indicator_of_mem hh]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hh))
      · rw [indicator_of_not_mem hh]
        exact zero_le _
    by_contra! hx
    rw [top_unique hx,ENNReal.mul_top hc] at hle
    exact hi (top_unique hle)
  apply Measure.sigmaFinite_of_countable (countable_range D)
  · rintro _ ⟨n,rfl⟩
    exact hb n
  · apply eq_univ_of_forall
    intro ξ
    obtain ⟨n,hn⟩ := exists_nat_gt (V ξ)
    exact mem_sUnion.mpr ⟨D n,mem_range_self n,hn.le⟩

theorem insertion_window_mass (h : IsPair P Z ρ g) {σ : Measure (Measure (Space d))}
    {V : Space d × Measure (Space d) → ℝ}
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    {s : Set (Space d)} (hs : MeasurableSet s) :
    (∫⁻ a in s, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) ∂σ) = volume s * ENNReal.ofReal ρ := by
  let G : Space d × Measure (Space d) → ℝ≥0∞ := fun z => s.indicator (fun _ => 1) z.1
  have hG : Measurable G := (measurable_const.indicator hs).comp measurable_fst
  have he := hi G hG
  have h1 (ω : Ω) : (∫⁻ a, G (a,Z ω) ∂Z ω) = Z ω s := by
    unfold G
    rw [lintegral_indicator hs,setLIntegral_one]
  simp_rw [h1] at he
  rw [h.first s hs] at he
  rw [← lintegral_indicator hs,he]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ s <;> simp [G,ha]

theorem insertion_sigma_finite (h : IsPair P Z ρ g) {σ : Measure (Measure (Space d))}
    {V : Space d × Measure (Space d) → ℝ} (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ) :
    SigmaFinite σ := by
  obtain ⟨h0,hf⟩ := cube_volume (d:=d) (L:=1) one_pos
  have hh := insertion_window_mass h hi (cube_open 1).measurableSet
  by_contra hbad
  have he (a : Space d) : (∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) ∂σ) = ∞ := by
    by_contra he
    exact hbad (exp_weight_sigma (V:=fun ξ => V (a,ξ)) (hv.comp (measurable_const.prodMk measurable_id)) he)
  simp_rw [he] at hh
  rw [setLIntegral_const,ENNReal.top_mul h0.ne'] at hh
  exact (ENNReal.mul_ne_top hf.ne ENNReal.ofReal_ne_top) hh.symm

#print axioms exp_weight_sigma
#print axioms insertion_window_mass
#print axioms insertion_sigma_finite
end Paper2.Canonical
end
