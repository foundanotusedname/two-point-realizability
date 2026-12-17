import Pilot.Paper1Tail.PlanarFill

/-! Conditional site moments, obtained by integrating over the count
randomness after averaging over the independent marks at cell centers. -/
open MeasureTheory Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 2100000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {c c' x y : Grid d} {A B : Finset (Grid d)} {M N : Ω → ℝ} {φ H : ℝ}

theorem count_int {n : ℕ} (hm : Measurable M) (hf : ∀ᵐ ω ∂μ, Feasible n (M ω)) : Integrable M μ := by
  apply (integrable_const (n:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [hf] with ω h
  obtain ⟨k,hk,he⟩ := h
  rw [he,Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hk

theorem count_mul_int {n r : ℕ} (hm : Measurable M) (hn : Measurable N)
    (hf : ∀ᵐ ω ∂μ, Feasible n (M ω)) (hg : ∀ᵐ ω ∂μ, Feasible r (N ω)) :
    Integrable (fun ω => M ω * N ω) μ := by
  apply (integrable_const ((n:ℝ)*r)).mono' (hm.mul hn).aestronglyMeasurable
  filter_upwards [hf,hg] with ω h g
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨l,hl,hl'⟩ := g
  rw [he,hl',Real.norm_of_nonneg (by positivity)]
  exact_mod_cast Nat.mul_le_mul hk hl

theorem count_mean {n : ℕ} (hm : Measurable M) (hf : ∀ᵐ ω ∂μ, Feasible n (M ω))
    (hc : (∫ ω, M ω - φ*n ∂μ) = 0) : (∫ ω, M ω ∂μ) = φ*n := by
  rw [integral_sub (count_int hm hf) (integrable_const _),integral_const,show μ.real Set.univ = 1 by simp [Measure.real],one_smul] at hc
  exact sub_eq_zero.mp hc

theorem count_cross {n r : ℕ} (hm : Measurable M) (hn : Measurable N)
    (hf : ∀ᵐ ω ∂μ, Feasible n (M ω)) (hg : ∀ᵐ ω ∂μ, Feasible r (N ω))
    (hc : (∫ ω, M ω - φ*n ∂μ) = 0) (hd : (∫ ω, N ω - φ*r ∂μ) = 0)
    (hp : (∫ ω, (M ω - φ*n) * (N ω - φ*r) ∂μ) = H) :
    (∫ ω, M ω * N ω ∂μ) = H + (φ*n)*(φ*r) := by
  have he (ω : Ω) : (M ω - φ*n) * (N ω - φ*r) =
      M ω * N ω - M ω * (φ*r) - (φ*n) * N ω + (φ*n)*(φ*r) := by ring
  have hu := count_mul_int hm hn hf hg
  have hv := (count_int hm hf).mul_const (φ*r)
  have hw := (count_int hn hg).const_mul (φ*n)
  have i₁ : Integrable (fun ω => M ω * N ω - M ω * (φ*r)) μ := hu.sub hv
  have i₂ : Integrable (fun ω => M ω * N ω - M ω * (φ*r) - (φ*n) * N ω) μ := i₁.sub hw
  simp_rw [he] at hp
  rw [integral_add i₂ (integrable_const _), integral_sub i₁ hw,
    integral_sub hu hv,integral_const_mul,integral_mul_const,integral_const,show μ.real Set.univ = 1 by simp [Measure.real],one_smul,
    count_mean hm hf hc,count_mean hn hg hd] at hp
  linarith

theorem site_mean (c : Grid d) (hx : x ∈ A) (hm : Measurable M)
    (hf : ∀ᵐ ω ∂μ, Feasible A.card (M ω)) (hc : (∫ ω, M ω - φ*A.card ∂μ) = 0) :
    (∫ ω, ∫ w, value c A (M ω) x w ∂law d ∂μ) = φ := by
  have he : (∫ ω, ∫ w, value c A (M ω) x w ∂law d ∂μ) = (∫ ω, M ω / A.card ∂μ) := by
    exact integral_congr_ae (hf.mono fun _ h => mean c hx h)
  have hn : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  rw [he,integral_div,count_mean hm hf hc,mul_div_cancel_right₀ _ hn.ne']

theorem site_diagonal (c : Grid d) (hx : x ∈ A) (hm : Measurable M)
    (hf : ∀ᵐ ω ∂μ, Feasible A.card (M ω)) (hc : (∫ ω, M ω - φ*A.card ∂μ) = 0) :
    (∫ ω, ∫ w, value c A (M ω) x w * value c A (M ω) x w ∂law d ∂μ) - φ^2 = φ*(1-φ) := by
  have he (ω : Ω) (w : Marks d) : value c A (M ω) x w * value c A (M ω) x w = value c A (M ω) x w := by
    unfold value
    split <;> norm_num
  simp_rw [he]
  rw [site_mean c hx hm hf hc]
  ring

theorem site_same (c : Grid d) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (hm : Measurable M)
    (hf : ∀ᵐ ω ∂μ, Feasible A.card (M ω)) (hc : (∫ ω, M ω - φ*A.card ∂μ) = 0)
    (hp : (∫ ω, (M ω - φ*A.card) * (M ω - φ*A.card) ∂μ) = H) :
    (∫ ω, ∫ w, value c A (M ω) x w * value c A (M ω) y w ∂law d ∂μ) - φ^2 =
      (H - A.card * (φ*(1-φ))) / (A.card * ((A.card:ℝ)-1)) := by
  have he : (∫ ω, ∫ w, value c A (M ω) x w * value c A (M ω) y w ∂law d ∂μ) =
      (∫ ω, (M ω * M ω - M ω) / (A.card * ((A.card:ℝ)-1)) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hf] with ω h
    rw [same c hx hy hne h,mul_sub,mul_one]
  have hn : (1:ℝ) < A.card := by exact_mod_cast Finset.one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
  have h0 := (zero_lt_one.trans hn).ne'
  have h1 := (sub_pos.mpr hn).ne'
  rw [he,integral_div,integral_sub (count_mul_int hm hm hf hf) (count_int hm hf),
    count_cross hm hm hf hf hc hc hp,count_mean hm hf hc]
  field_simp
  ring

theorem site_distinct (hne : c ≠ c') (hx : x ∈ A) (hy : y ∈ B) (hm : Measurable M) (hn : Measurable N)
    (hf : ∀ᵐ ω ∂μ, Feasible A.card (M ω)) (hg : ∀ᵐ ω ∂μ, Feasible B.card (N ω))
    (hc : (∫ ω, M ω - φ*A.card ∂μ) = 0) (hd : (∫ ω, N ω - φ*B.card ∂μ) = 0)
    (hp : (∫ ω, (M ω - φ*A.card) * (N ω - φ*B.card) ∂μ) = H) :
    (∫ ω, ∫ w, value c A (M ω) x w * value c' B (N ω) y w ∂law d ∂μ) - φ^2 =
      H / ((A.card:ℝ) * B.card) := by
  have he : (∫ ω, ∫ w, value c A (M ω) x w * value c' B (N ω) y w ∂law d ∂μ) =
      (∫ ω, (M ω * N ω) / ((A.card:ℝ) * B.card) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hf,hg] with ω f g
    rw [distinct hne hx hy f g,div_mul_div_comm]
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨y,hy⟩)
  rw [he,integral_div,count_cross hm hn hf hg hc hd hp]
  field_simp
  ring

#print axioms count_int
#print axioms count_mul_int
#print axioms count_mean
#print axioms count_cross
#print axioms site_mean
#print axioms site_diagonal
#print axioms site_same
#print axioms site_distinct
end Paper1Tail.PlanarFill
end
