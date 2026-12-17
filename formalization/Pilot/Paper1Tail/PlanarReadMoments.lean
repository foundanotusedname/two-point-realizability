import Pilot.Paper1Tail.QuartetTailRealization
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The same finitary code has all positive real moments strictly below
the dimension. The dyadic argument uses the given tail on the original
probability space and leaves the labels, bit and radius unchanged. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes Paper1.Boxes.Mixed
noncomputable section
namespace Paper1Tail
set_option maxHeartbeats 1800000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : Ω → ℕ} {d : ℕ} {c p : ℝ}

theorem radius_real_moment (hR : Measurable R) (hc : 0 < c)
    (ht : ∀ s : ℝ, 0 ≤ s → μ.real {ω | s < (R ω:ℝ)} ≤ c/(1+s)^d)
    (hp : 0 < p) (hd : p < d) : Integrable (fun ω => (R ω:ℝ)^p) μ := by
  let S (n : ℕ) := {ω | (n = 0 ∨ (2:ℝ)^n ≤ R ω) ∧ (R ω:ℝ) < 2^(n+1)}
  let F (ω : Ω) := (R ω:ℝ)^p
  let b (n : ℕ) := ((2:ℝ)^(n+1))^p
  have hmeas (n : ℕ) : MeasurableSet (S n) :=
    hR (Set.to_countable {x : ℕ | (n = 0 ∨ (2:ℝ)^n ≤ x) ∧ (x:ℝ) < 2^(n+1)}).measurableSet
  have he : (⋃ n, S n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    by_cases hr : R ω = 0
    · exact Set.mem_iUnion.mpr ⟨0,Or.inl rfl,by rw [hr]; norm_num⟩
    have hh : 1 ≤ (R ω:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    obtain ⟨n,hn,h'⟩ := exists_nat_pow_near hh (by norm_num : (1:ℝ) < 2)
    exact Set.mem_iUnion.mpr ⟨n,Or.inr hn,h'⟩
  have hm : Measurable F := (measurable_of_countable (fun n : ℕ => (n:ℝ)^p)).comp hR
  have hb (n : ℕ) (ω : Ω) (hω : ω ∈ S n) : ‖F ω‖ ≤ b n := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F ω by unfold F; positivity)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hω.2.le hp.le
  have hi (n : ℕ) : IntegrableOn F (S n) μ := by
    refine (integrable_const (b n)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hmeas n)] with ω hω
    exact hb n ω hω
  have ht' (n : ℕ) : μ.real (S n) ≤ (1+c)/((2:ℝ)^n)^d := by
    by_cases hn : n = 0
    · refine (measureReal_mono (Set.subset_univ _)).trans ?_
      rw [measureReal_univ_eq_one,hn,pow_zero,one_pow,div_one]
      linarith
    have hh : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hsub : S n ⊆ {ω | (2:ℝ)^n-1 < (R ω:ℝ)} :=
      fun _ hω => (sub_lt_self _ zero_lt_one).trans_le (hω.1.resolve_left hn)
    refine (measureReal_mono hsub).trans ((ht _ hh).trans ?_)
    rw [show 1 + ((2:ℝ)^n-1) = 2^n by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hr : (2:ℝ)^p / 2^d < 1 := by
    apply (div_lt_one (by positivity)).mpr
    simpa only [Real.rpow_natCast] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hd
  have hsum := (summable_geometric_of_lt_one (by positivity) hr).mul_left ((1+c)*(2:ℝ)^p)
  suffices IntegrableOn F (⋃ n, S n) μ from integrableOn_univ.mp (he ▸ this)
  refine integrableOn_iUnion_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hsum)
  refine (setIntegral_mono_on (hi n).norm (integrable_const (b n)) (hmeas n) (hb n)).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (ht' n) (show 0 ≤ b n by unfold b; positivity)).trans_eq ?_
  unfold b
  rw [← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2) p (n+1),pow_succ,div_pow,
    show ((2:ℝ)^n)^d = (2^d)^n by rw [← pow_mul,← pow_mul,mul_comm n d]]
  ring

variable {φ : ℝ} {C : Grid d → ℝ}

theorem CriticalFactor.simultaneous_moments (h : CriticalFactor φ C) :
    ∃ (A : Type) (_ : MeasurableSpace A) (ν : Measure A) (_ : IsProbabilityMeasure ν)
      (Y : (Grid d → A) → Bool) (T : (Grid d → A) → ℕ) (K : ℝ),
      Measurable Y ∧ Measurable T ∧ (∀ w b, process Y (shift b w) = shift b (process Y w)) ∧
      (∀ b, MeasurePreserving (shift b) ((iid ν (Grid d)).map (process Y))
        ((iid ν (Grid d)).map (process Y))) ∧
      (∀ᵐ w ∂iid ν (Grid d), ∀ w', (∀ i ∈ box d (T w), w i = w' i) → T w = T w' ∧ Y w = Y w') ∧
      0 < K ∧ (∀ s : ℝ, 0 ≤ s → (iid ν (Grid d)).real {w | s < (T w:ℝ)} ≤ K/(1+s)^d) ∧
      (∫ w, realBit Y w ∂iid ν (Grid d)) = φ ∧ kernel ν Y φ = C ∧
      ∀ q : ℝ, 0 < q → q < d → Integrable (fun w => (T w:ℝ)^q) (iid ν (Grid d)) := by
  obtain ⟨_,_,A,m,ν,hν,Y,T,K,hY,hT,he,hs,hl,hK,ht,hφ,hC⟩ := h
  exact ⟨A,m,ν,hν,Y,T,K,hY,hT,he,hs,hl,hK,ht,hφ,hC,fun _ hq hd => radius_real_moment hT hK ht hq hd⟩

#print axioms radius_real_moment
#print axioms CriticalFactor.simultaneous_moments
end Paper1Tail
end
