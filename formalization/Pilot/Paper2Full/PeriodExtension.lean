import Pilot.Paper2Full.PeriodDense

/-!
# From countably many expectations to every test

The modulus on the approximating laws is allowed to vary with the law.
Its eventual bound follows solely from convergence on a majorant.
-/

open Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000

theorem limit_of_majorant_approx (u : ℕ → ℝ) (a : ℝ) (v : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (M : ℕ → ℝ) (c : ℝ) (hm : Tendsto M atTop (𝓝 c))
    (hv : ∀ j, Tendsto (v j) atTop (𝓝 (b j)))
    (h : ∀ δ : ℝ, 0 < δ → ∃ j, |a - b j| ≤ c * δ ∧ ∀ l, |u l - v j l| ≤ M l * δ) :
    Tendsto u atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := |c| + 1
  have hC : 0 < C := by unfold C; positivity
  have hc : c < C := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  let δ := (ε / 3) / C
  have hd : 0 < δ := by unfold δ; positivity
  have he : C * δ = ε / 3 := mul_div_cancel₀ _ hC.ne'
  obtain ⟨j,hb,hu⟩ := h δ hd
  filter_upwards [hm.eventually (gt_mem_nhds hc),Metric.tendsto_nhds.mp (hv j) (ε/3)
    (by positivity)] with l hl hj
  change M l < C at hl
  rw [Real.dist_eq] at hj ⊢
  have h1 := abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right hc.le hd.le))
  have h2 := abs_le.mp ((hu l).trans (mul_le_mul_of_nonneg_right hl.le hd.le))
  have h3 := abs_lt.mp hj
  rw [abs_lt]
  rw [he] at h1 h2
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

variable {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E] [ProperSpace E]

theorem determining_family (P : (E → ℝ) → Prop) (hP : P 0) :
    ∃ (G : ℕ → ℕ → E → ℝ) (H : ℕ → E → ℝ),
      (∀ n j, Continuous (G n j) ∧ HasCompactSupport (G n j) ∧ P (G n j)) ∧
      (∀ n, Continuous (H n) ∧ HasCompactSupport (H n) ∧ (∀ x, 0 ≤ H n x)) ∧
      ∀ (U : ℕ → (E → ℝ) → ℝ) (B : (E → ℝ) → ℝ)
        (M : ℕ → (E → ℝ) → ℝ) (A : (E → ℝ) → ℝ),
        (∀ n j, Tendsto (fun l => U l (G n j)) atTop (𝓝 (B (G n j)))) →
        (∀ n, Tendsto (fun l => M l (H n)) atTop (𝓝 (A (H n)))) →
        (∀ f g h : E → ℝ, Continuous f → HasCompactSupport f → P f →
          Continuous g → HasCompactSupport g → P g → Continuous h → HasCompactSupport h →
          (∀ x, 0 ≤ h x) → ∀ δ : ℝ, 0 < δ → (∀ x, |f x - g x| ≤ h x * δ) →
          |B f - B g| ≤ A h * δ ∧ ∀ l, |U l f - U l g| ≤ M l h * δ) →
        ∀ f : E → ℝ, Continuous f → HasCompactSupport f → P f →
          Tendsto (fun l => U l f) atTop (𝓝 (B f)) := by
  obtain ⟨G,H,hG,hH,ha⟩ := covering_family P hP
  refine ⟨G,H,hG,hH,?_⟩
  intro U B M A hg hh hb f hf hs hp
  obtain ⟨n,hn⟩ := ha f hf hs hp
  apply limit_of_majorant_approx (fun l => U l f) (B f) (fun j l => U l (G n j))
    (fun j => B (G n j)) (fun l => M l (H n)) (A (H n)) (hh n) (hg n)
  intro δ hδ
  obtain ⟨j,hj⟩ := hn δ hδ
  exact ⟨j,hb f (G n j) (H n) hf hs hp (hG n j).1 (hG n j).2.1 (hG n j).2.2
    (hH n).1 (hH n).2.1 (hH n).2.2 δ hδ hj⟩

#print axioms limit_of_majorant_approx
#print axioms determining_family

end Paper2.Period
