import Pilot.Paper1Closure.JointInput
import Pilot.Paper1Closure.Transfer

/-! Same-piece error estimate in the real-density theorem. The bound is for the
actual shifted and corrected covariance restricted to a full box. -/
open Paper1.Boxes Paper1Full.Resampling Finset MeasureTheory
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} {φ α : ℝ} {C : Grid d → ℝ} {μ : Measure (Field d)}
variable {I : Type} [Fintype I] {r : I → ℝ}

def fullBox {n : ℕ} [NeZero n] (μ : Measure (Field d)) (r : I → ℝ) (K : I → ℕ) (φ : ℝ) : Grid d → ℝ :=
  projectBox (after (joint μ n r) Prod.snd (fun z => K z.1) φ)

theorem full_box_error [NeZero n] (hμ : BinaryLaw φ C μ) (hc : Summable C) (hz : (∑' h,C h) = 0)
    (ha : 0 < α) (hr : ∀ i, 0 ≤ r i) (hm : weighted r (fun _ => 1) = 1) (K : I → ℕ)
    (hl : ∀ i, r i ≠ 0 → α * (n:ℝ)^d / 2 ≤ (K i:ℝ))
    (hu : ∀ i, r i ≠ 0 → (K i:ℝ) ≤ (1-α/2) * (n:ℝ)^d)
    (h0 : weighted r (fun a => (K a:ℝ) - (n:ℝ)^d * φ) = 0)
    (h2 : weighted r (fun a => ((K a:ℝ) - (n:ℝ)^d * φ)^2) ≤ (n:ℝ)^d / (3*n)) :
    (∑' h, |fullBox (n:=n) μ r K φ h - C h|) ≤
      3*boundaryLoss C n + 4/α * Real.sqrt ((∑' z, |C z|)*delta C n) + delta C n +
        2*Real.sqrt (delta C n/(n:ℝ)^d) := by
  letI := hμ.1
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : Fintype.card (Site d n) = n^d := by simp [Site,Fintype.card_fun]
  have hs : 0 < Fintype.card (Site d n) := by rw [hcard];exact pow_pos hn d
  have he (z : I × Finset (Site d n)) (h : joint μ n r z ≠ 0) : r z.1 ≠ 0 :=
    fun e => h (by rw [joint,e,zero_mul])
  have hh (z : I × Finset (Site d n)) (h : joint μ n r z ≠ 0) : K z.1 ≤ Fintype.card (Site d n) := by
    have hb : (K z.1:ℝ) ≤ (n:ℝ)^d := (hu z.1 (he z h)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
    rw [hcard]
    exact_mod_cast hb
  have hL := tsum_nonneg (fun z => abs_nonneg (C z))
  have hm' := matrix_estimate (X:=Prod.snd) (k:=fun z => K z.1) (joint_nonneg (μ:=μ) (n:=n) hr)
    (joint_mass n hm) ha hs hh (fun z h => by rw [hcard,Nat.cast_pow]; exact hl _ (he z h))
    (fun z h => by rw [hcard,Nat.cast_pow]; exact hu _ (he z h))
    (by rw [hcard,Nat.cast_pow]; exact joint_gap hμ hc hz hn hm K h0 h2)
    hL (delta_nonneg C n) φ (fun u h => by rw [hcard,Nat.cast_pow];exact joint_signs hμ hc hm u h)
  simp only [hcard,Nat.cast_pow,joint_cov hμ hm] at hm'
  unfold fullBox
  apply (displacement_error hc _).trans
  exact (add_le_add hm' le_rfl).trans_eq (by ring)

#print axioms fullBox
#print axioms full_box_error
end Paper1.Closure
end
