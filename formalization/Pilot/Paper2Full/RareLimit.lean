import Pilot.Paper2Full.ShotField
import Pilot.Paper2Full.RareEntropy

/-! Rare parents at rates αρ²/T² yield an entropy integrand with vanishing mean. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 1000000
variable {d : ℕ} {ρ α : ℝ} {k : Space d → ℝ}

def rate (α ρ T : ℝ) := α*ρ^2/T^2

theorem rate_scale {T : ℝ} (ht : 0 < T) : rate α ρ T * T^2 = α*ρ^2 :=
  div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')

theorem rare_mass {T : ℕ → ℝ} (ht : ∀ n, 0 < T n) (hl : Tendsto T atTop atTop) :
    Tendsto (fun n => rate α ρ (T n)*T n) atTop (𝓝 0) := by
  have he : (fun n => rate α ρ (T n)*T n) = (fun n => α*ρ^2/T n) := by
    funext n
    unfold rate
    have hn := ht n
    field_simp
    ring
  rw [he]
  exact tendsto_const_nhds.div_atTop hl

theorem rare_limit {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    (P : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ∀ n, X n → Measure (Space d)) {T : ℕ → ℝ} (ht : ∀ n, 0 < T n)
    (hl : Tendsto T atTop atTop) (hr : 0 < ρ) (ha : 0 < α)
    (h : ∀ n, IsPair (P n) (Z n) (rate α ρ (T n)) (fun _ => 1))
    (hs : Continuous k) (hc : HasCompactSupport k) (hn : ∀ u, 0 ≤ k u)
    (hm : (∫ u, k u) = 1) (x : Space d) :
    Tendsto (fun n => ∫ z, psi ρ (ρ-rate α ρ (T n)*T n+T n*field (Z n) k x z) ∂P n)
      atTop (𝓝 0) := by
  let K := ρ^2 + α*ρ^2*targetKernel k 0
  have hK : 0 < K := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr)
    (mul_nonneg (by positivity) (targetKernel_nonneg hn 0))
  have hsq (n : ℕ) :
      Integrable (fun z => (ρ-rate α ρ (T n)*T n+T n*field (Z n) k x z)^2) (P n) ∧
      (∫ z, (ρ-rate α ρ (T n)*T n+T n*field (Z n) k x z)^2 ∂P n) = K := by
    have hv := intensity_pair (h n) hs hc hn hm x x ρ (T n)
    rw [rate_scale (ht n), sub_self] at hv
    simpa only [sq] using (show _ ∧ _ = K from hv)
  apply vanishing P (fun n z => T n*field (Z n) k x z)
    (fun n => rate α ρ (T n)*T n) hr (rare_mass ht hl) _ _ _
    (fun n => (hsq n).1) hK (fun n => (hsq n).2.le)
  · exact fun n => (field_mean (h n) hs hc hn hm x).1.const_mul _
  · exact fun n => ae_of_all _ (fun _ => mul_nonneg (ht n).le ENNReal.toReal_nonneg)
  · intro n
    rw [integral_const_mul, (field_mean (h n) hs hc hn hm x).2, mul_comm]

/-- The process hypotheses of the limit are simultaneously inhabited at all scales. -/
theorem rare_witness (hd : 0 < d) (hr : 0 < ρ) (ha : 0 < α)
    (hs : Continuous k) (hc : HasCompactSupport k) (hn : ∀ u, 0 ≤ k u)
    (hm : (∫ u, k u) = 1) {T : ℕ → ℝ} (ht : ∀ n, 0 < T n) (hl : Tendsto T atTop atTop) :
    ∃ (X : ℕ → Type) (_ : ∀ n, MeasurableSpace (X n)) (P : ∀ n, Measure (X n))
      (Z : ∀ n, X n → Measure (Space d)),
      (∀ n, IsProbabilityMeasure (P n)) ∧
      (∀ n, IsPair (P n) (Z n) (rate α ρ (T n)) (fun _ => 1)) ∧
      ∀ x : Space d, Tendsto (fun n => ∫ z,
        psi ρ (ρ-rate α ρ (T n)*T n+T n*field (Z n) k x z) ∂P n) atTop (𝓝 0) := by
  have hw (n : ℕ) := zero_deficit hd (show 0 < rate α ρ (T n) by
    have := ht n
    unfold rate
    positivity)
  unfold Realizable at hw
  choose X M P hp using hw
  letI : ∀ n, MeasurableSpace (X n) := M
  letI : ∀ n, IsProbabilityMeasure (P n) := fun n => (hp n).1
  choose Z hz using (fun n => (hp n).2)
  exact ⟨X,M,P,Z,fun n => (hp n).1,hz,rare_limit P Z ht hl hr ha hz hs hc hn hm⟩

#print axioms rate
#print axioms rate_scale
#print axioms rare_mass
#print axioms rare_limit
#print axioms rare_witness
end Paper2.Rare
end
