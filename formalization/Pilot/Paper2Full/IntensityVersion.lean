import Pilot.Paper2Full.RareLimit
import Pilot.Paper2Full.RareClusterTarget

/-! Realizations and the entropy integrand along the same family of Cox processes. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 1300000
variable {d : ℕ} {α ρ : ℝ} {k : Space d → ℝ}

theorem cox_family (hd : 0 < d) (hr : 0 < ρ) (ha : 0 < α)
    (hs : Continuous k) (hc : HasCompactSupport k) (hn : ∀ u, 0 ≤ k u) (hm : (∫ u, k u) = 1)
    {T : ℕ → ℝ} (ht : ∀ n, 0 < T n) (hl : Tendsto T atTop atTop)
    (hb : ∀ n, rate α ρ (T n)*T n < ρ) :
    ∃ (X : ℕ → Type) (_ : ∀ n, MeasurableSpace (X n)) (P : ∀ n, Measure (X n))
      (L : ∀ n, X n → Space d → ℝ),
      (∀ n, IsProbabilityMeasure (P n)) ∧ (∀ n, Measurable (Function.uncurry (L n))) ∧
      (∀ n, ∀ᵐ z ∂P n, ∀ x, 0 < L n z x) ∧
      (∀ n, IsPair ((P n).prod (Cox.law d)) (fun p => Cox.draw (L n p.1) p.2) ρ
        (fun x => 1 + α * targetKernel k x)) ∧
      ∀ x : Space d, Tendsto (fun n => ∫ z, psi ρ (L n z x) ∂P n) atTop (𝓝 0) := by
  obtain ⟨X,M,P,Z,hp,hz,hlim⟩ := rare_witness hd hr ha hs hc hn hm ht hl
  letI : ∀ n, MeasurableSpace (X n) := M
  letI : ∀ n, IsProbabilityMeasure (P n) := hp
  have heq (n : ℕ) : rate α ρ (T n)*(T n)^2 = ρ^2*α := (rate_scale (ht n)).trans (mul_comm _ _)
  choose R hR using fun n => Cox.prescribed hd (hz n) hs hc hn hm hr ha (ht n).le (hb n).le (heq n)
  let L := fun n (z : X n) => R n (Z n z)
  have hu (n : ℕ) : ∀ᵐ z ∂P n, ∀ x, L n z x =
      ρ-rate α ρ (T n)*T n+T n*field (Z n) k x z :=
    (hz n).locallyFinite.mono fun z h => (hR n).2.1 (Z n z) h
  refine ⟨X,M,P,L,hp,?_,?_,fun n => (hR n).2.2,?_⟩
  · intro n
    exact (hR n).1.comp (((hz n).measurable.comp measurable_fst).prodMk measurable_snd)
  · intro n
    filter_upwards [hu n] with z h
    intro x
    rw [h x]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (hb n)) (mul_nonneg (ht n).le ENNReal.toReal_nonneg)
  · intro x
    apply (hlim x).congr'
    filter_upwards with n
    apply integral_congr_ae
    filter_upwards [hu n] with z h
    exact congrArg (psi ρ) (h x).symm

theorem admissible_scales (hr : 0 < ρ) (ha : 0 < α) :
    ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧ Tendsto T atTop atTop ∧
      (∀ n, 2*α*ρ < T n) ∧ ∀ n, rate α ρ (T n)*T n < ρ := by
  let T := fun n : ℕ => (n:ℝ) + (1+2*α*ρ)
  have ht (n : ℕ) : 0 < T n := by unfold T; positivity
  have hl : Tendsto T atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
    intro n
    exact le_add_of_nonneg_right (by positivity : 0 ≤ (1+2*α*ρ))
  refine ⟨T,ht,hl,?_,?_⟩
  · intro n
    dsimp [T]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  intro n
  have h := ht n
  have he : rate α ρ (T n)*T n = α*ρ^2/T n := by
    unfold rate
    field_simp
    ring
  rw [he,div_lt_iff₀ h]
  have hl : α*ρ < T n := by
    dsimp [T]
    linarith [Nat.cast_nonneg (α:=ℝ) n, mul_pos ha hr]
  nlinarith [mul_lt_mul_of_pos_left hl hr]

#print axioms cox_family
#print axioms admissible_scales
end Paper2.Rare
end
