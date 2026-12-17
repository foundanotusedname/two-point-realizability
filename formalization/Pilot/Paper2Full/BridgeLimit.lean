import Pilot.Paper2Full.WordMixing
import Pilot.Paper2Full.Perron

/-! On any fixed initial window, the influence of a remote endpoint vanishes.
The mixing weights of the endpoint may change with the distance. -/
open Filter Topology Finset
noncomputable section
namespace Paper2.Lattice
variable {r : ℕ}

def markWord (v w : Word (r+1)) : ℝ := if w = v then 1 else 0

theorem bridge_limit (p : Word (r+1) → Bool → ℝ) (hp : ∀ w b, 0 < p w b)
    (hs : ∀ w, p w false + p w true = 1) (k : ℕ) (f : Word (r+1) → ℝ)
    (x v : Word (r+1)) :
    Tendsto (fun n : ℕ => ((step p)^[k] (fun w => f w * ((step p)^[n] (markWord v)) w)) x /
      ((step p)^[k+n] (markWord v)) x) atTop (𝓝 (((step p)^[k] f) x)) := by
  obtain ⟨c,hc,hpos⟩ := word_mixing p hp hs (Perron.strong_step hp) (markWord v)
  have hc0 : 0 < c := by
    apply hpos
    constructor
    · intro w
      simp only [markWord,Pi.zero_apply]
      split <;> norm_num
    · intro h
      simpa [markWord] using congrFun h v
  have ht : Tendsto (fun n : ℕ => fun w => f w * ((step p)^[n] (markWord v)) w)
      atTop (𝓝 (c • f)) := by
    apply tendsto_pi_nhds.mpr
    intro w
    simpa only [Pi.smul_apply,smul_eq_mul,mul_comm (f w)] using (hc w).const_mul (f w)
  have hn := tendsto_pi_nhds.mp ((((step p)^k).continuous_of_finiteDimensional.tendsto
    (c • f)).comp ht) x
  simp only [Function.comp_def,map_smul,Module.End.pow_apply,Pi.smul_apply,smul_eq_mul] at hn
  have hk : Tendsto (fun n : ℕ => k + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
  have h := hn.div ((hc x).comp hk) hc0.ne'
  rw [mul_div_cancel_left₀ _ hc0.ne'] at h
  exact h

/-- A moving finite mixture of sequences with a common limit only depends
on the total mass of the weights in the limit. -/
theorem moving_mixture_limit {S : Type} [Fintype S] {a m : ℕ → S → ℝ} {b c : ℝ}
    (ha : ∀ v, Tendsto (fun n => a n v) atTop (𝓝 c))
    (hm : ∀ n v, 0 ≤ m n v) (hb : ∀ n, ∑ v, m n v = b) :
    Tendsto (fun n => ∑ v, m n v * a n v) atTop (𝓝 (b*c)) := by
  have hsingle (v : S) : Tendsto (fun n => m n v * (a n v - c)) atTop (𝓝 0) := by
    have hbound (n : ℕ) : |m n v * (a n v - c)| ≤ b * |a n v - c| := by
      rw [abs_mul,abs_of_nonneg (hm n v)]
      have hmv : m n v ≤ b := (single_le_sum (f := m n) (fun i _ => hm n i)
        (mem_univ v)).trans_eq (hb n)
      exact mul_le_mul_of_nonneg_right hmv (abs_nonneg _)
    have hu : Tendsto (fun n => b * |a n v - c|) atTop (𝓝 0) := by
      simpa using ((ha v).sub_const c).abs.const_mul b
    have hl : Tendsto (fun n => -(b * |a n v - c|)) atTop (𝓝 0) := by simpa using hu.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
      (fun n => (abs_le.mp (hbound n)).1) (fun n => (abs_le.mp (hbound n)).2)
  have hz : Tendsto (fun n => ∑ v, m n v * (a n v - c)) atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum univ (fun v _ => hsingle v))
  simpa only [mul_sub,sum_sub_distrib,← sum_mul,hb,sub_add_cancel,zero_add] using hz.add_const (b*c)

#print axioms bridge_limit
#print axioms moving_mixture_limit
end Paper2.Lattice
end
