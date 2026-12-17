import Pilot.Paper1Closure.PairSigns
import Pilot.Paper1Boxes.Proposition

/-! Paper 1. Approximation in absolute sum by finitary covariance kernels
at the same density. No positivity condition on the input box law is needed. -/
open Paper1.Boxes Paper1.Boxes.Mixed Paper1Full.Resampling Finset
noncomputable section
namespace Paper1.Closure
variable {d n k p q : ℕ} {φ ε : ℝ}

def boxKernel (φ : ℝ) (a : Finset (Site d n) → ℝ) : Grid d → ℝ :=
  extend φ (boxMap d n φ (representative d n) a)

def Approximable (φ : ℝ) (C : Grid d → ℝ) : Prop :=
  Summable C ∧ ∀ ε : ℝ, 0 < ε → ∃ D : Grid d → ℝ, FinitaryCovariance φ D ∧
    (∑' h, |D h - C h|) < ε

theorem mix_distance (a b : Finset (Site d n) → ℝ) (φ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∑' z, |boxKernel φ (mix t a b) z - boxKernel φ a z|) =
      t * ∑' z, |boxKernel φ b z - boxKernel φ a z| := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  simp only [boxKernel,extend,add_sub_add_left_eq_sub]
  rw [show coeff (representative d n) (boxMap d n φ (representative d n) (mix t a b)) z -
      coeff (representative d n) (boxMap d n φ (representative d n) a) z = _ from
        coefficient_mix φ a b t z,abs_mul,abs_of_nonneg ht]

theorem small_mixture (x : ℝ) (hε : 0 < ε) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t*x < ε := by
  let t := min 1 (ε / (|x|+1))
  have hp : 0 < t := lt_min zero_lt_one (by positivity)
  have hh : t*(|x|+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < |x|+1)).mp (min_le_right _ _)
  exact ⟨t,hp,min_le_left _ _,lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (by linarith [le_abs_self x] : x < |x|+1) hp) hh⟩

theorem approximate_legal (hd : 2 ≤ d) (hq : 2 ≤ q) (hb : 2*OldGroups.diameter q+2*q ≤ n)
    (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (hp : p ≤ q)
    (he : (k:ℝ)/(n:ℝ)^d = (p:ℝ)/q) {a : Finset (Site d n) → ℝ}
    (ha : Legal k ((k:ℝ)/(n:ℝ)^d) a) :
    Approximable ((k:ℝ)/(n:ℝ)^d) (boxKernel ((k:ℝ)/(n:ℝ)^d) a) := by
  let φ := (k:ℝ)/(n:ℝ)^d
  refine ⟨summable_of_finite_support (extend_support φ (boxMap d n φ (representative d n) a)),?_⟩
  intro ε hε
  obtain ⟨t,ht,ht',heps⟩ := small_mixture
    (∑' z, |boxKernel φ (uniform k : Finset (Site d n) → ℝ) z - boxKernel φ a z|) hε
  refine ⟨boxKernel φ (mix t a (uniform k)),
    interior_realization hd hq hb hk hs hp he _ (mix_interior hk hs ha ht ht'),?_⟩
  rw [mix_distance _ _ _ ht.le]
  exact heps

theorem signed_box (hk : 2 ≤ k) (hs : k+2 ≤ n^d) (z : Grid d) (hz : z ≠ 0)
    (ho : z ∈ offsets d n) :
    boxKernel ((k:ℝ)/(n:ℝ)^d) (uniform k : Finset (Site d n) → ℝ) z < 0 := by
  obtain ⟨x,y,rfl⟩ := (mem_offsets z).mp ho
  have hxy : x ≠ y := fun h => hz ((diff_zero_iff x y).mpr h)
  obtain ⟨j,h | h⟩ := rep_cover x y hxy
  · rw [boxKernel,h,extend_rep]
    exact negative_rep hk hs j
  · rw [boxKernel,h,extend_even,extend_rep]
    exact negative_rep hk hs j

theorem rational_parameters (hd : 2 ≤ d) (hp : 0 < p) (hpq : p < q) (r : ℕ) :
    ∃ n k : ℕ, r ≤ n ∧ 2*OldGroups.diameter q+2*q ≤ n ∧ 2 ≤ k ∧ k+2 ≤ n^d ∧
      (k:ℝ)/(n:ℝ)^d = (p:ℝ)/q := by
  let b := 2*OldGroups.diameter q+2*q+r+2
  let n := q*b
  let m := b*n^(d-1)
  have hn : b ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  have hb : 2 ≤ b := by unfold b; omega
  have hn' : 0 < n := by omega
  have hm : b ≤ m := Nat.le_mul_of_pos_right _ (pow_pos hn' _)
  have he : n^d = q*m := by
    calc
      _ = n^(1+(d-1)) := by rw [show 1+(d-1) = d by omega]
      _ = n*n^(d-1) := by rw [pow_add,pow_one]
      _ = q*m := Nat.mul_assoc _ _ _
  have hq : 0 < q := by omega
  have hkm : m ≤ p*m := Nat.le_mul_of_pos_left _ hp
  have hsm := Nat.mul_le_mul_right m hpq
  rw [Nat.succ_mul] at hsm
  refine ⟨n,p*m,?_,?_,by omega,by omega,?_⟩
  · unfold b at hn
    omega
  · unfold b at hn
    omega
  · have hn0 : (n:ℝ)^d ≠ 0 := by positivity
    have hq0 : (q:ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hn0 hq0,← Nat.cast_pow,he]
    push_cast
    ring

theorem rational_signs (hd : 2 ≤ d) (hp : 0 < p) (hpq : p < q) :
    ∃ C : Grid d → ℝ, FinitaryCovariance ((p:ℝ)/q) C ∧
      (∀ z, z ≠ 0 → C z ≤ 0) ∧ (∀ i : Fin d, C (step i 1) < 0) := by
  obtain ⟨n,k,hn,hb,hk,hs,he⟩ := rational_parameters hd hp hpq 2
  let U := (uniform k : Finset (Site d n) → ℝ)
  let φ := (k:ℝ)/(n:ℝ)^d
  refine ⟨boxKernel φ U,?_,?_,?_⟩
  · rw [← he]
    exact witness_nonempty hd (by omega) hb hk hs hpq.le he
  · intro z hz
    by_cases ho : z ∈ offsets d n
    · exact (signed_box hk hs z hz ho).le
    · exact le_of_eq (extend_off φ _ z hz ho)
  · intro i
    exact signed_box hk hs _ (step_offset hn i).1 (step_offset hn i).2

#print axioms boxKernel
#print axioms Approximable
#print axioms mix_distance
#print axioms small_mixture
#print axioms approximate_legal
#print axioms signed_box
#print axioms rational_parameters
#print axioms rational_signs
end Paper1.Closure
end
