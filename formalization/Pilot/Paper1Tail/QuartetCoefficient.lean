import Pilot.Paper1Tail.QuartetMass

/-! The negative short-edge term is paid from unused reserved squares.
The resulting coefficients vanish outside the cutoff and are nonnegative. -/
open Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.QuartetMesh
variable {d : ℕ} {A L : ℝ}

def coeff (a : Grid d → ℝ) (A L ρ : ℝ) (e z : Grid d) :=
  a z + correction a A L e z + demand A L e z - outgoing A L e z +
  if z = e then ρ - ∑' x, outgoing A L e x else 0

theorem choose_cutoff (hd : 0 < d) {ρ : ℝ} (hr : 0 < ρ) (hA : 0 < A) :
    ∃ L₀ : ℝ, 200000 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ e : Grid d, ‖e‖ ≤ 1 →
      (∑' x, outgoing A L e x) < ρ := by
  let M := 2 * (25:ℝ)^d * A / ρ
  refine ⟨max 200000 (M+1),le_max_left _ _,?_⟩
  intro L hL e he
  obtain ⟨h1,h2⟩ := max_le_iff.mp hL
  have hl : 1 ≤ L := by linarith
  refine (total_mass hd hl hA.le he).2.trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (by linarith : 0 < L) _)]
  have hs := (div_lt_iff₀ hr).mp (show M < L^d from
    (show M < L by linarith).trans_le (le_self_pow₀ hl hd.ne'))
  linarith

theorem coefficient_control (hd : 3 ≤ d) {B ρ : ℝ} (hb : 0 ≤ B) (hr : 0 < ρ) :
    ∃ A L₀ : ℝ, 0 < A ∧ 200000 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ e : Grid d, ‖e‖ ≤ 1 →
    ∀ a : Grid d → ℝ, (∀ z, 0 ≤ a z) → (∀ z, L ≤ ‖z‖ → a z ≤ B/(‖z‖^2)^d) →
    (∀ z, 0 ≤ correction a A L e z ∧ correction a A L e z ≤ 5^d * (A/(‖z‖^2)^d)) ∧
    (Function.support (coeff a A L ρ e)).Finite ∧
    (∀ z, 0 ≤ coeff a A L ρ e z) ∧
    (∀ z, ‖z‖ < L → a z ≤ coeff a A L ρ e z) ∧
    (∀ z, L ≤ ‖z‖ → coeff a A L ρ e z = 0) ∧ 0 < coeff a A L ρ e e := by
  obtain ⟨A,hA,ha⟩ := balance hd hb
  obtain ⟨L₀,h0,hL⟩ := choose_cutoff (by omega : 0 < d) hr hA
  refine ⟨A,L₀,hA,h0,?_⟩
  intro L hl e he a hn ht
  have hm := hL L hl e he
  have hc := ha L (h0.trans hl) e he a hn ht
  have hs (z : Grid d) (hz : ‖z‖ < L) : a z ≤ coeff a A L ρ e z := by
    rw [coeff,(hc z).2.2,if_neg (not_le.mpr hz)]
    have h := demand_nonneg hA.le L e z
    split <;> linarith
  have ho (z : Grid d) (hz : L ≤ ‖z‖) : coeff a A L ρ e z = 0 := by
    have hne : z ≠ e := by intro h; subst z; linarith
    rw [coeff,(hc z).2.2,if_pos hz,if_neg hne,add_zero]
  refine ⟨fun z => ⟨(hc z).1,(hc z).2.1⟩,?_,?_,hs,ho,?_⟩
  · apply (mesh (0 : Grid d) L).finite_toSet.subset
    intro z hz
    rw [Finset.mem_coe,in_mesh _ _ (by linarith),sub_zero]
    exact le_of_not_gt fun h => hz (ho z h.le)
  · intro z
    rcases lt_or_ge ‖z‖ L with hz|hz
    · exact (hn z).trans (hs z hz)
    · exact (ho z hz).symm.le
  · rw [coeff,(hc e).2.2,if_neg (by linarith : ¬L ≤ ‖e‖),if_pos rfl]
    linarith [hn e,demand_nonneg hA.le L e e]

#print axioms choose_cutoff
#print axioms coefficient_control
end Paper1Tail.QuartetMesh
end
