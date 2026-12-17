import Pilot.Paper1Tail.PlanarOrder
import Pilot.Paper1Tail.PlanarGreedy

/-! Count the descending paths in a fixed candidate graph and control
the probability that the greedy recursion needs more than n rounds. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Phase.FluxReal
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} (N : I → Finset I) (E : I → I → Prop) (A : I → Prop)

def paths : (n : ℕ) → I → Finset (Fin (n+1) → I)
  | 0, x => {fun _ => x}
  | n+1, x => (N x).biUnion fun y => (paths n y).image (fun g => Fin.cons x g)

theorem paths_card {D : ℕ} (hD : ∀ x, (N x).card ≤ D) (n : ℕ) (x : I) :
    (paths N n x).card ≤ D^n := by
  induction n generalizing x with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths,pow_succ']
    exact card_biUnion_le.trans ((sum_le_sum (fun y _ => card_image_le.trans (ih y))).trans
      (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (hD x)))

theorem cons_decreases {n : ℕ} {g : Fin (n+1) → I} {r : I → ℝ} {x : I}
    (hg : StrictAnti (r ∘ g)) (hx : r (g 0) < r x) : StrictAnti (r ∘ Fin.cons x g) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact (lt_irrefl _ hab).elim
    | succ b =>
      simp only [Function.comp_apply,Fin.cons_succ,Fin.cons_zero]
      exact lt_of_le_of_lt (hg.antitone (Fin.zero_le b)) hx
  | succ a =>
    cases b using Fin.cases with
    | zero => exact (not_lt.mpr (Fin.zero_le _) hab).elim
    | succ b =>
      simp only [Function.comp_apply,Fin.cons_succ]
      exact hg (Fin.succ_lt_succ_iff.mp hab)

variable (hne : ∀ x y, A x → E x y → A y → y ∈ N x)
include hne

theorem paths_witness (n : ℕ) (x : I) (r : I → ℝ) (h : descends E A r n x) :
    ∃ g ∈ paths N n x, g 0 = x ∧ StrictAnti (r ∘ g) := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => x,mem_singleton_self _,rfl,?_⟩
    intro a b hab
    omega
  | succ n ih =>
    obtain ⟨hx,y,hy,hd⟩ := h
    obtain ⟨g,hg,h₀,hg'⟩ := ih y hd
    refine ⟨Fin.cons x g,mem_biUnion.mpr ⟨y,hne x y hx hy.1 hy.2.1,mem_image_of_mem _ hg⟩,
      Fin.cons_zero _ _,cons_decreases hg' ?_⟩
    rw [h₀]
    exact hy.2.2

theorem path_bound {D : ℕ} (hD : ∀ x, (N x).card ≤ D) (n : ℕ) (x : I) :
    (iid uniform I).real {r | descends E A r n x} ≤ (D:ℝ)^n / (n+1).factorial := by
  have he : {r | descends E A r n x} ⊆ ⋃ g ∈ paths N n x, orderedPath g := by
    intro r hr
    obtain ⟨g,hg,-,hh⟩ := paths_witness N E A hne n x r hr
    exact Set.mem_iUnion₂.mpr ⟨g,hg,hh⟩
  refine (measureReal_mono he).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum (fun g _ => ordered_bound g)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast paths_card N hD n x) (by positivity)

#print axioms paths_card
#print axioms cons_decreases
#print axioms paths_witness
#print axioms path_bound
end Paper1Tail.Planar
end
