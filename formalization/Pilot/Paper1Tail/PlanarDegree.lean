import Pilot.Paper1Tail.PlanarCenters

/-! Disk estimates for candidates, including the initial lattice. Radii
are measured in units of 100^i, a lower bound for their separation. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
open scoped Real
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} (q : I → Plane)

theorem separated_disk {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (A : I → Prop) (hsep : ∀ x y, A x → A y → x ≠ y → s ≤ dist (q x) (q y)) (o : Plane) :
    ∃ T : Finset I, (∀ x, x ∈ T ↔ A x ∧ dist (q x) o ≤ L*s) ∧ (T.card:ℝ) ≤ 16*(L+1)^2 := by
  let V := {x | A x ∧ dist (q x) o ≤ L*s}
  have hc (T : Finset I) (hT : (↑T : Set I) ⊆ V) : (T.card:ℝ) ≤ 16*(L+1)^2 := by
    refine area_packing T (fun x => ball (q x) (s/4)) o hs (by positivity)
      (fun _ _ => measurableSet_ball) ?_ ?_ ?_
    · intro x hx y hy hne
      exact Set.disjoint_left.mpr fun z hz hz' => by
        rw [mem_ball] at hz hz'
        linarith [dist_triangle (q x) z (q y),dist_comm z (q x),hsep x y (hT hx).1 (hT hy).1 hne]
    · intro x _
      rw [disk_area _ (by positivity)]
      linarith
    · intro x hx z hz
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z (q x) o,(hT hx).2]
  have hf : V.Finite := by
    by_contra hn
    obtain ⟨n,hn'⟩ := exists_nat_gt (16*(L+1)^2)
    obtain ⟨T,hT,he⟩ := Set.Infinite.exists_subset_card_eq hn n
    exact not_le_of_gt hn' (he ▸ hc T hT)
  exact ⟨hf.toFinset,fun _ => hf.mem_toFinset,hc _ hf.coe_toFinset.subset⟩

variable {B : ℝ} (hq : ∀ x y, x ≠ y → 1 ≤ dist (q x) (q y)) (hB : 100 ≤ B)
    (r : ℕ → I → ℝ) (hr : ∀ i, Function.Injective (r i))
include hq hB hr

theorem mesh_spaced (i : ℕ) (x y : I) (hx : mesh q B r i x) (hy : mesh q B r i y) (hne : x ≠ y) :
    (100:ℝ)^i ≤ dist (q x) (q y) := by
  cases i with
  | zero => simpa using hq x y hne
  | succ i =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_right hB (by positivity)).trans (mesh_sep q B r (hr i) hx hy hne).le

theorem mesh_degree (i : ℕ) : ∃ N : I → Finset I,
    (∀ x y, mesh q B r i x → conflict q B i x y → mesh q B r i y → y ∈ N x) ∧
    (∀ x, (N x).card ≤ ⌈16*(B+1)^2⌉₊) := by
  choose N hN hc using fun x => separated_disk q (by positivity : 0 < (100:ℝ)^i)
    (by linarith : 0 ≤ B) (mesh q B r i) (mesh_spaced q hq hB r hr i) (q x)
  refine ⟨N,fun x y _ h hy => (hN x y).mpr ⟨hy,?_⟩,fun x => ?_⟩
  · rw [dist_comm]
    exact h
  · exact_mod_cast (hc x).trans (Nat.le_ceil _)

#print axioms separated_disk
#print axioms mesh_spaced
#print axioms mesh_degree
end Paper1Tail.Planar
end
