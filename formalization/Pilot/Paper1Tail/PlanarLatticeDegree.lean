import Pilot.Paper1Tail.PlanarLatticeTable
import Pilot.Paper1Tail.PlanarLatticeLocal

/-! The number of choices and incoming arrows is uniformly bounded,
independently of the lattice scale B and of the level. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2400000
variable {B J : ℝ} {r : Priorities} {u : Pool Site} (hr : regular B r) (hB : 100 ≤ B)
  (hu : ∀ i, u i ∈ Set.Ico (0:ℝ) 1) (hc : completed B r u) (hJ : 0 < J)

def capacity (J : ℝ) := ⌈16*(200*J+4+4)^2⌉₊

include hr hB hu hc hJ

theorem center_capacity (c : Fin 4) (j : ℕ) (x : Site) (T : Finset Site)
    (ht : ∀ y ∈ T, ticket B r u c y j) (hd : ∀ y ∈ T, dist (point y) (point x) ≤ span B J j) :
    T.card ≤ capacity J := by
  let f : T → Bottom B r := fun y => ⟨y.val,(ht _ y.property).1⟩
  let F := T.attach.image f
  have hi : Function.Injective f := by
    intro y z h
    exact Subtype.ext (congrArg (fun a : Bottom B r => a.val) h)
  have hF : F.card = T.card := by simp only [F,card_image_of_injective _ hi,card_attach]
  have h : (F.card:ℝ) ≤ 16*(200*J+4+4)^2 := by
    refine exit_packing hr hB hu hc (by positivity : 0 ≤ 200*J+4) c j (point x) F ?_ ?_
    · intro q hq
      obtain ⟨y,_,rfl⟩ := mem_image.mp hq
      exact ((ticket_iff hc _ _ _).mp (ht _ y.property)).2
    · intro q hq
      obtain ⟨y,_,rfl⟩ := mem_image.mp hq
      refine ⟨point y.val,?_,hd _ y.property⟩
      apply (territory_mem B r).mpr
      rw [index_point]
      exact bottom_self hr (f y)
  rw [hF] at h
  exact_mod_cast h.trans (Nat.le_ceil _)

theorem search_capacity (c : Fin 4) (j : ℕ) (x : Site) :
    (search B J r u c x j).card ≤ capacity J := by
  let T := search B J r u c x j
  rw [← card_image_of_injective T (add_right_injective x)]
  refine center_capacity hr hB hu hc hJ c (j+1) x _ ?_ ?_
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hv).2
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact ((search_iff hc _ _ _).mp hv).1.trans
      (mul_le_mul_of_nonneg_left (radius_mono (Nat.le_succ j) hB) (by positivity))

theorem triples_capacity (n : Post) (j : ℕ) : (triples B J r u n j).card ≤ capacity J ^ 3 := by
  rw [triples,Fintype.card_piFinset]
  refine le_trans (prod_le_prod (g:=fun _ => capacity J) (fun _ _ => Nat.zero_le _) (fun i _ => search_capacity hr hB hu hc hJ _ _ _)) ?_
  simp

theorem incoming_capacity (n : Post) (j : ℕ) : (incoming B J r u n j).card ≤ 4*capacity J := by
  cases j with
  | zero => simp [incoming]
  | succ j =>
    let T := incoming B J r u n (j+1)
    let S (c : Fin 4) := (around (span B J j) n.2).filter fun y => ticket B r u c y j
    have hh (c : Fin 4) : (S c).card ≤ capacity J := center_capacity hr hB hu hc hJ c j n.2 _
      (fun _ hy => (mem_filter.mp hy).2) (fun _ hy => around_mem.mp (mem_filter.mp hy).1)
    have ht : T ⊆ univ.biUnion (fun c : Fin 4 => (S c).image (Prod.mk c)) := by
      rintro ⟨c,y⟩ hy
      obtain ⟨hm,hx⟩ := mem_filter.mp hy
      exact mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨y,mem_filter.mpr ⟨(mem_product.mp hm).2,hx⟩,rfl⟩⟩
    refine (card_le_card ht).trans (card_biUnion_le.trans ?_)
    refine le_trans (sum_le_sum (g:=fun _ => capacity J) fun c _ => card_image_le.trans (hh c)) ?_
    simp

#print axioms center_capacity
#print axioms search_capacity
#print axioms triples_capacity
#print axioms incoming_capacity
end Paper1Tail.Planar.Lattice
end
