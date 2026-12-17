import Pilot.Paper1Tail.PlanarAnnuli

/-! Finite support is obtained from coverage of all nonzero columns.
This avoids any presumption of absolute convergence when reindexing. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {D Q : Type}
set_option maxHeartbeats 1500000

theorem reindex (B : Finset D) (key : D → ℕ × Fin 4 × Q) (v : D → ℝ)
    (f : ℕ → Fin 4 → Q → ℝ) (Λ : ℝ)
    (hinj : Set.InjOn key ↑B)
    (heq : ∀ b ∈ B, v b = f (key b).1 (key b).2.1 (key b).2.2)
    (hcover : ∀ j c q, f j c q ≠ 0 → ∃ b ∈ B, key b = (j,c,q)) :
    ∑ b ∈ B, Λ * v b = ∑' j, ∑ c, Λ * ∑' q, f j c q := by
  classical
  let L := B.image (fun b => (key b).1)
  have hzero (j) (hj : j ∉ L) (c : Fin 4) (q : Q) : f j c q = 0 := by
    by_contra hne
    obtain ⟨b,hb,h⟩ := hcover j c q hne
    exact hj (mem_image.mpr ⟨b,hb,congrArg Prod.fst h⟩)
  have hout (j) (hj : j ∉ L) : (∑ c, Λ * ∑' q, f j c q) = 0 := by
    simp [hzero j hj]
  have hl (b) (hb : b ∈ B) : (key b).1 ∈ L := mem_image_of_mem (fun d => (key d).1) hb
  rw [tsum_eq_sum hout,← sum_fiberwise_of_maps_to (g:=fun b => (key b).1) hl]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_fiberwise _ (fun b => (key b).2.1)]
  refine sum_congr rfl fun c _ => ?_
  let S := (B.filter (fun b => (key b).1 = j)).filter (fun b => (key b).2.1 = c)
  let g := fun b => (key b).2.2
  have hm {b} (hb : b ∈ S) : b ∈ B ∧ key b = (j,c,g b) := by
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    obtain ⟨hb,hj⟩ := mem_filter.mp hb
    exact ⟨hb,Prod.ext hj (Prod.ext hc rfl)⟩
  have hg : Set.InjOn g ↑S := by
    intro x hx y hy eq
    apply hinj (hm hx).1 (hm hy).1
    exact (hm hx).2.trans ((congrArg (fun q => (j,c,q)) eq).trans (hm hy).2.symm)
  have hz (q) (hq : q ∉ S.image g) : f j c q = 0 := by
    by_contra hne
    obtain ⟨b,hb,h⟩ := hcover j c q hne
    apply hq
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨hb,congrArg Prod.fst h⟩,
      congrArg (fun r => r.2.1) h⟩,congrArg (fun r => r.2.2) h⟩
  rw [tsum_eq_sum hz,sum_image hg,Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [heq b (hm hb).1,(hm hb).2]

#print axioms reindex
end Paper1Tail.Planar.Bridge
end
