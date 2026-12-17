import Pilot.Paper1Closure.EuclideanOwner
import Mathlib.Tactic.LinearCombination

/-! Convexity of the actual nearest-center fibers, including the tie rule. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy
open scoped Classical
noncomputable section
namespace Paper1.Closure.Voronoi
variable {d r : ℕ} {x y z c b : Grid d} {m n : ℤ} {w : Tape d}

theorem prefer (x c b : Grid d) : key (c-x) ≤ key (b-x) ↔
    energy (c-x) < energy (b-x) ∨ energy (c-x) = energy (b-x) ∧ toLex c ≤ toLex b := by
  rw [key_le]
  have he : toLex (c-x) ≤ toLex (b-x) ↔ toLex c ≤ toLex b := by
    change toLex c - toLex x ≤ toLex b - toLex x ↔ _
    exact sub_le_sub_iff_right _
  rw [he]

theorem affine_gap (c b : Grid d) (h : ∀ i, (m+n)*y i = m*x i + n*z i) :
    (m+n)*(energy (c-y)-energy (b-y)) = m*(energy (c-x)-energy (b-x)) +
      n*(energy (c-z)-energy (b-z)) := by
  unfold energy
  simp only [← sum_sub_distrib,mul_sum,← sum_add_distrib,Pi.sub_apply]
  refine sum_congr rfl fun i _ => ?_
  linear_combination 2*(b i-c i) * h i

theorem preferred_between (hm : 0 < m) (hn : 0 < n)
    (h : ∀ i, (m+n)*y i = m*x i + n*z i)
    (hx : key (c-x) ≤ key (b-x)) (hz : key (c-z) ≤ key (b-z)) :
    key (c-y) ≤ key (b-y) := by
  rw [prefer] at hx hz ⊢
  have he := affine_gap c b h
  have hp : 0 < m+n := by omega
  have hx' : energy (c-x) ≤ energy (b-x) := hx.elim (fun t => t.le) (fun t => t.1.le)
  have hz' : energy (c-z) ≤ energy (b-z) := hz.elim (fun t => t.le) (fun t => t.1.le)
  have hx'' := mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hx')
  have hz'' := mul_nonpos_of_nonneg_of_nonpos hn.le (sub_nonpos.mpr hz')
  by_cases hh : toLex c ≤ toLex b
  · have hle : energy (c-y)-energy (b-y) ≤ 0 :=
      nonpos_of_mul_nonpos_right (he.trans_le (add_nonpos hx'' hz'')) hp
    exact (sub_nonpos.mp hle).lt_or_eq.imp id fun hq => ⟨hq,hh⟩
  · have hlt := hx.resolve_right fun t => hh t.2
    have ht := mul_neg_of_pos_of_neg hm (sub_neg.mpr hlt)
    left
    exact sub_neg.mp (neg_of_mul_neg_right (he.trans_lt (add_neg_of_neg_of_nonpos ht hz'')) hp.le)

theorem cell_iff (h : (available r w x).Nonempty) (hc : centers (ball d r) w c) :
    cellOwner r w x = c ↔ ∀ b, centers (ball d r) w b → key (c-x) ≤ key (b-x) := by
  constructor
  · rintro rfl b hb
    exact cell_comparison h hb
  · intro hh
    have he := key_injective (le_antisymm (cell_comparison h hc) (hh _ (cell_member h).1))
    have ht := congrArg (fun t => t+x) he
    simpa only [sub_add_cancel] using ht

theorem cell_convex (hw : ∀ q, (available r w q).Nonempty) (hm : 0 < m) (hn : 0 < n)
    (h : ∀ i, (m+n)*y i = m*x i + n*z i) (hx : cellOwner r w x = c)
    (hz : cellOwner r w z = c) : cellOwner r w y = c := by
  have hc : centers (ball d r) w c := hx ▸ (cell_member (hw x)).1
  refine (cell_iff (hw y) hc).mpr fun b hb => preferred_between hm hn h ?_ ?_
  · exact (cell_iff (hw x) hc).mp hx b hb
  · exact (cell_iff (hw z) hc).mp hz b hb

theorem cell_interval (hw : ∀ q, (available r w q).Nonempty) (i : Fin d)
    (hl : x i < y i) (hu : y i < z i) (he : ∀ j, j ≠ i → x j = y j ∧ z j = y j)
    (hx : cellOwner r w x = c) (hz : cellOwner r w z = c) : cellOwner r w y = c := by
  refine cell_convex hw (sub_pos.mpr hu) (sub_pos.mpr hl) ?_ hx hz
  intro j
  by_cases hji : j = i
  · subst j;ring
  · rw [(he j hji).1,(he j hji).2,add_mul]

#print axioms prefer
#print axioms affine_gap
#print axioms preferred_between
#print axioms cell_iff
#print axioms cell_convex
#print axioms cell_interval
end Paper1.Closure.Voronoi
end
