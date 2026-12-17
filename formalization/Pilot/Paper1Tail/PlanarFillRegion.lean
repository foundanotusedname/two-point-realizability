import Pilot.Paper1Tail.PlanarFillRows
import Pilot.Paper1Tail.PlanarRow
import Pilot.Paper1Tail.PlanarLatticeCells
import Pilot.Paper1Tail.PlanarLatticeNearest

/-! The continuum form gives a finite zero row on the lattice. The
finite set of centers used here is the image of the actual disk of
site offsets. Even empty cells away from this set cause no extra term. -/
open MeasureTheory Metric Finset Paper1Tail.Kernel Paper1Tail.Planar.Lattice
open scoped ENNReal
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 1800000
variable {ε S Λ B φ : ℝ} {owner : Site → Site} {cell : Site → Finset Site} {x y : Site}

def countForm (ε S Λ : ℝ) (cell : Site → Finset Site) (a b : Site) :=
  4*Λ * Planar.H ε S (region (cell a)) (region (cell b))

def nearCenters (owner : Site → Site) (x : Site) (r : ℝ) : Finset Site :=
  (disk r).image (fun u => owner (x+u))

theorem region_owner (hc : ∀ u b, u ∈ cell b ↔ owner u = b) (x : Site) :
    point x ∈ region (cell (owner x)) := (point_region _ _).mpr ((hc x _).mpr rfl)

theorem region_finite (a : Finset Site) : volume (region a) ≠ ∞ := by
  rw [region_volume]
  exact ENNReal.natCast_ne_top _

theorem near_bound (hc : ∀ u b, u ∈ cell b ↔ owner u = b)
    (hd : ∀ a, ∀ u ∈ region (cell a), ∀ v ∈ region (cell a), dist u v ≤ 4*B)
    {u v : Plane} (hu : u ∈ region (cell (owner x))) (hv : v ∈ region (cell (owner y)))
    (h : dist u v ≤ 2*S) : dist (point x) (point y) ≤ 2*S+8*B := by
  linarith [dist_triangle (point x) u (point y),dist_triangle u v (point y),
    hd _ _ (region_owner hc x) u hu,hd _ v hv _ (region_owner hc y)]

theorem center_in (owner : Site → Site) {r : ℝ} (h : dist (point x) (point y) ≤ r) :
    owner y ∈ nearCenters owner x r := by
  exact mem_image.mpr ⟨y-x,disk_mem.mpr ((offset_dist x y).trans_le h),by rw [add_sub_cancel]⟩

theorem center_cover (hc : ∀ u b, u ∈ cell b ↔ owner u = b)
    (hd : ∀ a, ∀ u ∈ region (cell a), ∀ v ∈ region (cell a), dist u v ≤ 4*B)
    (x : Site) (u : Plane) (hu : u ∈ region (cell (owner x))) (v : Plane) (h : dist u v ≤ 2*S) :
    ∃! b, b ∈ nearCenters owner x (2*S+8*B) ∧ v ∈ region (cell b) := by
  have hv : v ∈ region (cell (owner (index v))) := (hc (index v) _).mpr rfl
  exact ⟨owner (index v),⟨center_in owner (near_bound hc hd hu hv h),hv⟩,
    fun b hb => ((hc (index v) b).mp hb.2).symm⟩

theorem countForm_off (he : 0 < ε) (ht : closedBall Planar.equilateral ε ⊆ {u | Planar.Good u})
    (hs : 0 < S) (hl : 0 ≤ Λ) (hc : ∀ u b, u ∈ cell b ↔ owner u = b)
    {a b : Site} (hab : a ≠ b) : countForm ε S Λ cell a b ≤ 0 := by
  have hh : Disjoint (cell a) (cell b) := Finset.disjoint_left.mpr fun z ha hb =>
    hab (((hc z a).mp ha).symm.trans ((hc z b).mp hb))
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Planar.H_disjoint he ht hs
    (region_meas _) (region_meas _) (region_finite _) (region_disjoint.mpr hh))

theorem countForm_zero (he : 0 < ε) (ht : closedBall Planar.equilateral ε ⊆ {u | Planar.Good u})
    (hs : 0 < S) (hc : ∀ u b, u ∈ cell b ↔ owner u = b)
    (hd : ∀ a, ∀ u ∈ region (cell a), ∀ v ∈ region (cell a), dist u v ≤ 4*B)
    (Λ : ℝ) (x b : Site) (hb : b ∉ nearCenters owner x (2*S+8*B)) :
    countForm ε S Λ cell (owner x) b = 0 := by
  unfold countForm
  rw [Planar.H_far he ht hs (region_meas _) (region_meas _) (region_finite _),mul_zero]
  intro u hu v hv
  by_contra! h
  obtain ⟨c,⟨hcm,hcv⟩,_⟩ := center_cover hc hd x u hu v h
  have hh : c = b := ((hc (index v) c).mp hcv).symm.trans ((hc (index v) b).mp hv)
  exact hb (hh ▸ hcm)

theorem region_row (he : 0 < ε) (ht : closedBall Planar.equilateral ε ⊆ {u | Planar.Good u})
    (hs : 0 < S) (hc : ∀ u b, u ∈ cell b ↔ owner u = b)
    (hd : ∀ a, ∀ u ∈ region (cell a), ∀ v ∈ region (cell a), dist u v ≤ 4*B)
    (hn : 2 ≤ (cell (owner x)).card) (φ Λ : ℝ) :
    HasSum (entry φ owner cell (countForm ε S Λ cell) x) 0 := by
  let D := nearCenters owner x (2*S+8*B)
  have hx : owner x ∈ D := center_in owner (near_bound hc hd (region_owner hc x)
    (region_owner hc x) (by rw [dist_self]; positivity : dist (point x) (point x) ≤ 2*S))
  refine entry_row φ hc D hx hn ?_ (countForm_zero he ht hs hc hd Λ x) ?_
  · intro b hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    exact ⟨x+u,(hc _ _).mpr rfl⟩
  · have hz := Planar.H_row he ht hs D (fun i => region (cell i)) (region_meas _)
      (fun i _ => region_meas _) (region_finite _) (center_cover hc hd x)
    unfold countForm
    rw [← Finset.mul_sum,hz,mul_zero]

theorem region_support (he : 0 < ε) (ht : closedBall Planar.equilateral ε ⊆ {u | Planar.Good u})
    (hs : 0 < S) (hc : ∀ u b, u ∈ cell b ↔ owner u = b)
    (hd : ∀ a, ∀ u ∈ region (cell a), ∀ v ∈ region (cell a), dist u v ≤ 4*B)
    (φ Λ : ℝ) (h : 2*S+8*B < dist (point x) (point y)) :
    entry φ owner cell (countForm ε S Λ cell) x y = 0 := by
  have hh : ∀ u ∈ region (cell (owner x)), ∀ v ∈ region (cell (owner y)), 2*S < dist u v := by
    intro u hu v hv
    exact lt_of_not_ge (fun g => (not_le.mpr h) (near_bound hc hd hu hv g))
  have ha : owner x ≠ owner y := by
    intro g
    have hy := region_owner hc x
    have hz := hh _ hy (point x) (g ▸ hy)
    rw [dist_self] at hz
    linarith
  have hn : x ≠ y := fun e => ha (congrArg owner e)
  simp only [entry,if_neg hn,if_neg ha,countForm,
    Planar.H_far he ht hs (region_meas _) (region_meas _) (region_finite _) hh,mul_zero,zero_div]

#print axioms region_owner
#print axioms region_finite
#print axioms near_bound
#print axioms center_in
#print axioms center_cover
#print axioms countForm_off
#print axioms countForm_zero
#print axioms region_row
#print axioms region_support
end Paper1Tail.PlanarFill
end
