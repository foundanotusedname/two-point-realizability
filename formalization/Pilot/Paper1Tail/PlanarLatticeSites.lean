import Pilot.Paper1Tail.PlanarLatticeTiles

/-! Exact finite site lists for the random hierarchy. Even when the input
is exceptional, bounded searches move sites by at most the search radius. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Finset Metric
open scoped Classical Real
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2200000
variable (B : ℝ) (r : Priorities)

def around (s : ℝ) (c : Site) := (disk s).image (c+·)

theorem around_mem {s : ℝ} {x c : Site} : x ∈ around s c ↔ dist (point x) (point c) ≤ s := by
  rw [around,mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [dist_comm,← offset_dist,add_sub_cancel_left]
    exact disk_mem.mp hu
  · intro h
    exact ⟨x-c,disk_mem.mpr (by rw [offset_dist,dist_comm]; exact h),add_sub_cancel c x⟩

theorem parent_bound (V : Site → Prop) {s : ℝ} (hs : 0 ≤ s) (x : Site) :
    dist (point x) (point (parent V s x)) ≤ s := by
  rw [← offset_dist,parent,add_sub_cancel_left]
  by_cases ha : (candidates V s x).Nonempty
  · exact disk_mem.mp (mem_filter.mp (first_spec _ ha).1).1
  · simpa [first,ha,point_zero] using hs

def sites (j : ℕ) (c : Site) :=
  (around (2*(B*100^j)) c).filter (fun a => ancestor B r (j+1) a = c)

theorem sites_event (j : ℕ) (c a : Site) : MeasurableSet {w | a ∈ sites B w j c} := by
  simp only [sites,mem_filter,Set.setOf_and]
  exact (MeasurableSet.const _).inter ((ancestor_meas B (j+1) a) (measurableSet_singleton c))

variable {B} (hB : 100 ≤ B)
include hB

theorem ancestor_bound (j : ℕ) (x : Site) :
    dist (point x) (point (ancestor B r (j+1) x)) ≤ 2*(B*100^j) := by
  have hb : 0 < B := by linarith
  have step (k : ℕ) : dist (point (ancestor B r k x)) (point (ancestor B r (k+1) x)) ≤ B*100^k :=
    parent_bound (mesh point B r (k+1)) (by positivity) _
  induction j with
  | zero => exact (step 0).trans (by rw [pow_zero,mul_one]; linarith)
  | succ j ih =>
    have h := (dist_triangle (point x) _ _).trans (add_le_add ih (step (j+1)))
    rw [pow_succ] at h ⊢
    linarith [show 0 < B*100^j by positivity]

theorem sites_mem {j : ℕ} {c a : Site} : a ∈ sites B r j c ↔ ancestor B r (j+1) a = c := by
  rw [sites,mem_filter,and_iff_right_of_imp]
  rintro rfl
  exact around_mem.mpr (ancestor_bound r hB j a)

theorem sites_shift (b : Site) (j : ℕ) (c : Site) :
    sites B r j (b+c) = (sites B (translated b r) j c).image (b+·) := by
  ext x
  obtain ⟨a,rfl⟩ : ∃ a, x = b+a := ⟨x-b,(add_sub_cancel _ _).symm⟩
  simp [sites_mem r hB,ancestor_shift,sites_mem (translated b r) hB]

theorem territory_region (j : ℕ) (c : Site) : territory B r j c = region (sites B r j c) := by
  ext x
  rw [territory_mem,region,Set.mem_setOf_eq,sites_mem r hB]

theorem territory_card (j : ℕ) (c : Site) : volume.real (territory B r j c) = (sites B r j c).card := by
  rw [territory_region r hB,region_area]

theorem size_bounds (hr : regular B r) {j : ℕ} {c : Site} (hc : mesh point B r (j+1) c) :
    π/16*(B*100^j)^2 ≤ ((sites B r j c).card:ℝ) ∧
    ((sites B r j c).card:ℝ) ≤ 4*π*(B*100^j)^2 := by
  rw [← territory_card r hB]
  exact territory_area hr hB hc

#print axioms around_mem
#print axioms parent_bound
#print axioms sites_event
#print axioms ancestor_bound
#print axioms sites_mem
#print axioms sites_shift
#print axioms territory_region
#print axioms territory_card
#print axioms size_bounds
end Paper1Tail.Planar.Lattice
end
