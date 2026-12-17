import Pilot.Paper1Tail.PlanarLattice

/-! A cell consisting of any finite set of sites has area equal to its
cardinality. Its continuum and discrete membership tests agree exactly. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Set
open scoped ENNReal Function
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1500000

def region (s : Finset Site) : Set Plane := {x | index x ∈ s}

theorem region_eq (s : Finset Site) : region s = ⋃ a ∈ s, square a := by
  ext x
  simp only [region,square,mem_setOf_eq,mem_iUnion]
  exact ⟨fun h => ⟨index x,h,rfl⟩,by rintro ⟨a,h,ha⟩; rwa [ha]⟩

theorem region_meas (s : Finset Site) : MeasurableSet (region s) := by
  rw [region_eq]
  exact MeasurableSet.biUnion s.countable_toSet (fun a _ => square_meas a)

theorem region_volume (s : Finset Site) : volume (region s) = s.card := by
  rw [region_eq,measure_biUnion_finset (fun _ _ _ _ h => square_disjoint h) (fun a _ => square_meas a)]
  simp [square_volume]

theorem region_area (s : Finset Site) : volume.real (region s) = (s.card:ℝ) := by
  simp [Measure.real,region_volume]

theorem point_region (s : Finset Site) (a : Site) : point a ∈ region s ↔ a ∈ s := by
  simp [region,index_point]

theorem region_disjoint {s t : Finset Site} : Disjoint (region s) (region t) ↔ Disjoint s t := by
  rw [Set.disjoint_left,Finset.disjoint_left]
  exact ⟨fun he a ha hb => he ((point_region s a).mpr ha) ((point_region t a).mpr hb),
    fun he x hx hy => he (a:=index x) hx hy⟩

theorem region_translate (s : Finset Site) (a : Site) (x : Plane) :
    point a + x ∈ region (s.image (a+·)) ↔ x ∈ region s := by
  simp [region,index_translate]

theorem address_lattice (p : ℕ → Site → Site) (n : ℕ) (x : Plane) :
    address (point ∘ index) (fun j => point ∘ p j ∘ index) n x =
      point (Nat.rec (motive:=fun _ => Site) (index x) (fun j a => p j a) n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [address,Function.comp_apply,ih,index_point]

#print axioms region_eq
#print axioms region_meas
#print axioms region_volume
#print axioms region_area
#print axioms point_region
#print axioms region_disjoint
#print axioms region_translate
#print axioms address_lattice
end Paper1Tail.Planar.Lattice
end
