import Pilot.Paper1Tail.QuartetLabel

/-! Reservation density and disjointness after passage to the product source. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.Reserve
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ}

theorem seed_law (d : ℕ) : MeasurePreserving (seed (d:=d)) (law d) (iid uniformMark (Grid d)) := by
  have h : MeasurePreserving (fun a : Input d => a.1) (labelLaw d) uniformMark :=
    ⟨measurable_fst,by rw [labelLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩
  exact iid_action (labelLaw d) uniformMark (fun _ : Grid d => fun a => a.1) (fun _ => h)

def reserved (z : Grid d) : Set (Sample d) := seed ⁻¹' start z 3

theorem reserved_meas (z : Grid d) : MeasurableSet (reserved z) := seed_meas (start_meas z 3)

theorem reserved_prob (z : Grid d) : (law d).real (reserved z) = 1 / (7:ℝ)^d := by
  rw [reserved,(seed_law d).measureReal_preimage (start_meas z 3).nullMeasurableSet,start_density]
  norm_num

theorem reserved_joint (S : Finset (Grid d))
    (hs : ∀ x ∈ S, ∀ y ∈ S, y ≠ x → y-x ∉ box d 6) :
    (law d).real (⋂ x ∈ S, reserved x) = (1/(7:ℝ)^d)^S.card := by
  have he : (⋂ x ∈ S, reserved x) = seed ⁻¹' (⋂ x ∈ S, start x 3) := by
    ext ω
    simp [reserved]
  have hm : MeasurableSet (⋂ x ∈ S, start x 3) :=
    MeasurableSet.biInter S.countable_toSet fun _ _ => start_meas _ _
  rw [he,(seed_law d).measureReal_preimage hm.nullMeasurableSet,joint_start 3 S hs]
  norm_num

theorem tile_unique {ω : Sample d} {x u v : Grid d} (hu : u ∈ box d 1) (hv : v ∈ box d 1)
    (ha : ω ∈ reserved (x-u)) (hb : ω ∈ reserved (x-v)) : u = v := by
  have hh : x-v ∈ window (x-u) 3 := by
    rw [window_mem,box_mem]
    intro i
    have ha' := (box_mem _).mp hu i
    have hb' := (box_mem _).mp hv i
    simp only [Pi.sub_apply]
    omega
  have he := start_excludes (ω:=seed ω) (x:=x-u) (y:=x-v) (r:=3) ha hb hh
  exact (sub_right_inj.mp he).symm

#print axioms seed_law
#print axioms reserved_meas
#print axioms reserved_prob
#print axioms reserved_joint
#print axioms tile_unique
end Paper1Tail.Pairing
end
