import Pilot.Paper1Tail.PlanarLatticeCells

/-! A single site label contains a uniform point for every finite relative
shape. The coordinates form a countable product. Empty shapes are given
a harmless Dirac law for totality outside the regular event. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped ENNReal Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1900000

abbrev Jitter := Finset Site → Plane

def shapeLaw (s : Finset Site) : Measure Plane :=
  if s.Nonempty then cellLaw (region s) else Measure.dirac 0

instance shape_prob (s : Finset Site) : IsProbabilityMeasure (shapeLaw s) := by
  unfold shapeLaw
  split
  next h =>
    apply cell_prob
    rw [region_area]
    exact_mod_cast card_pos.mpr h
  next => infer_instance

def jitterLaw : Measure Jitter := Measure.infinitePi shapeLaw

instance jitter_prob : IsProbabilityMeasure jitterLaw := by unfold jitterLaw; infer_instance

theorem jitter_eval (s : Finset Site) :
    MeasurePreserving (fun u : Jitter => u s) jitterLaw (shapeLaw s) := by
  refine ⟨measurable_pi_apply _,?_⟩
  ext D hD
  rw [Measure.map_apply (measurable_pi_apply s) hD]
  have h := Measure.infinitePi_pi shapeLaw (s:={s}) (t:=fun _ => D) (fun _ _ => hD)
  simpa [jitterLaw,Set.pi,Set.preimage] using h

def relative (c : Site) (s : Finset Site) := s.image (· - c)

theorem relative_back (c : Site) (s : Finset Site) : (relative c s).image (c+·) = s := by
  simp [relative,image_image,Function.comp_def]

theorem relative_shift (b c : Site) (s : Finset Site) :
    relative (b+c) (s.image (b+·)) = relative c s := by
  simp only [relative,image_image,Function.comp_def,add_sub_add_left_eq_sub]

theorem relative_region (c : Site) (s : Finset Site) :
    (point c + ·) ⁻¹' region s = region (relative c s) := by
  ext x
  simpa only [Set.mem_preimage,relative_back] using region_translate (relative c s) c x

theorem relative_law (c : Site) (s : Finset Site) :
    MeasurePreserving (point c + ·) (cellLaw (region (relative c s))) (cellLaw (region s)) := by
  have hm : Measurable (point c + ·) := measurable_const.add measurable_id
  refine ⟨hm,?_⟩
  ext D hD
  rw [Measure.map_apply hm hD,cellLaw,cellLaw,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply (hm hD),Measure.restrict_apply hD,← relative_region,
    ← Set.preimage_inter,measure_preimage_add,measure_preimage_add]

def place (c : Site) (s : Finset Site) (u : Jitter) := point c + u (relative c s)

theorem place_law (c : Site) {s : Finset Site} (hs : s.Nonempty) :
    MeasurePreserving (place c s) jitterLaw (cellLaw (region s)) := by
  have he := jitter_eval (relative c s)
  rw [shapeLaw,if_pos (show (relative c s).Nonempty from hs.image _)] at he
  exact (relative_law c s).comp he

theorem place_shift (b c : Site) (s : Finset Site) (u : Jitter) :
    place (b+c) (s.image (b+·)) u = point b + place c s u := by
  rw [place,relative_shift,point_add,add_assoc,place]

#print axioms shape_prob
#print axioms jitter_prob
#print axioms jitter_eval
#print axioms relative_back
#print axioms relative_shift
#print axioms relative_region
#print axioms relative_law
#print axioms place_law
#print axioms place_shift
end Paper1Tail.Planar.Lattice
end
