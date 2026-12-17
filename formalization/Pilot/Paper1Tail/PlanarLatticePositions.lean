import Pilot.Paper1Tail.PlanarLatticeBottom
import Pilot.Paper1Tail.PlanarLatticeJitter

/-! Uniform positions are sampled at the physical centers. A common iid
field supplies all four colors and all possible bottom shapes. -/
open MeasureTheory ProbabilityTheory Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
abbrev Cloud := Fin 4 × Site → Jitter
abbrev cloudLaw := iid jitterLaw (Fin 4 × Site)

variable (B : ℝ) (r : Priorities)

def spot (u : Cloud) (i : Fin 4) (x : Site) := place x (sites B r 0 x) (u (i,x))

def positions (u : Cloud) : Positions (Bottom B r) := fun k => spot B r u k.1 k.2.val

def moveCloud (b : Site) (u : Cloud) : Cloud := fun k => u (k.1,b+k.2)

theorem spot_meas (i : Fin 4) (x : Site) :
    Measurable (fun z : Priorities × Cloud => spot B z.1 z.2 i x) := by
  intro D hD
  have he : (fun z : Priorities × Cloud => spot B z.1 z.2 i x) ⁻¹' D =
      ⋃ s : Finset Site, {z : Priorities × Cloud | sites B z.1 0 x = s} ∩
        {z | place x s (z.2 (i,x)) ∈ D} := by
    ext z
    simp only [spot,Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨s,hs,h⟩; rwa [hs]⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro s
  have hm : Measurable (place x s) := measurable_const.add (measurable_pi_apply _)
  exact (measurable_fst (finite_fiber (sites_event B 0 x) s)).inter
    ((hm.comp ((measurable_pi_apply (i,x)).comp measurable_snd)) hD)

variable {B} (hB : 100 ≤ B)
include hB

theorem spot_shift (b : Site) (u : Cloud) (i : Fin 4) (x : Site) :
    spot B r u i (b+x) = point b + spot B (translated b r) (moveCloud b u) i x := by
  rw [spot,sites_shift r hB,place_shift]
  rfl

variable {r} (hr : regular B r)
include hr

theorem position_law (q : Bottom B r) :
    MeasurePreserving (place q.val (sites B r 0 q.val)) jitterLaw (cellLaw (cell B r q)) := by
  rw [cell,territory_region r hB]
  exact place_law _ ⟨q.val,(sites_mem r hB).mpr (bottom_self hr q)⟩

theorem positions_law : MeasurePreserving (positions B r) cloudLaw
    (locations (cell B r) (cell_pos hr hB)) := by
  let I := Fin 4 × Bottom B r
  let g : I → Fin 4 × Site := fun k => (k.1,k.2.val)
  let f : I → Jitter → Plane := fun k => place k.2.val (sites B r 0 k.2.val)
  have hg : Function.Injective g := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (Subtype.ext h₂)
  have hf (k : I) : MeasurePreserving (f k) jitterLaw (cellLaw (cell B r k.2)) :=
    position_law hB hr k.2
  have hm : Measurable (positions B r) := measurable_pi_lambda _ fun k =>
    (hf k).measurable.comp (measurable_pi_apply (g k))
  have hh := (independent_labels jitterLaw _).precomp hg
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hh
  letI : ∀ k : I, IsProbabilityMeasure (cellLaw (cell B r k.2)) := fun k => cell_prob (cell_pos hr hB k.2)
  refine ⟨hm,Measure.eq_infinitePi (fun k : I => cellLaw (cell B r k.2)) (fun s t ht => ?_)⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht)]
  have he : positions B r ⁻¹' Set.pi (↑s) t = ⋂ k ∈ s, (fun u : Cloud => u (g k)) ⁻¹' (f k ⁻¹' t k) := by
    ext u
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_iInter,Finset.mem_coe]
    rfl
  rw [he]
  refine (hh s (sets:=fun k => f k ⁻¹' t k) (fun k hk => (hf k).measurable (ht k hk))).trans
    (prod_congr rfl fun k hk => ?_)
  change cloudLaw ((fun u : Cloud => u (g k)) ⁻¹' (f k ⁻¹' t k)) = cellLaw (cell B r k.2) (t k)
  rw [← Measure.map_apply (measurable_pi_apply (g k)) ((hf k).measurable (ht k hk)),cloudLaw,
    eval_law,← Measure.map_apply (hf k).measurable (ht k hk),(hf k).map_eq]

#print axioms spot_meas
#print axioms spot_shift
#print axioms position_law
#print axioms positions_law
end Paper1Tail.Planar.Lattice
end
