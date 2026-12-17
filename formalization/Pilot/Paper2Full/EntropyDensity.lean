import Pilot.Paper2Full.EntropySharp
import Pilot.Paper2Full.PoissonWindows
import Pilot.Paper2Full.CubeTiling

/-! The specific relative entropy with homogeneous Poisson reference exists
in the extended nonnegative reals and equals the supremum over cube sizes. -/
open MeasureTheory InformationTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
open Cox
set_option maxHeartbeats 650000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ} {L h : ℝ}

theorem tile_entropy (hd : 0 < d) (hp : IsPair P Z ρ g) (hl : 0 < L) (hh : 0 < h) :
    (⌊L/h⌋₊:ℝ≥0∞)^d * klDiv (marginal P Z (cube d h))
      (marginal (law d) (draw (fun _ => ρ)) (cube d h)) ≤
    klDiv (marginal P Z (cube d L)) (marginal (law d) (draw (fun _ => ρ)) (cube d L)) := by
  have hρ : 0 ≤ ρ := hp.1
  have hq := parent_pair hd hρ
  have hA := (cube_open (d:=d) L).measurableSet
  have hD := (cube_open (d:=d) h).measurableSet
  haveI : IsProbabilityMeasure (marginal P Z (cube d L)) := isProbabilityMeasure_map
    (marginal_meas hp.measurable hA).aemeasurable
  haveI : IsProbabilityMeasure (marginal P Z (cube d h)) := isProbabilityMeasure_map
    (marginal_meas hp.measurable hD).aemeasurable
  haveI : IsProbabilityMeasure (marginal (law d) (draw (fun _ => ρ)) (cube d L)) :=
    isProbabilityMeasure_map (marginal_meas hq.measurable hA).aemeasurable
  haveI : IsProbabilityMeasure (marginal (law d) (draw (fun _ => ρ)) (cube d h)) :=
    isProbabilityMeasure_map (marginal_meas hq.measurable hD).aemeasurable
  have hi := poisson_windows hd ρ hA hD (tileShift L h) (tile_disjoint d L hh)
  have he := sharp_packing (gridBox d ⌊L/h⌋₊) (fun i => copy_meas hD (tileShift L h i)) hi
    (fun i hi => copy_law hp hD hA (v:=tileShift L h i) (tile_inside hl hh hi))
    (fun i hi => copy_law hq hD hA (v:=tileShift L h i) (tile_inside hl hh hi))
  rwa [grid_count,Nat.cast_pow] at he

theorem tile_ratio_lower (hd : 0 < d) (hp : IsPair P Z ρ g) (hl : 0 < L) (hh : 0 < h)
    {r : ℝ} (hr : 0 ≤ r) (ht : ENNReal.ofReal r ≤ klDiv (marginal P Z (cube d h))
      (marginal (law d) (draw (fun _ => ρ)) (cube d h))) :
    ENNReal.ofReal (((⌊L/h⌋₊:ℝ)/L)^d*r) ≤ ratio P Z (law d) (draw (fun _ => ρ)) L := by
  have hv := cube_volume (d:=d) hl
  unfold ratio
  apply (ENNReal.le_div_iff_mul_le (Or.inl hv.1.ne') (Or.inl hv.2.ne)).mpr
  refine le_trans ?_ (tile_entropy hd hp hl hh)
  rw [cube_mass hl,← ENNReal.ofReal_mul (by positivity),div_pow,
    show (⌊L/h⌋₊:ℝ)^d / L^d * r * L^d = (⌊L/h⌋₊:ℝ)^d * r by field_simp,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
  exact mul_le_mul_left' ht _

theorem specific_entropy (hd : 0 < d) (hp : IsPair P Z ρ g) :
    Tendsto (ratio P Z (law d) (draw (fun _ => ρ))) atTop
      (𝓝 (cubeSup P Z (law d) (draw (fun _ => ρ)))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨⟨h,hh⟩,he⟩ := lt_iSup_iff.mp ha
    change a < ratio P Z (law d) (draw (fun _ => ρ)) h at he
    have hv := cube_volume (d:=d) hh
    unfold ratio at he
    obtain ⟨r,hr,har,ht⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.mul_lt_of_lt_div he)
    have hlt : a < ENNReal.ofReal ((1/h)^d*r) := by
      rw [show (1/h)^d*r = r/h^d by rw [div_pow,one_pow]; ring,
        ENNReal.ofReal_div_of_pos (by positivity : 0 < h^d),← cube_mass (d:=d) hh]
      exact lt_of_not_ge fun e => (not_le_of_gt har) ((ENNReal.div_le_iff hv.1.ne' hv.2.ne).mp e)
    have lim := ENNReal.tendsto_ofReal (((tile_ratio_limit hh).pow d).mul_const r)
    filter_upwards [eventually_gt_atTop (0:ℝ),lim.eventually (lt_mem_nhds hlt)] with L hl hL
    exact lt_of_lt_of_le hL (tile_ratio_lower hd hp hl hh hr ht.le)
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
    exact lt_of_le_of_lt (le_iSup (fun t : {v : ℝ // 0 < v} =>
      ratio P Z (law d) (draw (fun _ => ρ)) t.val) ⟨L,hl⟩) ha

#print axioms tile_entropy
#print axioms tile_ratio_lower
#print axioms specific_entropy
end Paper2.Rare
end
