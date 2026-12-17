import Pilot.Paper3.FPSCompare
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Projection

/-! Paper 3, Proposition on the FPS criterion. Lebesgue slicing of the unit ball, disjoint spherical caps via a volume-preserving reflection, and integration against the independent radius give the exact two-point coefficient in every positive dimension. -/
open MeasureTheory ProbabilityTheory Real Set Metric MeasureTheory.Measure
open scoped InnerProductSpace
noncomputable section
namespace Paper3.BallSlice
open Paper3.FPS
set_option maxHeartbeats 1000000

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def B (n : ℕ) : Set (E n) := closedBall 0 1
def V (n : ℕ) : ℝ := volume.real (B n)
def law (n : ℕ) := ProbabilityTheory.cond volume (B n)
instance law_prob (n : ℕ) : IsProbabilityMeasure (law n) :=
  cond_isProbabilityMeasure_of_finite
    (measure_closedBall_pos volume (0 : E n) zero_lt_one).ne' measure_closedBall_lt_top.ne

theorem V_pos (n : ℕ) : 0 < V n :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne

def join (n : ℕ) : ℝ × E n ≃ᵐ E (n+1) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (EuclideanSpace.measurableEquiv (Fin n))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm).trans
    (EuclideanSpace.measurableEquiv (Fin (n+1))).symm

theorem join_preserving (n : ℕ) : MeasurePreserving (join n) (volume.prod volume) volume := by
  exact (MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_measurableEquiv (Fin (n+1)))).comp
    ((MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        (EuclideanSpace.volume_preserving_measurableEquiv (Fin n))))

theorem join_coord (n : ℕ) (t : ℝ) (y : E n) :
    (fun i => join n (t,y) i) = Fin.cons t (fun i => y i) := by
  change (0 : Fin (n+1)).insertNth (α := fun _ => ℝ) t (fun i => y i) = _
  exact Fin.insertNth_zero' _ _

theorem norm_split {n : ℕ} (t : ℝ) (y : E n) :
    ‖join n (t,y)‖ ^ 2 = t^2 + ‖y‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, PiLp.norm_sq_eq_of_L2]
  have h := join_coord n t y
  have h' : ∀ i, join n (t,y) i = (@Fin.cons n (fun _ => ℝ) t (fun i => y i)) i := fun i => congrFun h i
  simp only [h', Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]

def cap (n : ℕ) (s : Set ℝ) : Set (E (n+1)) := B (n+1) ∩ {x | x 0 ∈ s}

theorem cap_meas (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet (cap n s) :=
  measurableSet_closedBall.inter ((show Continuous (fun x : E (n+1) => x 0) by fun_prop).measurable hs)

theorem cap_fiber (n : ℕ) (s : Set ℝ) (h : s ⊆ Icc 0 1) (t : ℝ) (y : E n) :
    join n (t,y) ∈ cap n s ↔ t ∈ s ∧ y ∈ closedBall 0 (root t) := by
  have ht : join n (t,y) 0 = t := by simpa using congrFun (join_coord n t y) 0
  simp only [cap, mem_inter_iff, B, mem_closedBall, dist_zero_right, mem_setOf_eq, ht]
  by_cases hm : t ∈ s
  · have hx := h hm
    have hh : 0 ≤ 1 - t ^ 2 := by nlinarith [hx.1,hx.2]
    rw [and_iff_left hm, and_iff_right hm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
        root, ← sq_le_sq₀ (norm_nonneg y) (sqrt_nonneg _), norm_split, sq_sqrt hh]
    constructor <;> intro hh' <;> linarith
  · simp [hm]

theorem cap_slice (n : ℕ) (s : Set ℝ) (hs : MeasurableSet s) (h : s ⊆ Icc 0 1) :
    volume.real (cap n s) = (∫ t in s, weight (n+1) t) * V n := by
  let f : E (n+1) → ℝ := (cap n s).indicator (fun _ => 1)
  have hf : Integrable f volume := by
    apply (integrable_indicator_iff (cap_meas n hs)).mpr
    exact integrableOn_const.mpr (Or.inr ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top))
  have hi := ((join_preserving n).integrable_comp hf.aestronglyMeasurable).mpr hf
  have he : volume.real (cap n s) = ∫ x, f x := (integral_indicator_one (cap_meas n hs)).symm
  rw [he, ← (join_preserving n).integral_comp' f, integral_prod (fun x => f (join n x)) hi,
    ← integral_mul_const, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ s
  · have hh : (fun y => f (join n (t,y))) =
        (closedBall (0 : E n) (root t)).indicator (fun _ => (1:ℝ)) := by
      ext y
      by_cases hm : y ∈ closedBall 0 (root t)
      · exact (indicator_of_mem ((cap_fiber n s h t y).mpr ⟨ht,hm⟩) _).trans (indicator_of_mem hm (fun _ => (1:ℝ))).symm
      · exact (indicator_of_not_mem (mt (cap_fiber n s h t y).mp (fun hy => hm hy.2)) _).trans (indicator_of_not_mem hm (fun _ => (1:ℝ))).symm
    rw [hh, integral_indicator_const (1:ℝ) measurableSet_closedBall, smul_eq_mul, mul_one,
      indicator_of_mem ht, Measure.addHaar_real_closedBall' volume _ (show 0 ≤ root t from sqrt_nonneg _),
      finrank_euclideanSpace_fin]
    simp [weight,V,B,root]
  · simp [f, indicator,cap_fiber n s h,ht]


def axis (n : ℕ) (r : ℝ) : E (n+1) := EuclideanSpace.single 0 r

theorem coord_le {n : ℕ} {x : E (n+1)} (hx : x ∈ B (n+1)) : x 0 ≤ 1 := by
  rw [B, mem_closedBall, dist_zero_right] at hx
  have h : ‖x 0‖^2 ≤ ‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 _ x]
    exact Finset.single_le_sum (f := fun i => ‖x i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  rw [Real.norm_eq_abs, sq_abs] at h
  nlinarith [norm_nonneg x]

theorem axis_dist {n : ℕ} (r : ℝ) (x : E (n+1)) :
    ‖x - axis n r‖ ^ 2 = ‖x‖ ^ 2 - 2 * (r * x 0) + r^2 := by
  simp [axis,norm_sub_sq_real,EuclideanSpace.inner_single_right,EuclideanSpace.norm_single,Real.norm_eq_abs]

theorem cross {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : E (n+1)) (hx : x ∈ B (n+1))
    (ha : r / 2 ≤ x 0) : x ∈ closedBall (axis n r) 1 := by
  rw [B,mem_closedBall,dist_zero_right] at hx
  rw [mem_closedBall,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) zero_le_one,axis_dist]
  nlinarith [norm_nonneg x,mul_le_mul_of_nonneg_left ha hr]

theorem axis_split (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    B (n+1) ∩ closedBall (axis n r) 1 =
    cap n (Icc (r/2) 1) ∪ (fun y => axis n r - y) ⁻¹' cap n (Ioc (r/2) 1) := by
  have h0 : ∀ x : E (n+1), (axis n r - x) 0 = r - x 0 := by
    intro x
    simp [axis,EuclideanSpace.single_apply]
  have h1 : ∀ x : E (n+1), axis n r - x ∈ B (n+1) ↔ x ∈ closedBall (axis n r) 1 := by
    intro x
    rw [B,mem_closedBall,dist_zero_right,mem_closedBall,dist_eq_norm,norm_sub_rev]
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    rcases le_or_gt (r/2) (x 0) with h|h
    · exact Or.inl ⟨hx,h,coord_le hx⟩
    · exact Or.inr ⟨(h1 x).mpr hy,by change r/2 < (axis n r - x) 0; rw [h0]; linarith,coord_le ((h1 x).mpr hy)⟩
  · rintro (⟨hx,ha,_⟩|⟨hy,ha,_⟩)
    · exact ⟨hx,cross hr x hx ha⟩
    · have hm := cross hr (axis n r - x) hy ha.le
      rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg] at hm
      exact ⟨by simpa [B,mem_closedBall] using hm,(h1 x).mp hy⟩

theorem axis_volume (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (B (n+1) ∩ closedBall (axis n r) 1) =
      2 * (∫ t in Icc (r/2) 1, weight (n+1) t) * V n := by
  let A := cap n (Icc (r/2) 1)
  let C := cap n (Ioc (r/2) 1)
  let g := fun y => axis n r - y
  have hgd : Disjoint A (g ⁻¹' C) := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h : r/2 < (axis n r - x) 0 := hy.2.1
    simp [axis,EuclideanSpace.single_apply] at h
    linarith [hx.2.1]
  have hg : MeasurePreserving g volume volume := by
    have hn : MeasurePreserving (fun x : E (n+1) => -x) volume volume := (LinearIsometryEquiv.neg ℝ).measurePreserving
    simpa only [g, Function.comp_def, sub_eq_add_neg] using (measurePreserving_add_left volume (axis n r)).comp hn
  have he : volume (g ⁻¹' C) = volume C :=
    hg.measure_preimage (cap_meas n measurableSet_Ioc).nullMeasurableSet
  have hf : volume A < ⊤ := (measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top
  have hf' : volume (g ⁻¹' C) < ⊤ := he.trans_lt ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top)
  rw [axis_split n hr,measureReal_union' hgd (cap_meas n measurableSet_Icc) hf.ne hf'.ne]
  have he' : volume.real (g ⁻¹' C) = volume.real C := congrArg ENNReal.toReal he
  rw [he',cap_slice n _ measurableSet_Icc (Icc_subset_Icc (by positivity) le_rfl),
      cap_slice n _ measurableSet_Ioc (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by positivity) le_rfl)),
      integral_Icc_eq_integral_Ioc]
  ring

theorem lens_volume {n : ℕ} (x : E (n+1)) :
    volume.real (B (n+1) ∩ closedBall x 1) =
        2 * (∫ t in Icc (‖x‖/2) 1, weight (n+1) t) * V n := by
  let y := axis n ‖x‖
  let f := (Submodule.span ℝ {x-y})ᗮ.reflection
  have h : ‖x‖ = ‖y‖ := by simp [y,axis,EuclideanSpace.norm_single]
  have hfx : f x = y := Submodule.reflection_sub h
  have hs : f ⁻¹' (B (n+1) ∩ closedBall y 1) = B (n+1) ∩ closedBall x 1 := by
    ext z
    simp only [mem_preimage,mem_inter_iff,B,mem_closedBall,dist_zero_right,← hfx,f.norm_map,f.dist_map]
  have hp := f.measurePreserving.measure_preimage
    (measurableSet_closedBall.inter measurableSet_closedBall : MeasurableSet (B (n+1) ∩ closedBall y 1)).nullMeasurableSet
  change volume (f ⁻¹' (B (n+1) ∩ closedBall y 1)) = _ at hp
  rw [hs] at hp
  exact (congrArg ENNReal.toReal hp).trans (axis_volume n (norm_nonneg x))

theorem ball_volume (n : ℕ) : V (n+1) = 2 * Z (n+1) * V n := by
  have h := lens_volume (0 : E (n+1))
  rw [norm_zero,zero_div,integral_Icc_eq_integral_Ioc,show B (n+1) ∩ closedBall 0 1 = B (n+1) from inter_self _] at h
  rw [Z,intervalIntegral.integral_of_le zero_le_one]
  exact h


theorem law_real (n : ℕ) (s : Set (E n)) :
    (law n).real s = volume.real (B n ∩ s) / V n := by
  rw [measureReal_def,law,cond_apply (show MeasurableSet (B n) from measurableSet_closedBall),
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
  rfl

theorem lens_law {n : ℕ} (x : E (n+1)) :
    (law (n+1)).real (closedBall x 1) =
    (∫ t in Icc (‖x‖/2) 1, weight (n+1) t) / Z (n+1) := by
  rw [law_real, lens_volume, ball_volume]
  have hv := (V_pos n).ne'
  have hz := (Z_pos (n+1)).ne'
  field_simp
  ring

theorem radius_law (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (law n).real (closedBall 0 r) = min r 1 ^ n := by
  rw [law_real]
  have h : B n ∩ closedBall 0 r = closedBall 0 (min r 1) := by
    ext x
    simp [B,mem_closedBall,le_min_iff,and_comm]
  rw [h,Measure.addHaar_real_closedBall' volume _ (le_min hr zero_le_one), finrank_euclideanSpace_fin]
  exact mul_div_cancel_right₀ _ (V_pos n).ne'

theorem tail_radius (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (law n).real (closedBall 0 (2*t)) = 1 - tail n t := by
  rw [radius_law n (by positivity),tail]
  rcases le_total (2*t) 1 with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr (pow_le_one₀ (by positivity) h))]
    ring
  · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr (one_le_pow₀ h))]
    simp

abbrev I := Icc (0:ℝ) 1

def f (n : ℕ) (x : E n) (t : ℝ) :=
  (closedBall (0 : E n) (2*t)).indicator (fun _ => weight n t) x

theorem f_slice (n : ℕ) (x : E n) :
    (∫ t in I, f n x t) = ∫ t in Icc (‖x‖/2) 1, weight n t := by
  have hg : f n x = (Ici (‖x‖/2)).indicator (weight n) := by
    ext t
    simp [f, indicator,mem_closedBall,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  have hs : I ∩ Ici (‖x‖/2) = Icc (‖x‖/2) 1 := by
    ext t
    simp only [I,mem_inter_iff,mem_Icc,mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(by positivity : 0 ≤ ‖x‖/2).trans h.1,h.2⟩,h.1⟩⟩
  rw [hg,setIntegral_indicator measurableSet_Ici,hs]

theorem f_integrable (n : ℕ) :
    Integrable (Function.uncurry (f n)) ((law n).prod (volume.restrict I)) := by
  have hf : Integrable (fun p : E n × ℝ => weight n p.2)
      ((law n).prod (volume.restrict I)) := by
    have hw : Integrable (weight n) (volume.restrict I) :=
      (cweight n).continuousOn.integrableOn_compact isCompact_Icc
    have hh : MeasurePreserving (Prod.snd : E n × ℝ → ℝ) ((law n).prod (volume.restrict I)) (volume.restrict I) := ⟨measurable_snd, Measure.snd_prod⟩
    exact (hh.integrable_comp hw.aestronglyMeasurable).mpr hw
  have hm : MeasurableSet {p : E n × ℝ | p.1 ∈ closedBall 0 (2*p.2)} := by
    simp only [mem_closedBall,dist_zero_right]
    exact measurableSet_le measurable_fst.norm (measurable_const.mul measurable_snd)
  convert hf.indicator hm using 1


theorem f_avg (n : ℕ) :
    (∫ x, (∫ t in I, f n x t) ∂law n) = Z n - J n := by
  rw [integral_integral_swap (f_integrable n)]
  have hw : IntegrableOn (weight n) I := (cweight n).continuousOn.integrableOn_compact isCompact_Icc
  have hp : IntegrableOn (fun t => weight n t * tail n t) I :=
    ((cweight n).mul (ctail n)).continuousOn.integrableOn_compact isCompact_Icc
  rw [Z, J, intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc, ← integral_sub hw hp]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
  unfold f
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, tail_radius n ht.1]
  ring

theorem overlap_eq_succ (n : ℕ) :
    ((law (n+1)).prod (law (n+1))).real {p | dist p.1 p.2 ≤ 1} = 1 - q (n+1) := by
  let S := {p : E (n+1) × E (n+1) | dist p.1 p.2 ≤ 1}
  have hs : MeasurableSet S := measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  let g := S.indicator (fun _ => (1:ℝ))
  let m := law (n+1)
  have hi : Integrable g (m.prod m) := (integrable_const _).indicator hs
  have he : (m.prod m).real S = ∫ p, g p ∂m.prod m := (integral_indicator_one hs).symm
  change (m.prod m).real S = _
  rw [he,integral_prod g hi]
  calc
    _ = ∫ x, (∫ t in I, f (n+1) x t) / Z (n+1) ∂law (n+1) := by
      apply integral_congr_ae
      filter_upwards with x
      have hh : (fun y => g (x,y)) = (closedBall x 1).indicator (fun _ => (1:ℝ)) := by
        ext y
        simp [g,S,indicator,mem_closedBall,dist_comm x y]
      rw [hh,integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,mul_one,
        f_slice,lens_law]
    _ = 1 - q (n+1) := by
      rw [integral_div,f_avg,q,sub_div,div_self (Z_pos _).ne']

theorem overlap_eq (d : ℕ) (hd : 0 < d) :
    ((law d).prod (law d)).real {p | dist p.1 p.2 ≤ 1} = 1 - q d := by
  cases d with
  | zero => omega
  | succ n => exact overlap_eq_succ n

#print axioms V_pos
#print axioms join_preserving
#print axioms join_coord
#print axioms norm_split
#print axioms cap_meas
#print axioms cap_fiber
#print axioms cap_slice
#print axioms coord_le
#print axioms axis_dist
#print axioms cross
#print axioms axis_split
#print axioms axis_volume
#print axioms lens_volume
#print axioms ball_volume
#print axioms law_real
#print axioms lens_law
#print axioms radius_law
#print axioms tail_radius
#print axioms f_slice
#print axioms f_integrable
#print axioms f_avg
#print axioms overlap_eq_succ
#print axioms overlap_eq
end Paper3.BallSlice
