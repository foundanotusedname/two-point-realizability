import Pilot.Paper2Full.IndependentSum

/-! The correlation of an independent sum, obtained on the product sample
space from the ordered second factorial moment and the two cross terms. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.PairProcess
set_option maxHeartbeats 1800000
variable {d : ℕ} {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {P : Measure Ω} {Q : Measure Ψ} {Z : Ω → Measure (Space d)} {Y : Ψ → Measure (Space d)}
variable {r s : ℝ} {g h k : Space d → ℝ} {w : Space d → Space d → ℝ≥0∞}

def test (w : Space d → Space d → ℝ≥0∞) (u : Space d → ℝ≥0∞) := ∫⁻ x, ∫⁻ y, w x y * u (x-y)

theorem test_add {u v : Space d → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) (hu : Measurable u) :
    test w u + test w v = test w (u+v) := by
  have hm : Measurable (Function.uncurry fun x y => w x y * u (x-y)) :=
    hw.mul (hu.comp (measurable_fst.sub measurable_snd))
  unfold test
  rw [← lintegral_add_left hm.lintegral_prod_right]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun y => w x y * u (x-y)) := hm.comp measurable_prodMk_left
  rw [← lintegral_add_left hx]
  exact lintegral_congr fun y => (mul_add _ _ _).symm

theorem test_swap (hd : 0 < d) (hw : Measurable (Function.uncurry w)) (c : ℝ≥0∞) :
    (∫⁻ x, ∫⁻ y, away w y x * c) = test w (fun _ => c) := by
  rw [← lintegral_lintegral_swap (μ:=volume) (ν:=volume)
      (f:=fun x y => away w x y*c) ((away_meas hw).mul_const c).aemeasurable]
  exact integral_away hd w c

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem IsPair.sum_second (hz : IsPair P Z r g) (hy : IsPair Q Y s h) (hd : 0 < d)
    (he : ∀ x, (r+s)^2*k x = r^2*g x+s^2*h x+r*s+r*s) (hw : Measurable (Function.uncurry w)) :
    AEMeasurable (fun p => factorialTwo (superpose Z Y p) w) (P.prod Q) ∧
    (∫⁻ p, factorialTwo (superpose Z Y p) w ∂P.prod Q) =
       ∫⁻ x, ∫⁻ y, w x y * ENNReal.ofReal ((r+s)^2 * k (x-y)) := by
  have hf : Measure.QuasiMeasurePreserving Prod.fst (P.prod Q) P := Measure.quasiMeasurePreserving_fst
  have hs : Measure.QuasiMeasurePreserving Prod.snd (P.prod Q) Q := Measure.quasiMeasurePreserving_snd
  have hech : (fun p => factorialTwo (superpose Z Y p) w) =ᵐ[P.prod Q]
      (fun p => factorialTwo (Z p.1) w + factorialTwo (Y p.2) w +
        (∫⁻ x, ∫⁻ y, away w x y ∂Y p.2 ∂Z p.1) + (∫⁻ x, ∫⁻ y, away w y x ∂Y p.2 ∂Z p.1)) := by
    filter_upwards [hf.ae hz.locallyFinite,hs.ae hy.locallyFinite] with p hp hq
    exact factorial_sum _ _ hw
  obtain ⟨hm₁,he₁⟩ := pull_first (hz.second w hw).1 Q
  obtain ⟨hm₂,he₂⟩ := pull_second (hy.second w hw).1 P
  obtain ⟨hm₃,he₃⟩ := independent_cross hz.measurable hy.measurable hz.locallyFinite hy.locallyFinite
    hz.first hy.first (away_meas hw)
  obtain ⟨hm₄,he₄⟩ := independent_cross (w:=fun x y => away w y x)
    hz.measurable hy.measurable hz.locallyFinite hy.locallyFinite hz.first hy.first
    ((away_meas hw).comp measurable_swap)
  refine ⟨(((hm₁.add hm₂).add hm₃).add hm₄).congr hech.symm,?_⟩
  rw [lintegral_congr_ae hech,lintegral_add_right' _ hm₄,lintegral_add_right' _ hm₃,
    lintegral_add_left' hm₁,he₁,he₂,he₃,he₄,(hz.second w hw).2,(hy.second w hw).2,
    integral_away hd,test_swap hd hw]
  let u := fun x => ENNReal.ofReal (r^2 * g x)
  let v := fun x => ENNReal.ofReal (s^2 * h x)
  let c := fun _ : Space d => ENNReal.ofReal r * ENNReal.ofReal s
  have hu : Measurable u := (measurable_const.mul hz.corr_measurable).ennreal_ofReal
  have hv : Measurable v := (measurable_const.mul hy.corr_measurable).ennreal_ofReal
  have hc : Measurable c := measurable_const
  change test w u + test w v + test w c + test w c = test w (fun x => ENNReal.ofReal ((r+s)^2*k x))
  have huv : Measurable (u+v) := hu.add hv
  have huvc : Measurable (u+v+c) := huv.add hc
  rw [test_add hw hu,test_add hw huv,test_add hw huvc]
  apply congrArg (test w)
  funext x
  have h1 := mul_nonneg (sq_nonneg r) (hz.corr_nonneg x)
  have h2 := mul_nonneg (sq_nonneg s) (hy.corr_nonneg x)
  have h3 := mul_nonneg hz.intensity_nonneg hy.intensity_nonneg
  rw [he,ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h3) h3,
    ENNReal.ofReal_add (add_nonneg h1 h2) h3,ENNReal.ofReal_add h1 h2,ENNReal.ofReal_mul hz.intensity_nonneg]
  rfl

theorem IsPair.superposition (hz : IsPair P Z r g) (hy : IsPair Q Y s h) (hd : 0 < d)
    (hk : Measurable k) (hn : ∀ x, 0 ≤ k x) (he : ∀ x, (r+s)^2*k x = r^2*g x+s^2*h x+r*s+r*s) :
    IsPair (P.prod Q) (superpose Z Y) (r+s) k := by
  refine ⟨add_nonneg hz.intensity_nonneg hy.intensity_nonneg,hn,hk,superpose_meas hz.measurable hy.measurable,
    hz.sum_local hy,hz.disjoint_ae hy hd,?_,fun _ hA => hz.sum_first hy hA,fun _ hw => hz.sum_second hy hd he hw⟩
  intro v
  exact superpose_invariant hz.measurable hy.measurable (measurable_const.add measurable_id)
    (hz.stationary v) (hy.stationary v)

theorem Realizable.add (hz : Realizable d r g) (hy : Realizable d s h) (hd : 0 < d)
    (hk : Measurable k) (hn : ∀ x, 0 ≤ k x) (he : ∀ x, (r+s)^2*k x = r^2*g x+s^2*h x+r*s+r*s) :
    Realizable d (r+s) k := by
  obtain ⟨Ω,m,P,hP,Z,hZ⟩ := hz
  obtain ⟨Ψ,m',Q,hQ,Y,hY⟩ := hy
  exact ⟨Ω × Ψ,inferInstance,P.prod Q,inferInstance,superpose Z Y,hZ.superposition hY hd hk hn he⟩

#print axioms test_add
#print axioms test_swap
#print axioms IsPair.sum_second
#print axioms IsPair.superposition
#print axioms Realizable.add
end Paper2.PairProcess
end
