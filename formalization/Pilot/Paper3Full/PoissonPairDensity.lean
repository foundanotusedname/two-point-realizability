import Pilot.Paper3Full.PoissonRetention

/-! Paper 3, equation (two). Project the ordered factorial measure of the
marked process onto space. The test can be any nonnegative measurable
function, including tests on unbounded sets. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonPartition Paper3.PoissonExponent Set
open scoped ENNReal Convolution
noncomputable section
namespace Paper3.PoissonMarked
variable {d : ℕ} {p : ℝ → ℝ} {b : EuclideanSpace ℝ (Fin d) → ℝ}

theorem project_pair {f : SpaceTime d → SpaceTime d → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ a, ∫⁻ c, f a c ∂intensity d ∂intensity d) =
      ∫⁻ x, ∫⁻ y, ∫⁻ s in Ici (0:ℝ), ∫⁻ t in Ici (0:ℝ), f (x,s) (y,t) := by
  let τ := volume.restrict (Ici (0:ℝ))
  have ha : Measurable (fun a => ∫⁻ c, f a c ∂intensity d) := hf.lintegral_prod_right'
  unfold intensity at ha ⊢
  rw [lintegral_prod _ ha.aemeasurable]
  apply lintegral_congr
  intro x
  have hm : Measurable (fun z : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ =>
      f (x,z.1.1) (z.1.2,z.2)) := hf.comp
    ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ:=τ) (ν:=volume)
    (f:=fun s y => ∫⁻ t, f (x,s) (y,t) ∂τ) (hm.lintegral_prod_right' (ν:=τ)).aemeasurable)
  apply lintegral_congr
  intro s
  have hc : Measurable (f (x,s)) := hf.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hc.aemeasurable

theorem pair_convolution_meas (hm : Measurable b) : Measurable (b ⋆ b) := by
  have h : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      b z.2 * b (z.1 - z.2)) :=
    (hm.comp measurable_snd).mul (hm.comp (measurable_fst.sub measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

def pairKernel (p : ℝ → ℝ) (L C s t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (p s * p t * Real.exp (-((s+t) * L) + min s t * C))

def pairTime (p : ℝ → ℝ) (L C : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ici (0:ℝ), ∫⁻ t in Ici (0:ℝ), pairKernel p L C s t

def pairDensity (p : ℝ → ℝ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - b h) * pairTime p (∫ x, b x) ((b ⋆ b) h)

theorem pairKernel_meas {Ω : Type} [MeasurableSpace Ω] (hp : Measurable p) (L : ℝ)
    {C s t : Ω → ℝ} (hC : Measurable C) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun z => pairKernel p L (C z) (s z) (t z)) := by
  unfold pairKernel
  exact (((hp.comp hs).mul (hp.comp ht)).mul
    ((((hs.add ht).mul measurable_const).neg.add ((hs.min ht).mul hC)).exp)).ennreal_ofReal

theorem pairTime_meas (hp : Measurable p) (L : ℝ) : Measurable (pairTime p L) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => pairKernel p L z.1.1 z.1.2 z.2) :=
    pairKernel_meas hp L (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd
  exact (hm.lintegral_prod_right' (ν:=volume.restrict (Ici (0:ℝ)))).lintegral_prod_right'
    (ν:=volume.restrict (Ici (0:ℝ)))

theorem pairDensity_meas (hp : Measurable p) (hm : Measurable b) :
    Measurable (pairDensity p b) :=
  (measurable_const.sub hm).ennreal_ofReal.mul
    ((pairTime_meas hp _).comp (pair_convolution_meas hm))

/-- Spatial second factorial measure of the retained points as an identity
against all nonnegative measurable tests. The direct edge is outside the two
time integrals. No finiteness assumption on the test is needed. -/
theorem spatial_pair_density (hp : Measurable p) (bp : ∀ t, p t ∈ Icc 0 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (he : ∀ z, b (-z) = b z)
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) :
    (∫⁻ z, sum_two (fun a => p a.2) (escape b) (fun a c => w a.1 c.1) z
      ∂sampleLaw (intensity d)) = ∫⁻ x, ∫⁻ y, w x y * pairDensity p b (x-y) := by
  let L := ∫ x, b x
  let f := fun a c : SpaceTime d => (w a.1 c.1 * ENNReal.ofReal (1-b (a.1-c.1))) *
    pairKernel p L ((b ⋆ b) (a.1-c.1)) a.2 c.2
  have hw' : Measurable (fun z : SpaceTime d × SpaceTime d => w z.1.1 z.2.1) :=
    hw.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hd : Measurable (fun z : SpaceTime d × SpaceTime d => z.1.1 - z.2.1) :=
    (measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)
  have hf : Measurable (Function.uncurry f) :=
    (hw'.mul (measurable_const.sub (hm.comp hd)).ennreal_ofReal).mul
      (pairKernel_meas hp L ((pair_convolution_meas hm).comp hd)
        (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))
  refine (retained_two (p:=fun a => p a.2) (w:=fun a c => w a.1 c.1)
    (hp.comp measurable_snd) (fun a => bp a.2) hm hi hb he hw').trans ?_
  refine Eq.trans ?_ ((project_pair hf).trans ?_)
  · apply lintegral_congr
    intro a
    apply lintegral_congr
    intro c
    unfold f pairKernel L
    rw [ENNReal.ofReal_mul (mul_nonneg (bp a.2).1 (bp c.2).1)]
    ac_rfl
  · apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    let k := pairKernel p L ((b ⋆ b) (x-y))
    have hk : Measurable (Function.uncurry k) :=
      pairKernel_meas hp L measurable_const measurable_fst measurable_snd
    have hk' : Measurable (fun s => ∫⁻ t in Ici (0:ℝ), k s t) := hk.lintegral_prod_right'
    change (∫⁻ s in Ici (0:ℝ), ∫⁻ t in Ici (0:ℝ),
      (w x y * ENNReal.ofReal (1 - b (x-y))) * k s t) =
      w x y * (ENNReal.ofReal (1 - b (x-y)) * (∫⁻ s in Ici (0:ℝ), ∫⁻ t in Ici (0:ℝ), k s t))
    rw [← mul_assoc, ← lintegral_const_mul _ hk']
    exact lintegral_congr fun s => lintegral_const_mul _ (show Measurable (k s) from
      hk.comp (measurable_const.prodMk measurable_id))

#print axioms project_pair
#print axioms pair_convolution_meas
#print axioms pairKernel
#print axioms pairTime
#print axioms pairDensity
#print axioms pairKernel_meas
#print axioms pairTime_meas
#print axioms pairDensity_meas
#print axioms spatial_pair_density
end Paper3.PoissonMarked
end
