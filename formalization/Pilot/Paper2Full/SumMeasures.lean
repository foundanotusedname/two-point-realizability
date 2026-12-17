import Pilot.Paper3Full.Construction

/-! Sums of independent random measures and the ordered factorial statistic. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.PairProcess
variable {d : ℕ} {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {P : Measure Ω} {Q : Measure Ψ} {Z : Ω → Measure (Space d)} {Y : Ψ → Measure (Space d)}
variable {w : Space d → Space d → ℝ≥0∞}

def superpose (Z : Ω → Measure (Space d)) (Y : Ψ → Measure (Space d)) (p : Ω × Ψ) :=
  Z p.1 + Y p.2

theorem sum_meas (d : ℕ) : Measurable (fun p : Measure (Space d) × Measure (Space d) => p.1+p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  exact ((Measure.measurable_coe hs).comp measurable_fst).add ((Measure.measurable_coe hs).comp measurable_snd)

theorem superpose_meas (hz : Measurable Z) (hy : Measurable Y) : Measurable (superpose Z Y) :=
  (sum_meas d).comp (hz.prodMap hy)

theorem superpose_law [SFinite P] [SFinite Q] (hz : Measurable Z) (hy : Measurable Y) :
    (P.prod Q).map (superpose Z Y) = ((P.map Z).prod (Q.map Y)).map (fun p => p.1+p.2) := by
  rw [Measure.map_prod_map P Q hz hy,Measure.map_map (sum_meas d) (hz.prodMap hy)]
  rfl

theorem superpose_invariant [SFinite P] [SFinite Q] (hz : Measurable Z) (hy : Measurable Y)
    {f : Space d → Space d} (hf : Measurable f)
    (hZ : P.map (fun z => (Z z).map f) = P.map Z) (hY : Q.map (fun y => (Y y).map f) = Q.map Y) :
    (P.prod Q).map (fun p => (superpose Z Y p).map f) = (P.prod Q).map (superpose Z Y) := by
  have he : (fun p => (superpose Z Y p).map f) =
      superpose (fun z => (Z z).map f) (fun y => (Y y).map f) := by
    funext p
    exact Measure.map_add _ _ hf
  have hz' : Measurable (fun z => (Z z).map f) := (Measure.measurable_map f hf).comp hz
  have hy' : Measurable (fun y => (Y y).map f) := (Measure.measurable_map f hf).comp hy
  rw [he,superpose_law hz hy,superpose_law hz' hy',hZ,hY]

def away (w : Space d → Space d → ℝ≥0∞) (x y : Space d) := if x = y then 0 else w x y

theorem away_meas (hw : Measurable (Function.uncurry w)) : Measurable (Function.uncurry (away w)) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const hw

theorem factorial_sum (μ ν : Measure (Space d)) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hw : Measurable (Function.uncurry w)) :
    factorialTwo (μ+ν) w = factorialTwo μ w + factorialTwo ν w +
      (∫⁻ x, ∫⁻ y, away w x y ∂ν ∂μ) + (∫⁻ x, ∫⁻ y, away w y x ∂ν ∂μ) := by
  have hm : Measurable (fun x => ∫⁻ y, away w x y ∂μ) := (away_meas hw).lintegral_prod_right
  have hf (γ : Measure (Space d)) : factorialTwo γ w = ∫⁻ x, ∫⁻ y, away w x y ∂γ ∂γ := by
    unfold factorialTwo
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    by_cases h : x = y <;> simp [away,h]
  rw [hf,hf,hf]
  simp_rw [lintegral_add_measure]
  rw [lintegral_add_left hm,lintegral_add_left hm,
    lintegral_lintegral_swap (μ:=ν) (ν:=μ) (away_meas hw).aemeasurable]
  have add4 (a b c d : ℝ≥0∞) : a+b+(c+d) = a+d+b+c := by ring
  exact add4 _ _ _ _

theorem integral_away (hd : 0 < d) (w : Space d → Space d → ℝ≥0∞) (c : ℝ≥0∞) :
    (∫⁻ x, ∫⁻ y, away w x y * c) = ∫⁻ x, ∫⁻ y, w x y * c := by
  letI : NeZero d := ⟨hd.ne'⟩
  apply lintegral_congr
  intro x
  apply lintegral_congr_ae
  have h : ∀ᵐ y ∂(volume : Measure (Space d)), y ∉ ({x} : Set (Space d)) :=
    ae_iff.mpr (by simp)
  filter_upwards [h] with y hy
  rw [away,if_neg (Ne.symm (show y ≠ x from hy))]

#print axioms superpose
#print axioms sum_meas
#print axioms superpose_meas
#print axioms superpose_law
#print axioms superpose_invariant
#print axioms away_meas
#print axioms factorial_sum
#print axioms integral_away
end Paper2.PairProcess
end
