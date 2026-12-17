import Pilot.Paper2Full.WindowOffDiagonal
import Pilot.Paper2Full.RepulsiveRealization

/-! Nonnegative insertion moments for an arbitrary measurable displacement
test, including singular interactions. Finiteness is a separate conclusion. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1500000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
  {Z : Ω → Measure (Space d)} {s : Set (Space d)} {z : ℝ≥0∞}
  {p q r : Space d → Space d → ℝ≥0∞} {ρ : ℝ} {g : Space d → ℝ}
  {w : Space d → ℝ≥0∞}

theorem weighted_meas (hz : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hr : Measurable (Function.uncurry r)) (c : ℝ≥0∞) :
    Measurable (fun a => ∫⁻ ω, c * field p q (Z ω) a * (∫⁻ y, off r a y ∂Z ω) ∂P) := by
  obtain ⟨V,hV,eV⟩ := field_version hp hq
  obtain ⟨T,hT,eT⟩ := off_version hr
  have hm : Measurable (fun t : Space d × Ω => c * V (Z t.2,t.1) * T (t.1,Z t.2)) :=
    (measurable_const.mul (hV.comp ((hz.comp measurable_snd).prodMk measurable_fst))).mul
      (hT.comp (measurable_fst.prodMk (hz.comp measurable_snd)))
  have he : (fun a => ∫⁻ ω, c * field p q (Z ω) a * (∫⁻ y, off r a y ∂Z ω) ∂P) =
      fun a => ∫⁻ ω, c * V (Z ω,a) * T (a,Z ω) ∂P := by
    funext a
    apply lintegral_congr_ae
    filter_upwards [hl] with ω hω
    rw [eV _ hω,eT _ _ hω]
  rw [he]
  exact hm.lintegral_prod_right' (ν:=P)

omit [SFinite P] in
theorem displacement_test (h : IsPair P Z ρ g) (hw : Measurable w)
    {b : Set (Space d)} (hb : MeasurableSet b) :
    (∫⁻ ω, factorialTwo (Z ω) (fun a y => b.indicator (fun x => w (x-y)) a) ∂P) =
    volume b * (∫⁻ u, w u * ENNReal.ofReal (ρ^2 * g u)) := by
  have hm : Measurable (Function.uncurry (fun a y => b.indicator (fun x => w (x-y)) a)) :=
    (hw.comp (measurable_fst.sub measurable_snd)).indicator (measurable_fst hb)
  rw [(h.second _ hm).2]
  let R (u : Space d) := w u * ENNReal.ofReal (ρ^2 * g u)
  have he (a : Space d) : (∫⁻ y, b.indicator (fun x => w (x-y)) a * ENNReal.ofReal (ρ^2*g (a-y))) =
      b.indicator (fun _ => ∫⁻ u, R u) a := by
    by_cases ha : a ∈ b
    · simp only [indicator_of_mem ha]
      exact lintegral_sub_left_eq_self R a
    · simp [ha]
  simp_rw [he]
  rw [lintegral_indicator hb,setLIntegral_const,mul_comm]

theorem weighted_rate [NeZero d] (h : IsPair P Z ρ g) (hs : MeasurableSet s)
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hsp : ∀ a b, p a b = p b a) (hsq : ∀ a b, q a b = q b a)
    (hd : Resamples P Z s (volume.restrict s) z (field p q) (interaction p q)) (hw : Measurable w) :
    ∀ᵐ a ∂volume.restrict s, (∫⁻ ω, z * field p q (Z ω) a * (∫⁻ y, w (a-y) ∂Z ω) ∂P) =
      ∫⁻ u, w u * ENNReal.ofReal (ρ^2 * g u) := by
  let r (a y : Space d) := w (a-y)
  have hr : Measurable (Function.uncurry r) := hw.comp (measurable_fst.sub measurable_snd)
  have he : ∀ᵐ a ∂volume.restrict s,
      (∫⁻ ω, z * field p q (Z ω) a * (∫⁻ y, off r a y ∂Z ω) ∂P) =
        ∫⁻ u, w u * ENNReal.ofReal (ρ^2 * g u) := by
    apply density_on hs (weighted_meas h.measurable h.locallyFinite hp hq hr z)
    intro b hb hbs
    exact (off_diagonal_test h.measurable h.locallyFinite hs hp hq hsp hsq hd hr hb hbs).symm.trans
      (displacement_test h hw hb)
  filter_upwards [he] with a ha
  refine Eq.trans ?_ ha
  apply lintegral_congr_ae
  filter_upwards [no_fixed_site h.measurable h.first a] with ω hω
  rw [off_eq hω r]

omit [SFinite P] in
theorem ordinary_rate (h : IsPair P Z ρ g) (hw : Measurable w) (a : Space d) :
    (∫⁻ ω, ∫⁻ y, w (a-y) ∂Z ω ∂P) = (∫⁻ u, w u) * ENNReal.ofReal ρ := by
  have hm : Measurable (fun y => w (a-y)) := hw.comp (measurable_const.sub measurable_id)
  rw [first_test h.measurable h.first hm,
    lintegral_sub_left_eq_self w a]

#print axioms weighted_meas
#print axioms displacement_test
#print axioms weighted_rate
#print axioms ordinary_rate
end Paper2.WindowGNZ
end
