import Pilot.Paper2Full.PeriodUnitAtoms
import Pilot.Paper2Full.WindowOffDiagonal
import Pilot.Paper2Full.BoltzmannCampbell

/-! A diffuse continuum specification forces a simple point process by insertion. -/
open Set MeasureTheory Metric Paper2.PairProcess Paper2.Particles Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 750000
variable {d : ℕ}

theorem zero_random_integral {P : Measure (Measure (Space d))}
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    (G : Space d → Measure (Space d) → ℝ≥0∞) (hg : Measurable (Function.uncurry G))
    (hzero : (∫⁻ ξ, ∫⁻ a, G a ξ ∂ξ ∂P) = 0) :
    ∀ᵐ ξ ∂P, ∀ᵐ a ∂ξ, G a ξ = 0 := by
  have hswap : Measurable (Function.uncurry (fun (ξ : Measure (Space d)) (a : Space d) => G a ξ)) := by
    change Measurable ((Function.uncurry G) ∘ (Prod.swap : Measure (Space d) × Space d → _))
    exact hg.comp measurable_swap
  obtain ⟨F,hF,ef⟩ := measurable_version (Z:=@id (Measure (Space d))) measurable_id
    (f:=fun ξ a => G a ξ) hswap
  have hF0 : (∫⁻ ξ, F ξ ∂P) = 0 := by
    refine (lintegral_congr_ae ?_).trans hzero
    filter_upwards [hl] with ξ hξ
    exact ef ξ hξ
  filter_upwards [hl,(lintegral_eq_zero_iff hF).mp hF0] with ξ hξ hzero
  have hm : Measurable (fun a => G a ξ) := hg.comp (measurable_id.prodMk measurable_const)
  have hf : (∫⁻ a, G a ξ ∂ξ) = 0 := (ef ξ hξ).symm.trans hzero
  exact (lintegral_eq_zero_iff hm).mp hf

theorem diffuse_dlr_simple [Nonempty (Fin d)] {P : Measure (Measure (Space d))}
    [IsProbabilityMeasure P] (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    {z : ℝ≥0∞} {p q : Space d → Space d → ℝ≥0∞}
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hsp : ∀ a b, p a b = p b a) (hsq : ∀ a b, q a b = q b a)
    (hd : ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples P id s (volume.restrict s) z (field p q) (interaction p q)) :
    ∀ᵐ ξ ∂P, ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S := by
  have hz (a : Space d) : ∀ᵐ ξ ∂P, ξ {a} = 0 := by
    have ha := measurableSet_singleton a
    have ht := rate_test (P:=P) (Z:=id) measurable_id hl ha hp hq hsp hsq
      (hd _ ha (isCompact_singleton.isBounded)) ha (Subset.rfl)
    have h0 : (∫⁻ ξ, ξ {a} ∂P) = 0 := ht.trans (by simp)
    exact (lintegral_eq_zero_iff (Measure.measurable_coe ha)).mp h0
  obtain ⟨V,hV,he⟩ := singleton_version d
  have hb (n : ℕ) : ∀ᵐ ξ ∂P, ∀ᵐ a ∂ξ, a ∈ ball 0 (n:ℝ) → ξ {a} = 1 := by
    let s := ball (0 : Space d) (n:ℝ)
    have hs : MeasurableSet s := isOpen_ball.measurableSet
    let G (a : Space d) (ξ : Measure (Space d)) : ℝ≥0∞ :=
      if a ∈ s then if V (a,ξ) = 1 then 0 else 1 else 0
    have hg : Measurable (Function.uncurry G) := Measurable.ite (hs.preimage measurable_fst)
      (Measurable.ite (hV (measurableSet_singleton 1)) measurable_const measurable_const)
      measurable_const
    have h0 : ∀ a ∉ s, ∀ ξ, G a ξ = 0 := fun a ha ξ => by simp [G,ha]
    have hcamp := boltzmann_campbell (P:=P) (Z:=id) measurable_id hl hs hp hq hsp hsq
      (hd _ hs isBounded_ball) (G:=G) hg h0
    have hzero : (∫⁻ ξ, ∫⁻ a, G a ξ ∂ξ ∂P) = 0 := by
      refine hcamp.trans ?_
      refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (by simp)
      filter_upwards [ae_restrict_mem hs] with a ha
      refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans (by simp)
      filter_upwards [hl,hz a] with ξ hξ hzero
      have hv : V (a,ξ + Measure.dirac a) = 1 := by
        rw [he a (ξ + Measure.dirac a) (add_point_finite a hξ),Measure.add_apply,hzero,zero_add]
        simp
      simp [G,ha,hv]
    filter_upwards [hl,zero_random_integral hl G hg hzero] with ξ hξ hz'
    filter_upwards [hz'] with a ha
    intro has
    change G a ξ = 0 at ha
    by_contra hne
    simp [G,show a ∈ s from has,he a ξ hξ,hne] at ha
  filter_upwards [hl,ae_all_iff.mpr hb] with ξ hξ hball
  apply unit_atoms_simple hξ
  filter_upwards [ae_all_iff.mpr hball] with a ha
  obtain ⟨n,hn⟩ := exists_nat_gt (dist a 0)
  exact ha n (mem_ball.mpr hn)

#print axioms zero_random_integral
#print axioms diffuse_dlr_simple
end Paper2.Period
