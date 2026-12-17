import Pilot.Paper2Full.CanonicalReduced
import Pilot.Paper2Full.WeightedRate

/-! A displacement may be shifted by an arbitrary deterministic vector.
The reduced Campbell formula then identifies the mixed energy moment at
the second location, under the weight at the first. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2200000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {σ : Measure (Measure (Space d))} [SigmaFinite σ]
  {V : Space d × Measure (Space d) → ℝ} {ρ : ℝ} {g : Space d → ℝ}
  {w : Space d → ℝ≥0∞}

theorem reduced_test (h : IsPair P Z ρ g) (hw : Measurable w)
    {b : Set (Space d)} (hb : MeasurableSet b) :
    (∫⁻ ω, ∫⁻ a, b.indicator (fun x => ∫⁻ y, w (x-y) ∂eraseOne (x,Z ω)) a ∂Z ω ∂P) =
      volume b * (∫⁻ u, w u * ENNReal.ofReal (ρ^2 * g u)) := by
  refine Eq.trans ?_ (displacement_test h hw hb)
  apply lintegral_congr_ae
  filter_upwards [h.locallyFinite,h.simple] with ω hω hs
  haveI : IsLocallyFiniteMeasure (Z ω) := hω
  obtain ⟨S,hS,eS⟩ := hs
  unfold factorialTwo
  apply lintegral_congr_ae
  filter_upwards [erase_simple hS eS] with a ha
  by_cases ha' : a ∈ b
  · rw [indicator_of_mem ha',ha,← lintegral_indicator (measurableSet_singleton a).compl]
    apply lintegral_congr
    intro y
    by_cases hy : a = y
    · subst y
      simp
    · simp [ha',hy,Ne.symm hy]
  · rw [indicator_of_not_mem ha']
    symm
    calc
      _ = ∫⁻ _ : Space d, (0:ℝ≥0∞) ∂Z ω := by
        apply lintegral_congr
        intro y
        by_cases hy : a = y <;> simp [ha',hy,Set.indicator]
      _ = 0 := by simp

theorem reference_weighted (h : IsPair P Z ρ g) (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (hw : Measurable w) :
    ∀ᵐ a ∂volume, (∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * (∫⁻ y, w (a-y) ∂ξ) ∂σ) =
      ∫⁻ u, w u * ENNReal.ofReal (ρ^2 * g u) := by
  let r := fun z : Space d × Measure (Space d) => fun y => w (z.1-y)
  have hr : Measurable (Function.uncurry r) := hw.comp (measurable_fst.fst.sub measurable_snd)
  obtain ⟨T,hT,eT⟩ := measurable_version (show Measurable (fun z : Space d × Measure (Space d) => z.2) from measurable_snd) (f:=r) hr
  have hl := local_reference hv hi h.locallyFinite
  let R := fun z : Space d × Measure (Space d) => ENNReal.ofReal (Real.exp (-V z)) * T z
  have hm : Measurable R := hv.neg.exp.ennreal_ofReal.mul hT
  have hd : ∀ᵐ a ∂volume.restrict (univ : Set (Space d)), (∫⁻ ξ, R (a,ξ) ∂σ) =
      ∫⁻ u, w u * ENNReal.ofReal (ρ^2 * g u) := by
    apply density_on MeasurableSet.univ (hm.lintegral_prod_right' (ν:=σ))
    intro b hb _
    let F := fun z : Space d × Measure (Space d) => b.indicator (fun a => T (a,z.2)) z.1
    have hF : Measurable F := by
      have hf : F = (Prod.fst ⁻¹' b).indicator T := by
        funext z
        by_cases hz : z.1 ∈ b
        · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' b from hz)]
          exact indicator_of_mem hz _
        · rw [indicator_of_not_mem (show z ∉ Prod.fst ⁻¹' b from hz)]
          exact indicator_of_not_mem hz _
      rw [hf]
      exact hT.indicator (measurable_fst hb)
    have hx := reduced_insertion hv hi h.locallyFinite hF
    refine Eq.trans ?_ (hx.symm.trans (Eq.trans ?_ (reduced_test h hw hb)))
    · rw [← lintegral_indicator hb]
      apply lintegral_congr
      intro a
      by_cases ha : a ∈ b <;> simp [F,R,ha]
    · apply lintegral_congr_ae
      filter_upwards [h.locallyFinite] with ω hω
      haveI : IsLocallyFiniteMeasure (Z ω) := hω
      apply lintegral_congr
      intro a
      have hl' : IsLocallyFiniteMeasure (eraseOne (a,Z ω)) := by
        refine Measure.isLocallyFiniteMeasure_of_le (show eraseOne (a,Z ω) ≤ Z ω from ?_)
        unfold eraseOne
        split_ifs
        · exact Measure.sub_le
        · exact bot_le
      by_cases ha : a ∈ b
      · simp only [F,indicator_of_mem ha]
        exact eT (a,eraseOne (a,Z ω)) hl'
      · simp [F,ha]
  rw [Measure.restrict_univ] at hd
  filter_upwards [hd] with a ha
  refine Eq.trans ?_ ha
  apply lintegral_congr_ae
  filter_upwards [hl] with ξ hξ
  unfold R
  exact congrArg (fun x => ENNReal.ofReal (Real.exp (-V (a,ξ))) * x) (eT (a,ξ) hξ).symm

#print axioms reduced_test
#print axioms reference_weighted
end Paper2.Canonical
end
