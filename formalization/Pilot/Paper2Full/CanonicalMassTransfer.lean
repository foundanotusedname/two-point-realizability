import Pilot.Paper2Full.CanonicalErase
import Pilot.Paper2Full.CanonicalTransfer
import Pilot.Paper2Full.CanonicalHalfMass

/-! Transfer to the reference measure can be tested on the actual erased
configuration. No measurable enumeration of the atoms is needed. -/
open MeasureTheory Set Filter Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1700000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {σ : Measure (Measure (Space d))} [SigmaFinite σ]
  {V : Space d × Measure (Space d) → ℝ}

theorem erased_event (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    {A : Set (Measure (Space d))} (ha : MeasurableSet A)
    (hz : ∀ᵐ ω ∂P, ∀ ν : Measure (Space d), ν ≤ Z ω → ν ∈ A) : ∀ᵐ ξ ∂σ, ξ ∈ A := by
  have hloc : ∀ᵐ ξ ∂σ, IsLocallyFiniteMeasure ξ := by
    refine deletion_ae hv hi (local_domain d) hl ?_
    intro a ξ hξ
    haveI : IsLocallyFiniteMeasure (ξ + Measure.dirac a) := hξ
    exact Measure.isLocallyFiniteMeasure_of_le (show ξ ≤ ξ + Measure.dirac a from Measure.le_add_right le_rfl)
  let G : Space d × Measure (Space d) → ℝ≥0∞ := fun z => Aᶜ.indicator (fun _ => 1) (eraseOne z)
  have hg : Measurable G := (measurable_const.indicator ha.compl).comp (measurable_erase d)
  let F : Space d × Measure (Space d) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (-V z)) * G (z.1,z.2 + Measure.dirac z.1)
  have hf : Measurable F := hv.neg.exp.ennreal_ofReal.mul (hg.comp
    (measurable_fst.prodMk (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst))))
  have he : (∫⁻ a, ∫⁻ ξ, F (a,ξ) ∂σ) = 0 := by
    refine (hi G hg).symm.trans ?_
    calc
      _ = ∫⁻ _ω, (0:ℝ≥0∞) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hz] with ω hω
        have he' (a : Space d) : eraseOne (a,Z ω) ∈ A := by
          apply hω
          unfold eraseOne
          split_ifs
          · exact Measure.sub_le
          · exact bot_le
        simp [G,he']
      _ = 0 := by simp
  have hzero : ∀ᵐ a ∂(volume : Measure (Space d)), (∫⁻ ξ, F (a,ξ) ∂σ) = 0 :=
    (lintegral_eq_zero_iff (hf.lintegral_prod_right' (ν:=σ))).mp he
  obtain ⟨a,ha'⟩ := hzero.exists
  have hfa : Measurable (fun ξ => F (a,ξ)) := hf.comp measurable_prodMk_left
  filter_upwards [hloc,(lintegral_eq_zero_iff hfa).mp ha'] with ξ hξ hξ'
  change F (a,ξ) = 0 at hξ'
  by_contra hbad
  have hp := (ENNReal.ofReal_pos.mpr (Real.exp_pos (-V (a,ξ)))).ne'
  exact hp (by simpa [F,G,erase_insert a ξ,hbad] using hξ')

theorem eventually_measurable {E : Type} [MeasurableSpace E] {f : ℕ → E → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (c : ℝ≥0∞) : MeasurableSet {ξ | ∀ᶠ i in atTop, c ≤ f i ξ} := by
  have he : {ξ | ∀ᶠ i in atTop, c ≤ f i ξ} = ⋃ n : ℕ, ⋂ i : ℕ, ⋂ (_ : n ≤ i), {ξ | c ≤ f i ξ} := by
    ext ξ
    simp only [mem_setOf_eq,eventually_atTop,mem_iUnion,mem_iInter]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const (hf i)

theorem mass_from_clipped_windows (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    (hz : ∀ᵐ ω ∂P, ∃ S : Set (Space d), S.Countable ∧ Z ω = Measure.count.restrict S)
    {p q : Space d → ℝ≥0∞} (hp : Measurable p) {M : ℝ} (hM : 0 < M)
    (ev : ∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) =
      deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)
    {D : ℕ → Set (Space d)} (h0 : ∀ n, 0 < volume (D n)) (ht : ∀ n, volume (D n) ≠ ∞)
    {r : ℝ≥0∞} (hr : r ≠ ∞) (hm : ∀ n, (∫⁻ ξ, meanInsertion V (D n) ξ ∂σ) = r)
    (hs : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (∫⁻ x in D n, clipSum p M (Z ω) x) ≤ volume (D n) / 2) :
    (ENNReal.ofReal (Real.exp (-M)) / 2) * σ univ ≤ r ∧ IsFiniteMeasure σ := by
  let c := ENNReal.ofReal (Real.exp (-M)) / 2
  have hc : c ≠ 0 := ne_of_gt (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos (-M))).ne' (by norm_num))
  have he : ∀ᵐ ξ ∂σ, ∀ᶠ n in atTop, c ≤ meanInsertion V (D n) ξ := by
    refine erased_event hv hi hl (eventually_measurable (fun i => meanInsertion_meas hv (D i)) c) ?_
    filter_upwards [hl,hz,hs] with ω hω hz' hs'
    obtain ⟨S,hS,eS⟩ := hz'
    intro ν hν
    change ∀ᶠ n in atTop, c ≤ meanInsertion V (D n) ν
    filter_upwards [hs'] with n hn
    exact low_mean_insertion hS eS hν hp hM (h0 n) (ht n) ev hn
  have hb : c * σ univ ≤ r := by
    apply fatou_mass (X:=fun n => meanInsertion V (D n)) (fun n => meanInsertion_meas hv (D n)) hm
    filter_upwards [he] with ξ hξ
    exact le_liminf_of_le (by isBoundedDefault) hξ
  refine ⟨hb,⟨?_⟩⟩
  apply lt_top_iff_ne_top.mpr
  intro hinf
  rw [hinf,ENNReal.mul_top hc] at hb
  exact hr (top_unique hb)

#print axioms erased_event
#print axioms eventually_measurable
#print axioms mass_from_clipped_windows
end Paper2.Canonical
end
