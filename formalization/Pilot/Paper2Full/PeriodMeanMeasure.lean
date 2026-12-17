import Pilot.Paper2Full.PeriodLocalTest

/-!
# From compactly supported observables to the full intensity measure

For each cutoff which is one at a point, the prescribed integral is
strictly positive. This gives integrability before converting the Bochner
integral to a nonnegative integral. Compact and open bounds then determine
all evaluations of the mean measure, including unbounded Borel windows.
-/
open MeasureTheory Set Filter Topology Metric Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3200000
variable {d : ℕ}

theorem mean_cutoff_bounds {K U : Set (Space d)} (hk : IsCompact K)
    (hu : IsOpen U) (hku : K ⊆ U) {μ ν : Measure (Space d)}
    (he : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) → (∃ x, f x = 1) →
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν) :
    μ K ≤ ν U := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp
  obtain ⟨f,hf,h0,hs,hp⟩ := exists_continuous_one_zero_of_isCompact hk hu.isClosed_compl
    (disjoint_compl_right.mono_left hku)
  have h := he f f.continuous hs (fun x => (hp x).1) ⟨a,hf ha⟩
  rw [← lintegral_indicator_one hk.measurableSet,← lintegral_indicator_one hu.measurableSet]
  refine le_trans ?_ (h.le.trans ?_)
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · have h1 : f x = 1 := hf hx
      simp [hx,h1]
    · simp [hx]
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      simpa using ENNReal.ofReal_le_ofReal (hp x).2
    · have hz : f x = 0 := h0 (show x ∈ Uᶜ from hx)
      simp [hx,hz]

theorem mean_equality_of_cutoffs {μ ν : Measure (Space d)} [IsLocallyFiniteMeasure ν]
    (he : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) → (∃ x, f x = 1) →
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν) : μ = ν := by
  haveI : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    refine ⟨closedBall x 1,closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 1),?_⟩
    have h := mean_cutoff_bounds (isCompact_closedBall x 1) (isOpen_ball (x:=x) (ε:=2))
      (closedBall_subset_ball (by norm_num : (1:ℝ) < 2)) he
    exact (h.trans (measure_mono ball_subset_closedBall)).trans_lt (isCompact_closedBall x 2).measure_lt_top
  have hopen (U : Set (Space d)) (hu : IsOpen U) : μ U = ν U := by
    apply le_antisymm
    · rw [hu.measure_eq_iSup_isCompact μ]
      exact iSup_le fun _ => iSup_le fun hs => iSup_le fun hk => mean_cutoff_bounds hk hu hs he
    · rw [hu.measure_eq_iSup_isCompact ν]
      exact iSup_le fun _ => iSup_le fun hs => iSup_le fun hk => mean_cutoff_bounds hk hu hs
        (fun f hf hk hn h1 => (he f hf hk hn h1).symm)
  ext s _
  rw [s.measure_eq_iInf_isOpen μ,s.measure_eq_iInf_isOpen ν]
  exact iInf_congr fun U => iInf_congr fun _ => iInf_congr fun hu => hopen U hu

theorem law_mean_measure {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → Measure (Space d)) (hm : Measurable Z)
    (hl : ∀ u, IsLocallyFiniteMeasure (Z u)) {ρ : ℝ} (hr : 0 < ρ)
    (h : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f →
      (∫ u, ∫ x, f x ∂Z u ∂P) = ρ * ∫ x, f x) :
    (P.map Z).bind id = ENNReal.ofReal ρ • volume := by
  haveI : IsLocallyFiniteMeasure (ENNReal.ofReal ρ • (volume : Measure (Space d))) := by
    refine ⟨fun x => ⟨closedBall x 1,closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 1),?_⟩⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall x 1).measure_lt_top
  apply mean_equality_of_cutoffs
  rintro f hf hs hn ⟨a,ha⟩
  have hp : 0 < ∫ x, f x := hf.integral_pos_of_hasCompactSupport_nonneg_nonzero hs hn
    (x:=a) (by simp [ha])
  have hi : Integrable (fun u => ∫ x, f x ∂Z u) P := by
    by_contra hbad
    have he := h f hf hs
    rw [integral_undef hbad] at he
    exact (mul_pos hr hp).ne he
  have hni (u : Ω) : 0 ≤ ∫ x, f x ∂Z u := integral_nonneg hn
  have hfi (u : Ω) : Integrable f (Z u) := by
    haveI := hl u
    exact hf.integrable_of_hasCompactSupport hs
  have hlin : Measurable (fun ξ : Measure (Space d) => ∫⁻ x, ENNReal.ofReal (f x) ∂ξ) :=
    Measure.measurable_lintegral hf.measurable.ennreal_ofReal
  rw [Measure.lintegral_bind (m:=P.map Z) (μ:=id) (f:=fun x => ENNReal.ofReal (f x))
    measurable_id.aemeasurable hf.measurable.ennreal_ofReal.aemeasurable]
  simp only [id_eq]
  rw [lintegral_map hlin hm,lintegral_smul_measure,smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hs) (ae_of_all _ hn),
    ← ENNReal.ofReal_mul hr.le,← h f hf hs,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hni)]
  exact lintegral_congr fun u => (ofReal_integral_eq_lintegral_ofReal (hfi u) (ae_of_all _ hn)).symm

#print axioms mean_cutoff_bounds
#print axioms mean_equality_of_cutoffs
#print axioms law_mean_measure
end Paper2.Period
