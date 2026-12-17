import Pilot.Paper2Full.CanonicalSigma

/-! Increasing open cubes exhaust space. The Campbell integral on the left
is a monotone limit of integrals of measurable versions. On the right,
continuity from below holds even before integrability of the rate is known. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

omit [IsProbabilityMeasure P] in
theorem campbell_limit (hz : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    {G : Space d × Measure (Space d) → ℝ≥0∞} (hG : Measurable G)
    (W : Space d → ℝ≥0∞)
    (he : ∀ L : ℝ, 0 < L → (∫⁻ ω, ∫⁻ a in cube d L, G (a,Z ω) ∂Z ω ∂P) =
      ∫⁻ a in cube d L, W a) :
    (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) = ∫⁻ a, W a := by
  let B (n : ℕ) := cube d (2*((n:ℝ)+1))
  have hB (n : ℕ) : MeasurableSet (B n) := (cube_open _).measurableSet
  have hmono : Monotone B := by
    intro n m h x hx
    change EuclideanSpace.equiv (Fin d) ℝ x ∈ Metric.ball 0 (2*((m:ℝ)+1)/2)
    apply Metric.mem_ball.mpr
    have hx' : dist (EuclideanSpace.equiv (Fin d) ℝ x) 0 < 2*((n:ℝ)+1)/2 := Metric.mem_ball.mp hx
    linarith [show (n:ℝ) ≤ m from Nat.cast_le.mpr h]
  have hb : (⋃ n : ℕ, B n) = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨n,hn⟩ := exists_nat_gt (dist (EuclideanSpace.equiv (Fin d) ℝ a) 0)
    refine mem_iUnion.mpr ⟨n,?_⟩
    change EuclideanSpace.equiv (Fin d) ℝ a ∈ Metric.ball 0 (2*((n:ℝ)+1)/2)
    exact Metric.mem_ball.mpr (by linarith)
  let Y (n : ℕ) (ω : Ω) := ∫⁻ a in B n, G (a,Z ω) ∂Z ω
  have hm (n : ℕ) : AEMeasurable (Y n) P := by
    have hres : Measurable (fun ω => (Z ω).restrict (B n)) := by
      refine Measure.measurable_of_measurable_coe _ fun D hD => ?_
      simp_rw [Measure.restrict_apply hD]
      exact (Measure.measurable_coe (hD.inter (hB n))).comp hz
    obtain ⟨V,hV,eV⟩ := measurable_version hres (f:=fun ω a => G (a,Z ω))
      (hG.comp (measurable_snd.prodMk (hz.comp measurable_fst)))
    refine ⟨V,hV,?_⟩
    filter_upwards [hl] with ω hω
    exact (eV ω (Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self)).symm
  have hy : Monotone Y := fun _ _ h ω => lintegral_mono_set (hmono h)
  have hY (ω : Ω) : (∫⁻ a, G (a,Z ω) ∂Z ω) = ⨆ n, Y n ω := by
    have hi := setLIntegral_iUnion_of_directed (μ:=Z ω) (fun a => G (a,Z ω)) hmono.directed_le
    rw [hb,Measure.restrict_univ] at hi
    exact hi
  have hw := setLIntegral_iUnion_of_directed (μ:=volume) W hmono.directed_le
  rw [hb,Measure.restrict_univ] at hw
  simp_rw [hY]
  rw [lintegral_iSup' hm (ae_of_all _ fun ω _ _ h => hy h ω),hw]
  exact iSup_congr fun n => he (2*((n:ℝ)+1)) (by positivity)

theorem global_compensation (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M)
    : ∃ σ : Measure (Measure (Space d)),
      ∀ F G : Space d × Measure (Space d) → ℝ≥0∞, Measurable F → Measurable G →
        (∀ a ξ, IsLocallyFiniteMeasure ξ → G (a,ξ + Measure.dirac a) =
          ENNReal.ofReal (Real.exp (deleteEnergy (fun x y => p (x-y)) (fun x y => q (x-y)) a ξ)) * F (a,ξ)) →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) = ∫⁻ a, ∫⁻ ξ, F (a,ξ) ∂σ := by
  obtain ⟨N,hN⟩ := hu 1 one_pos
  obtain ⟨hv,hf⟩ := cube_volume (d:=d) (L:=1) one_pos
  obtain ⟨σ,hσ⟩ := common_sigma hr ha hs hc hn hk h hp hq hsym hsymq hneg hu
    (cube_open _).measurableSet hN hv hf.ne
  refine ⟨σ,?_⟩
  intro F G hF hG eG
  apply campbell_limit h.measurable h.locallyFinite hG
  intro L hL
  obtain ⟨M,hM⟩ := hu L hL
  have hst : 0 < volume (cube d 1 ∩ cube d L) := by
    have hi : cube d (min 1 L) ⊆ cube d 1 ∩ cube d L := by
      intro a ha'
      exact ⟨Metric.ball_subset_ball (div_le_div_of_nonneg_right (min_le_left 1 L) (by norm_num : (0:ℝ) ≤ 2)) ha',
        Metric.ball_subset_ball (div_le_div_of_nonneg_right (min_le_right 1 L) (by norm_num : (0:ℝ) ≤ 2)) ha'⟩
    exact (cube_volume (lt_min one_pos hL)).1.trans_le (measure_mono hi)
  exact hσ _ M (cube_open _).measurableSet hM (cube_volume hL).2.ne hst F G hF hG eG

#print axioms campbell_limit
#print axioms global_compensation
end Paper2.Canonical
end
