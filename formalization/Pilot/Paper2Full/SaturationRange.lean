import Pilot.Paper2Full.SaturationLimits

/-! Bounds on the stationary expectation without a measurable choice of
orientation. Each sample only needs a possibly different limiting value. -/
open Set MeasureTheory Filter Matrix Metric
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1600000
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} {M a b r ρ : ℝ}

theorem expectation_interval {Y : ℕ → Ω → ℝ}
    (hi : ∀ n, Integrable (Y n) P) (hm : ∀ n, (∫ ω, Y n ω ∂P) = ρ)
    (hb : ∀ᵐ ω ∂P, ∀ n, |Y n ω| ≤ M)
    (hl : ∀ᵐ ω ∂P, ∃ c ∈ Icc a b, Tendsto (fun n => Y n ω) atTop (𝓝 c)) :
    ρ ∈ Icc a b := by
  constructor
  · have hneg : ∀ n, (∫ ω, -Y n ω ∂P) = -ρ := by
      intro n
      rw [integral_neg,hm]
    apply neg_le_neg_iff.mp
    refine (mean_le_and_eq_subsequence (Y := fun n ω => -Y n ω) (C := M)
      (fun n => (hi n).neg) hneg ?_ ?_).1
    · filter_upwards [hb] with ω hω
      exact fun n => (neg_le_abs _).trans (hω n)
    · filter_upwards [hl] with ω hω
      obtain ⟨c,hc,ht⟩ := hω
      exact ht.neg.limsup_eq.trans_le (neg_le_neg hc.1)
  · refine (mean_le_and_eq_subsequence (C := M) hi hm ?_ ?_).1
    · filter_upwards [hb] with ω hω
      exact fun n => (le_abs_self _).trans (hω n)
    · filter_upwards [hl] with ω hω
      obtain ⟨c,hc,ht⟩ := hω
      exact ht.limsup_eq.trans_le hc.2

theorem spatial_interval {g : Ω → (Fin d → ℝ) → ℝ} {k : ℕ → ℕ}
    (hg : Measurable (Function.uncurry g)) (hb : ∀ ω x, |g ω x| ≤ M)
    (he : ∀ x, (∫ ω, g ω x ∂P) = ρ)
    (hl : ∀ᵐ ω ∂P, ∃ c ∈ Icc a b, Tendsto (fun i => spatial (g ω) (k i)) atTop (𝓝 c)) :
    ρ ∈ Icc a b := by
  have hi := spatial_expectation hg hb he
  exact expectation_interval (Y := fun i ω => spatial (g ω) (k i))
    (fun i => (hi (k i)).1) (fun i => (hi (k i)).2)
    (ae_of_all _ fun ω i => spatial_abs _ (hb ω)) hl

theorem view_count (X : Set (Fin d → ℝ)) (hx : X.Countable) (x : Fin d → ℝ) :
    (Measure.count.restrict X).map (-x + ·) = Measure.count.restrict (view X x) := by
  let f : (Fin d → ℝ) → (Fin d → ℝ) := (-x + ·)
  have hm : Measurable f := measurable_const.add measurable_id
  have hi : Function.Injective f := fun _ _ h => add_left_cancel h
  ext A hA
  change (Measure.count.restrict X).map f A = Measure.count.restrict (f '' X) A
  rw [Measure.map_apply hm hA,Measure.restrict_apply (hm hA),Measure.restrict_apply hA,
    inter_comm _ X,inter_comm A,Measure.count_apply (hx.measurableSet.inter (hm hA)),
    Measure.count_apply ((hx.image f).measurableSet.inter hA),← image_inter_preimage,
    hi.encard_image]

theorem sample_countable [Nonempty (Fin d)] (hv : generic V) {X : Set (Fin d → ℝ)}
    (hD : supported V X) : X.Countable := by
  obtain ⟨_,_,H⟩ := packing hv
  apply (Set.countable_iUnion fun n => (H X hD n).1.countable).mono
  intro x hx
  obtain ⟨n,hn⟩ := (radius_top.eventually (eventually_ge_atTop (dist x 0))).exists
  exact mem_iUnion.mpr ⟨n,hx,mem_closedBall.mpr hn⟩

omit [IsProbabilityMeasure P] in
theorem view_stationary [Nonempty (Fin d)] (hv : generic V) {X : Ω → Set (Fin d → ℝ)}
    (hZ : Measurable (fun ω => Measure.count.restrict (X ω)))
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Measure.count.restrict (X ω)).map (v + ·)) =
      P.map (fun ω => Measure.count.restrict (X ω)))
    (hsupp : ∀ᵐ ω ∂P, supported V (X ω))
    (F : Set (Fin d → ℝ) → ℝ) (G : Measure (Fin d → ℝ) → ℝ) (hG : Measurable G)
    (hrep : ∀ A : Set (Fin d → ℝ), A.Countable → G (Measure.count.restrict A) = F A)
    (x : Fin d → ℝ) : (∫ ω, F (view (X ω) x) ∂P) = ∫ ω, F (X ω) ∂P := by
  let Z := fun ω => Measure.count.restrict (X ω)
  let Z' := fun ω => (Z ω).map (-x + ·)
  have hZ' : Measurable Z' := (Measure.measurable_map _ (measurable_const.add measurable_id)).comp hZ
  calc
    _ = ∫ ω, G (Z' ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [hsupp] with ω hω
      have hx := sample_countable hv hω
      unfold Z' Z
      rw [view_count _ hx]
      exact (hrep (view (X ω) x) (hx.image _)).symm
    _ = ∫ ω, G (Z ω) ∂P := by
      rw [← integral_map hZ'.aemeasurable hG.aestronglyMeasurable,
        ← integral_map hZ.aemeasurable hG.aestronglyMeasurable,show P.map Z' = P.map Z from hs (-x)]
    _ = _ := integral_congr_ae (hsupp.mono fun ω hω => hrep (X ω) (sample_countable hv hω))

theorem local_expectation_interval [Nonempty (Fin d)] [Nonempty (Fin m)]
    (hv : generic V) {X : Ω → Set (Fin d → ℝ)}
    (hZ : Measurable (fun ω => Measure.count.restrict (X ω)))
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Measure.count.restrict (X ω)).map (v + ·)) =
      P.map (fun ω => Measure.count.restrict (X ω)))
    (hsupp : ∀ᵐ ω ∂P, supported V (X ω))
    (he : intensity P (fun ω => Measure.count.restrict (X ω)) = density V)
    (F : Set (Fin d → ℝ) → ℝ) (hr : 0 ≤ r) (hm : 0 ≤ M)
    (hloc : ∀ A B, A ∩ closedBall 0 r = B ∩ closedBall 0 r → F A = F B)
    (hg : Measurable (Function.uncurry fun ω x => F (view (X ω) x)))
    (hb : ∀ ω x, |F (view (X ω) x)| ≤ M)
    (hf' : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 → Measurable (fun x => F (copySet V Q x)))
    (hb' : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 → ∀ x, |F (copySet V Q x)| ≤ M)
    (G : Measure (Fin d → ℝ) → ℝ) (hG : Measurable G)
    (hrep : ∀ A : Set (Fin d → ℝ), A.Countable → G (Measure.count.restrict A) = F A)
    (hphase : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 → phaseMean F V Q ∈ Icc a b) :
    (∫ ω, F (X ω) ∂P) ∈ Icc a b := by
  have h0 := saturation_intensity hv hZ hs (hsupp.mono fun ω hω => ⟨X ω,rfl,hω⟩)
  obtain ⟨k,hk,hlim⟩ := (h0.2 he).2
  have hinv := view_stationary hv hZ hs hsupp F G hG hrep
  refine spatial_interval (k := k) hg hb hinv ?_
  obtain ⟨_,_,H⟩ := packing hv
  filter_upwards [hsupp,hlim] with ω hD hω
  have hf := fun n => (H _ hD n).1
  have ht : Tendsto (fun i => proportion (X ω) (k i)) atTop (𝓝 (density V)) := by
    refine hω.congr' (Eventually.of_forall fun i => ?_)
    change empirical (fun ω => Measure.count.restrict (X ω)) (k i) ω = proportion (X ω) (k i)
    rw [empirical,counting_cube (hf _),ENNReal.toReal_natCast,proportion]
  have hp : 0 < density V := by
    have hcard : 0 < m := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin m))
    exact div_pos (by exact_mod_cast hcard) (abs_pos.mpr (prefix_invertible V hv).ne_zero)
  obtain ⟨c,hc,hc'⟩ := exists_between hp
  have hfreq : ∃ᶠ n in atTop, c < proportion (X ω) n := by
    rw [frequently_atTop]
    intro N
    obtain ⟨i,hi,hi'⟩ := ((hk.tendsto_atTop.eventually (eventually_ge_atTop N)).and
      (ht.eventually (lt_mem_nhds hc'))).exists
    exact ⟨k i,hi,hi'⟩
  obtain ⟨Q,v,hq,hsub⟩ := containment_from_distances V hv _ (abundant_of_cubes hf hc hfreq) hD
  have hg' : Measurable (fun x => F (view (X ω) x)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  exact ⟨_,hphase Q hq,local_limit hv hq hsub hk ht F hr hm hloc hg' (hf' Q hq) (hb ω) (hb' Q hq)⟩

#print axioms expectation_interval
#print axioms spatial_interval
#print axioms view_count
#print axioms sample_countable
#print axioms view_stationary
#print axioms local_expectation_interval
end Paper2.Saturation
end
