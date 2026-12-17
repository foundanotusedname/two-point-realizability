import Pilot.Paper2Full.PeriodPhase

/-!
# Mean density of a periodic template

Integrating over all integer images of the phase cube unfolds the Lebesgue
integral over space. The linear change of variables gives the Jacobian of
the period matrix. Coincident motif labels count separately.
-/

open Matrix Set MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1600000
variable {d p : Type} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- Integral over Euclidean coordinate space as a sum of integrals over
translated closed cubes. Their overlaps lie in null sets. -/
theorem unfold_cubes {f : (d → ℝ) → ℝ} (hf : Integrable f volume) :
    (∫ x, f x ∂volume) = ∑' z : d → ℤ,
      ∫ u in Icc (0 : d → ℝ) 1, f ((fun i => (z i : ℝ)) + u) ∂volume := by
  let b := Pi.basisFun ℝ d
  let L := Submodule.span ℤ (Set.range b)
  let D := ZSpan.fundamentalDomain b
  have hd : IsAddFundamentalDomain L D volume := ZSpan.isAddFundamentalDomain b volume
  letI : MeasurableVAdd (↥L) (d → ℝ) :=
    ⟨fun x => (show Measurable (fun z : ↥L => z.val + x) from
       measurable_subtype_coe.add measurable_const)⟩
  letI : VAddInvariantMeasure (↥L) (d → ℝ) volume :=
    ⟨fun z _ hs => (measurePreserving_add_left volume z.val).measure_preimage
      hs.nullMeasurableSet⟩
  have he : D =ᵐ[volume] Icc (0 : d → ℝ) 1 := by
    have hp : parallelepiped b = Icc (0 : d → ℝ) 1 := by
      rw [parallelepiped_basis_eq]
      ext x
      simp only [Set.mem_setOf_eq, b, Pi.basisFun_repr, Set.mem_Icc, Pi.le_def,
        Pi.zero_apply, Pi.one_apply, forall_and]
    rw [← hp]
    exact ZSpan.fundamentalDomain_ae_parallelepiped b volume
  let embed (z : d → ℤ) := ZSpan.floor b (fun i => (z i : ℝ))
  have hcast (z : d → ℤ) (i : d) : (embed z).val i = (z i : ℝ) := by
    simpa only [embed, b, Pi.basisFun_repr, Int.floor_intCast] using ZSpan.repr_floor_apply b (fun j => (z j : ℝ)) i
  let e : (d → ℤ) ≃ ↥L :=
    { toFun := embed
      invFun := fun v i => ⌊v.val i⌋
      left_inv := by
        intro z
        ext i
        simp only [hcast, Int.floor_intCast]
      right_inv := by
        intro v
        apply Subtype.ext
        ext i
        rw [hcast]
        have hz := ZSpan.repr_floor_apply b v.val i
        rw [ZSpan.floor_eq_self_of_mem _ _ v.property] at hz
        simpa [b] using hz.symm }
  rw [hd.integral_eq_tsum'' _ hf, ← e.tsum_eq]
  apply tsum_congr
  intro z
  have ht : (e z).val = fun i => (z i : ℝ) := funext (hcast z)
  change (∫ u in D, f ((e z).val + u) ∂volume) = _
  rw [ht, setIntegral_congr_set he]

/-- Contribution of one motif label to an arbitrary compactly supported
continuous first-moment test. -/
theorem motif_average [Fintype p] {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    (a : p) {f : (d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫ u in Icc (0 : d → ℝ) 1, ∑' z : d → ℤ, f (point V u (a, z)) ∂volume) =
    |(basis V).det|⁻¹ * ∫ x, f x ∂volume := by
  let A := (basis V).toLin'
  let g (x : d → ℝ) := f (x + offset V a)
  have hg : Continuous g := hf.comp (continuous_id.add continuous_const)
  have hgi : Integrable g volume :=
    ((measurePreserving_add_right volume (offset V a)).integrable_comp
      hf.aestronglyMeasurable).mpr (hf.integrable_of_hasCompactSupport hfc)
  have hA : Measurable A := A.continuous_of_finiteDimensional.measurable
  have hm : Measure.map A volume = ENNReal.ofReal |(basis V).det|⁻¹ • volume := by
    simpa only [abs_inv] using Real.map_matrix_volume_pi_eq_smul_volume_pi hv.ne_zero
  have hcomp : Integrable (g ∘ A) volume := by
    apply (integrable_map_measure hg.aestronglyMeasurable hA.aemeasurable).mp
    rw [hm]
    exact hgi.smul_measure ENNReal.ofReal_ne_top
  have hvalue : (∫ x, g (A x) ∂volume) = |(basis V).det|⁻¹ * ∫ x, f x ∂volume := by
    rw [← integral_map hA.aemeasurable hg.aestronglyMeasurable, hm, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    exact congrArg (fun r => |(basis V).det|⁻¹ * r) (integral_add_right_eq_self f (offset V a))
  have hs : ∃ t : Finset (d → ℤ), ∀ u ∈ Icc (0 : d → ℝ) 1, ∀ z, z ∉ t →
      f (point V u (a,z)) = 0 := by
    obtain ⟨s, hs⟩ := finite_window hv (show IsCompact (tsupport f) from hfc)
    refine ⟨s.image Prod.snd, fun u hu z hz => ?_⟩
    by_contra hne
    exact hz (Finset.mem_image.mpr ⟨(a,z), hs.self_of_nhds u hu (a,z)
      (subset_tsupport f hne), rfl⟩)
  obtain ⟨t, ht⟩ := hs
  rw [← hvalue]
  change _ = ∫ x, (g ∘ A) x ∂volume
  rw [unfold_cubes hcomp]
  change _ = ∑' z : d → ℤ, ∫ u in Icc (0 : d → ℝ) 1, f (point V u (a,z)) ∂volume
  rw [tsum_eq_sum (s := t) (fun z hz => show (∫ u in Icc (0 : d → ℝ) 1,
    f (point V u (a,z)) ∂volume) = 0 by
      refine Eq.trans (setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ))
        (fun u hu => ht u hu z hz)) ?_
      simp)]
  rw [← integral_finset_sum t]
  · exact setIntegral_congr_fun measurableSet_Icc fun u hu => tsum_eq_sum (ht u hu)
  · intro z _
    have hc : Continuous (fun u => f (point V u (a,z))) :=
      hf.comp ((continuous_point (a,z)).comp (continuous_const.prodMk continuous_id))
    exact hc.continuousOn.integrableOn_compact isCompact_Icc

/-- The density of the uniform-phase template is exactly the number of motif
labels divided by the absolute determinant, tested against all `C_c` kernels. -/
theorem phase_intensity [Fintype p] {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {f : (d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∑ a : p, ∫ u in Icc (0 : d → ℝ) 1, ∑' z : d → ℤ, f (point V u (a,z)) ∂volume) =
    (Fintype.card p : ℝ) / |(basis V).det| * ∫ x, f x ∂volume := by
  simp only [motif_average hv _ hf hfc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    div_eq_mul_inv, mul_assoc]

#print axioms unfold_cubes
#print axioms motif_average
#print axioms phase_intensity

end Paper2.Period
