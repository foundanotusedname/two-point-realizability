import Pilot.Paper3Full.PoissonWeighted

/-! Conditional first and second moments on the original proposal table.
For distinct insertions both directions of the direct test remain present.
The diagonal value is one because a point is never earlier than itself. -/
open MeasureTheory Paper3.PoissonSample Paper3.PoissonSpatial Paper3.PoissonInsertion
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonSweep
variable {E : Type}

theorem congr_delete {F G : E → Table E → ℝ≥0∞} (ω : Table E)
    (he : ∀ (i n : ℕ) (x : Fin (n+1) → E) (j : Fin (n+1)), ω i = (⟨n+1,x⟩ : Batch E) →
      F (x j) (Function.update ω i ⟨n,rest j x⟩) = G (x j) (Function.update ω i ⟨n,rest j x⟩)) :
    sweep F ω = sweep G ω := by
  unfold sweep
  apply tsum_congr
  intro i
  cases hi : ω i with
  | mk n x =>
    cases n with
    | zero => rfl
    | succ n =>
      unfold visit
      simp only [removeOne]
      exact Finset.sum_congr rfl (fun j _ => he i n x j hi)

theorem conditional_pair (g : E → E → ℝ) (hb : ∀ a x, g a x ∈ Set.Icc 0 1)
    (hs : ∀ a, g a a = 1) (w : E → E → ℝ≥0∞) (ω : Table E) :
    sweep (fun a => sweep (fun b _ => w a b * ENNReal.ofReal
      (tableProduct (g a) ω * tableProduct (g b) ω))) ω =
    sweep (fun a => sweep (fun b τ => (w a b * ENNReal.ofReal (g a b * g b a)) *
      ENNReal.ofReal (tableProduct (fun x => g a x * g b x) τ))) ω := by
  apply congr_delete
  intro i n x j he
  let τ := Function.update ω i (⟨n,rest j x⟩ : Batch E)
  have hx (t : E) : tableProduct (g t) ω = g t (x j) * tableProduct (g t) τ :=
    tableProduct_delete (hb t) ω i x j he
  apply congr_delete
  intro k m y l hy
  let σ := Function.update τ k (⟨m,rest l y⟩ : Batch E)
  have hz (t : E) : tableProduct (g t) τ = g t (y l) * tableProduct (g t) σ :=
    tableProduct_delete (hb t) τ k y l hy
  change w (x j) (y l) * ENNReal.ofReal (tableProduct (g (x j)) ω * tableProduct (g (y l)) ω) =
    (w (x j) (y l) * ENNReal.ofReal (g (x j) (y l) * g (y l) (x j))) *
      ENNReal.ofReal (tableProduct (fun z => g (x j) z * g (y l) z) σ)
  rw [hx (x j),hx (y l),hz (x j),hz (y l),hs,hs,one_mul,one_mul,
    tableProduct_mul (hb (x j)) (hb (y l)),mul_assoc (w _ _),
    ← ENNReal.ofReal_mul (mul_nonneg (hb _ _).1 (hb _ _).1)]
  congr 2
  ring

variable [MeasurableSpace E] [Nonempty E] (ν : Measure E) [SigmaFinite ν]

theorem full_first {g : E → E → ℝ} (hg : Measurable (Function.uncurry g))
    (hb : ∀ a x, g a x ∈ Set.Icc 0 1) (hs : ∀ a, g a a = 1)
    (hi : ∀ a, Integrable (fun x => 1 - g a x) ν) {w : E → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ ω, sweep (fun a _ => w a * ENNReal.ofReal (tableProduct (g a) ω)) ω ∂processLaw ν) =
    ∫⁻ a, w a * ENNReal.ofReal (Real.exp (-(∫ x, 1 - g a x ∂ν))) ∂ν := by
  refine Eq.trans ?_ (weighted_one ν hg hb hi hw)
  apply lintegral_congr
  intro ω
  apply congr_delete
  intro i n x j he
  rw [tableProduct_delete (hb (x j)) ω i x j he,hs,one_mul]

theorem full_second {g : E → E → ℝ} (hg : Measurable (Function.uncurry g))
    (hb : ∀ a x, g a x ∈ Set.Icc 0 1) (hs : ∀ a, g a a = 1)
    (hi : ∀ a, Integrable (fun x => 1 - g a x) ν)
    {w : E → E → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    (∫⁻ ω, sweep (fun a => sweep (fun b _ => w a b * ENNReal.ofReal
      (tableProduct (g a) ω * tableProduct (g b) ω))) ω ∂processLaw ν) =
    ∫⁻ a, ∫⁻ b, (w a b * ENNReal.ofReal (g a b * g b a)) *
      ENNReal.ofReal (Real.exp (-(∫ x, 1 - g a x * g b x ∂ν))) ∂ν ∂ν := by
  have ht : Measurable (fun p : E × E => w p.1 p.2 * ENNReal.ofReal (g p.1 p.2 * g p.2 p.1)) :=
    hw.mul (hg.mul (hg.comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  simp_rw [conditional_pair g hb hs w]
  exact weighted_two ν hg hb hi (w:=fun a b => w a b * ENNReal.ofReal (g a b * g b a)) ht

#print axioms congr_delete
#print axioms conditional_pair
#print axioms full_first
#print axioms full_second
end Paper3.PoissonSweep
end
