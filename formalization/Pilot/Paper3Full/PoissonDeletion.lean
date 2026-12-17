import Pilot.Paper3Full.PoissonFunctional

/-! Deletion identities for products of proposal survival probabilities.
No division is used, since an earlier proposal may block with certainty. -/
open MeasureTheory Filter Paper3.PoissonInsertion Paper3.PoissonSample
open scoped Topology
noncomputable section
namespace Paper3.PoissonSweep
variable {E : Type}

theorem tableProduct_mem {f : E → ℝ} (hb : ∀ a, f a ∈ Set.Icc 0 1) (ω : Table E) :
    tableProduct f ω ∈ Set.Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto (partialProduct_limit hb ω)
    (Eventually.of_forall (fun n => partialProduct_mem hb n ω))

theorem tableProduct_mul {f g : E → ℝ}
    (hf : ∀ a, f a ∈ Set.Icc 0 1) (hg : ∀ a, g a ∈ Set.Icc 0 1) (ω : Table E) :
    tableProduct (fun a => f a * g a) ω = tableProduct f ω * tableProduct g ω := by
  have hb (a : E) : f a * g a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hf a).1 (hg a).1,(mul_le_of_le_one_right (hf a).1 (hg a).2).trans (hf a).2⟩
  apply tendsto_nhds_unique (partialProduct_limit hb ω)
  apply ((partialProduct_limit hf ω).mul (partialProduct_limit hg ω)).congr'
  filter_upwards with n
  simp only [partialProduct,batchProduct,Finset.prod_mul_distrib]

theorem tableProduct_change {f : E → ℝ} (hf : ∀ a, f a ∈ Set.Icc 0 1)
    (ω : Table E) (i : ℕ) (z : Batch E) (c : ℝ)
    (he : batchProduct f (ω i) = c * batchProduct f z) :
    tableProduct f ω = c * tableProduct f (Function.update ω i z) := by
  apply tendsto_nhds_unique (partialProduct_limit hf ω)
  apply ((partialProduct_limit hf (Function.update ω i z)).const_mul c).congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  have hi := Finset.mem_range.mpr hn
  have hrest : (∏ k ∈ (Finset.range n).erase i, batchProduct f (Function.update ω i z k)) =
      ∏ k ∈ (Finset.range n).erase i, batchProduct f (ω k) := by
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  change c * partialProduct f n (Function.update ω i z) = partialProduct f n ω
  unfold partialProduct
  rw [← Finset.mul_prod_erase (Finset.range n) (fun k => batchProduct f (Function.update ω i z k)) hi,← Finset.mul_prod_erase _ (fun k => batchProduct f (ω k)) hi,
    Function.update_self,hrest,he,mul_assoc]

theorem tableProduct_delete {f : E → ℝ} (hf : ∀ a, f a ∈ Set.Icc 0 1)
    (ω : Table E) (i : ℕ) {n : ℕ} (x : Fin (n+1) → E) (j : Fin (n+1))
    (he : ω i = (⟨n+1,x⟩ : Batch E)) :
    tableProduct f ω = f (x j) * tableProduct f (Function.update ω i (⟨n,rest j x⟩ : Batch E)) := by
  apply tableProduct_change hf
  rw [he]
  exact Fin.prod_univ_succAbove (fun k => f (x k)) j

variable [MeasurableSpace E] [Nonempty E] {W : Type} [MeasurableSpace W]
theorem product_parameter {f : W → E → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : W × Table E => tableProduct (f p.1) p.2) := by
  have h : Measurable (fun p : W × Batch E => batchProduct (f p.1) p.2) := by
    apply product_batch
    intro n
    change Measurable (fun p : W × (Fin n → E) => ∏ j, f p.1 (p.2 j))
    exact Finset.measurable_prod _ fun j _ => hf.comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  unfold tableProduct partialProduct
  apply Measurable.iInf
  intro n
  exact Finset.measurable_prod _ fun i _ => h.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

#print axioms tableProduct_mem
#print axioms tableProduct_mul
#print axioms tableProduct_change
#print axioms tableProduct_delete
#print axioms product_parameter
end Paper3.PoissonSweep
end
