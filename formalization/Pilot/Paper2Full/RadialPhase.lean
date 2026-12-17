import Pilot.Paper2Full.RadialWindow

/-! A single translation strictly separates the finite motif from every
cell face, uniformly under sufficiently small Euclidean perturbations. -/
open Matrix Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.Period
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1600000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]

theorem motif_clearance (A : Matrix (Fin d) (Fin d) ℝ) (w : Fin m → Fin d → ℝ) :
    ∃ (u : Fin d → ℝ) (k : Fin m → Fin d → ℤ) (δ : ℝ), 0 < δ ∧
    ∀ y ∈ ball (0 : Space d) δ, ∀ a i,
      coordinates A y i + ((k a i:ℝ) + u i) + w a i ∈ Ioo (0:ℝ) 1 := by
  let gap (p : Fin m × Fin d) := 1 - Int.fract (w p.1 p.2)
  obtain ⟨p,_,hmin⟩ := Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
  have hg : 0 < gap p := sub_pos.mpr (Int.fract_lt_one _)
  let u : Fin d → ℝ := fun _ => gap p / 2
  let k : Fin m → Fin d → ℤ := fun a i => -⌊w a i⌋
  have hi (a : Fin m) (i : Fin d) : (k a i:ℝ) + u i + w a i ∈ Ioo (0:ℝ) 1 := by
    have h : gap p ≤ 1 - Int.fract (w a i) := hmin (a,i) (Finset.mem_univ _)
    have hn := Int.fract_nonneg (w a i)
    rw [Int.fract] at h hn
    simp only [k,u,Int.cast_neg,mem_Ioo]
    have eq : -((⌊w a i⌋:ℤ):ℝ) + gap p / 2 + w a i = (w a i - ↑⌊w a i⌋) + gap p / 2 := by ring
    rw [eq]
    refine ⟨add_pos_of_nonneg_of_pos hn (half_pos hg),?_⟩
    have hlt : (w a i - ↑⌊w a i⌋) + gap p / 2 < (w a i - ↑⌊w a i⌋) + gap p :=
      add_lt_add_of_le_of_lt le_rfl (half_lt_self hg)
    exact hlt.trans_le (by rw [add_comm]; exact le_sub_iff_add_le.mp h)
  have ht : ∀ᶠ y in 𝓝 (0 : Space d), ∀ a i,
      coordinates A y i + ((k a i:ℝ) + u i) + w a i ∈ Ioo (0:ℝ) 1 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun i => ?_
    have hcont : Continuous (fun y : Space d => coordinates A y i + ((k a i:ℝ) + u i) + w a i) :=
      (((continuous_apply i).comp (coordinates_continuous A)).add continuous_const).add continuous_const
    have h0 : coordinates A 0 i + ((k a i:ℝ) + u i) + w a i ∈ Ioo (0:ℝ) 1 := by
      simpa [coordinates] using hi a i
    exact (hcont.tendsto 0).eventually (isOpen_Ioo.eventually_mem h0)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨u,k,δ,hδ,fun _ hy => hb hy⟩

def cellLabels (k : Fin m → Fin d → ℤ) (M : ℕ) : Fin (m*M^d) ↪ (Fin m × (Fin d → ℤ)) :=
  let e : Fin (m*M^d) ≃ (Fin m × (Fin d → Fin M)) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_fun] :
      Fintype.card (Fin m × (Fin d → Fin M)) = m*M^d)).symm
  e.toEmbedding.trans
    { toFun := fun b => (b.1,fun i => ((b.2 i).val:ℤ) + k b.1 i)
      inj' := by
        rintro ⟨a,c⟩ ⟨a',c'⟩ h
        have ha : a = a' := congrArg Prod.fst h
        subst a'
        refine Prod.ext rfl ?_
        funext i
        apply Fin.ext
        have hh : ((c i).val:ℤ) + k a i = ((c' i).val:ℤ) + k a i :=
          congrFun (congrArg Prod.snd h) i
        exact_mod_cast add_right_cancel hh }

#print axioms cellLabels
#print axioms motif_clearance
end Paper2.Selection
end
