import Pilot.Paper1Tail.PlanarExitMass

/-! A four-color cylinder uses a disjoint set of addresses for each
color, even if the four ancestral paths meet or the levels differ. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {P I : Type}

theorem window_mass {K : Type} [Fintype K] (g : K → Fin 4 × ℕ × P) (hg : Function.Injective g)
    (T : K → Set ℝ) (ht : ∀ k, MeasurableSet (T k)) :
    poolLaw P {u | ∀ k, u (g k) ∈ T k} = ∏ k, uniform (T k) := by
  have hm : Measurable (fun u : Pool P => fun k => u (g k)) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply (g k))
  rw [← Measure.pi_pi (fun _ : K => uniform) T,← finite_law uniform g hg,
    Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  congr 1
  ext u
  simp [Set.mem_pi]

theorem windows_indep (d : Fin 4 → ℕ) (p : Fin 4 → ℕ → P)
    (T : (c : Fin 4) → Fin (d c) → Set ℝ) (ht : ∀ c k, MeasurableSet (T c k)) :
    poolLaw P {u | ∀ c, ∀ k : Fin (d c), u (c,k,p c k) ∈ T c k} =
      ∏ c, poolLaw P {u | ∀ k : Fin (d c), u (c,k,p c k) ∈ T c k} := by
  let g (z : Σ c, Fin (d c)) := (z.1,z.2.val,p z.1 z.2)
  have hg : Function.Injective g := by
    rintro ⟨c,k⟩ ⟨c',k'⟩ he
    have hc : c = c' := congrArg Prod.fst he
    subst c'
    have hk : k = k' := Fin.ext (congrArg (fun x => x.2.1) he)
    subst k'
    rfl
  have he := window_mass g hg (fun z => T z.1 z.2) (fun z => ht _ _)
  rw [Fintype.prod_sigma] at he
  simp only [Sigma.forall,g] at he
  refine he.trans (prod_congr rfl fun c _ => ?_)
  exact (window_mass (fun k : Fin (d c) => (c,k.val,p c k))
    (fun _ _ h => Fin.ext (congrArg (fun x => x.2.1) h)) (T c) (ht c)).symm

variable (p : ℕ → P) (i : ℕ → I) (s : ℕ → Finset I) (w : ℕ → I → ℝ)

def eventCut (j : ℕ) (k : Fin (j+1)) :=
  if k.val < j then promoted (i k) (s k) (w k) else (promoted (i k) (s k) (w k))ᶜ

theorem past_cut (c : Fin 4) (j : ℕ) (u : Pool P) : u ∈ leaves p i s w c j ↔
    ∀ k : Fin (j+1), u (c,k,p k) ∈ eventCut i s w j k := by
  constructor
  · rintro ⟨hy,hn⟩ k
    rw [eventCut]
    split_ifs with h
    · exact hy _ (mem_range.mpr h)
    · intro hk
      apply hn
      intro n hn'
      have hn'' := mem_range.mp hn'
      by_cases hnk : n = k.val
      · subst n; exact hk
      · exact hy n (mem_range.mpr (by omega))
  · intro H
    constructor
    · intro n hn
      have h := mem_range.mp hn
      simpa only [eventCut,if_pos h,readLine] using H ⟨n,Nat.lt_succ_of_lt h⟩
    · intro h
      have hc := H ⟨j,Nat.lt_succ_self j⟩
      simp only [eventCut,lt_self_iff_false,if_false,Set.mem_compl_iff] at hc
      exact hc (h _ (mem_range.mpr (Nat.lt_succ_self j)))

variable [MeasurableSpace I] [MeasurableSingletonClass I]

theorem eventCut_meas (j : ℕ) (k : Fin (j+1)) : MeasurableSet (eventCut i s w j k) := by
  unfold eventCut
  split_ifs
  · exact promoted_meas _ _ _
  · exact (promoted_meas _ _ _).compl

theorem leaves_indep (p' : Fin 4 → ℕ → P) (i' : Fin 4 → ℕ → I)
    (s' : Fin 4 → ℕ → Finset I) (w' : Fin 4 → ℕ → I → ℝ) (j : Fin 4 → ℕ) :
    poolLaw P (⋂ c, leaves (p' c) (i' c) (s' c) (w' c) c (j c)) =
      ∏ c, poolLaw P (leaves (p' c) (i' c) (s' c) (w' c) c (j c)) := by
  have he (c) : leaves (p' c) (i' c) (s' c) (w' c) c (j c) =
      {u : Pool P | ∀ k : Fin (j c+1), u (c,k,p' c k) ∈ eventCut (i' c) (s' c) (w' c) (j c) k} :=
    Set.ext (past_cut _ _ _ _ _ _)
  simp_rw [he,Set.iInter_setOf]
  exact windows_indep _ _ _ (fun _ _ => eventCut_meas _ _ _ _ _)

#print axioms window_mass
#print axioms windows_indep
#print axioms past_cut
#print axioms eventCut_meas
#print axioms leaves_indep
end Paper1Tail.Planar
end
