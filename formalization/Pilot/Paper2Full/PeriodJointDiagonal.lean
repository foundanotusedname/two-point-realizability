import Pilot.Paper2Full.PeriodDiagonal

/-!
# A common subsequence of components for several types of observations

The period index is external. A single candidate at that period controls
all three countable lists, as well as the error in the intensity.
-/

open Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000
variable {Q I J K : Type}

def nearRange (U : Q → ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ q r : Q, U q - ε ≤ F j ∧ F j ≤ U r + ε

theorem encoded_diagonal [Encodable I] (i₀ : I)
    (U : ℕ → I → Q → ℝ) (b : I → ℝ) (F : ℕ → ℕ → I → ℝ)
    (D : ℕ → ℝ) (R : ℕ → ℕ → ℝ)
    (hu : ∀ i, TendstoUniformly (fun l q => U l i q) (fun _ => b i) atTop)
    (hr : ∀ l, Tendsto (R l) atTop (𝓝 (D l)))
    (he : ∀ l i, nearRange (U l i) (fun j => F l j i)) :
    ∃ j : ℕ → ℕ, (∀ l, l ≤ j l) ∧ Tendsto (fun l => R l (j l) - D l) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun l => F l (j l) i) atTop (𝓝 (b i)) := by
  let a (n : ℕ) := (Encodable.decode n : Option I).getD i₀
  have ha (i : I) : a (Encodable.encode i) = i := by simp [a]
  obtain ⟨j,hj,hd,hf⟩ := component_diagonal (fun l n => U l (a n)) (fun n => b (a n))
    (fun l t n => F l t (a n)) D R (fun n => hu (a n)) hr (fun l n => he l (a n))
  refine ⟨j,hj,hd,?_⟩
  intro i
  simpa only [ha i] using hf (Encodable.encode i)

theorem joint_diagonal [Encodable I] [Encodable J] [Encodable K] (i₀ : I)
    (D : ℕ → ℝ) (R : ℕ → ℕ → ℝ) {ρ : ℝ} (hd : Tendsto D atTop (𝓝 ρ))
    (hr : ∀ l, Tendsto (R l) atTop (𝓝 (D l)))
    (U : ℕ → I → Q → ℝ) (b : I → ℝ) (F : ℕ → ℕ → I → ℝ)
    (V : ℕ → J → Q → ℝ) (c : J → ℝ) (G : ℕ → ℕ → J → ℝ)
    (W : ℕ → K → Q → ℝ) (e : K → ℝ) (H : ℕ → ℕ → K → ℝ)
    (hu : ∀ i, TendstoUniformly (fun l q => U l i q) (fun _ => b i) atTop)
    (hv : ∀ i, TendstoUniformly (fun l q => V l i q) (fun _ => c i) atTop)
    (hw : ∀ i, TendstoUniformly (fun l q => W l i q) (fun _ => e i) atTop)
    (hf : ∀ l i, nearRange (U l i) (fun j => F l j i))
    (hg : ∀ l i, nearRange (V l i) (fun j => G l j i))
    (hh : ∀ l i, nearRange (W l i) (fun j => H l j i)) :
    ∃ j : ℕ → ℕ, (∀ l, l ≤ j l) ∧ Tendsto (fun l => R l (j l)) atTop (𝓝 ρ) ∧
      (∀ i, Tendsto (fun l => F l (j l) i) atTop (𝓝 (b i))) ∧
      (∀ i, Tendsto (fun l => G l (j l) i) atTop (𝓝 (c i))) ∧
      (∀ i, Tendsto (fun l => H l (j l) i) atTop (𝓝 (e i))) := by
  let A (l : ℕ) : I ⊕ J ⊕ K → Q → ℝ := Sum.elim (U l) (Sum.elim (V l) (W l))
  let B : I ⊕ J ⊕ K → ℝ := Sum.elim b (Sum.elim c e)
  let C (l j : ℕ) : I ⊕ J ⊕ K → ℝ := Sum.elim (F l j) (Sum.elim (G l j) (H l j))
  have ha : ∀ i, TendstoUniformly (fun l q => A l i q) (fun _ => B i) atTop := by
    rintro (i | i | i)
    · exact hu i
    · exact hv i
    · exact hw i
  have hc : ∀ l i, nearRange (A l i) (fun j => C l j i) := by
    rintro l (i | i | i)
    · exact hf l i
    · exact hg l i
    · exact hh l i
  obtain ⟨j,hj,hR,hC⟩ := encoded_diagonal (.inl i₀) A B C D R ha hr hc
  refine ⟨j,hj,?_,fun i => hC (.inl i),fun i => hC (.inr (.inl i)),fun i => hC (.inr (.inr i))⟩
  simpa only [sub_add_cancel,zero_add] using hR.add hd

#print axioms nearRange
#print axioms encoded_diagonal
#print axioms joint_diagonal

end Paper2.Period
