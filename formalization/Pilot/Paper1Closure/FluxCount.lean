import Pilot.Paper1Closure.RealFlow

/-! Finite boundary flux on the infinite lattice. Each retained vertex has
both of its outgoing edges and both of its incoming edges. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Arrow Paper1.Boxes.OldGroups
open Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ} {u v : Grid d} {w : Grid d → Bool}

def direction (u v : Grid d) (b : Bool) := if b then u else v

def target (u v : Grid d) (e : Edge d) := e.1 + direction u v e.2

def edges (u v : Grid d) (A : Finset (Grid d)) : Finset (Edge d) :=
  A.biUnion fun x => {(x,true),(x,false),(x-u,true),(x-v,false)}

theorem incident (A : Finset (Grid d)) {x : Grid d} (hx : x ∈ A) (b : Bool) :
    (x,b) ∈ edges u v A ∧ (x-direction u v b,b) ∈ edges u v A := by
  constructor <;> refine mem_biUnion.mpr ⟨x,hx,?_⟩ <;> cases b <;> simp [direction]

theorem incidence_sum {S : Finset (Edge d)} (F : Edge d → ℝ) (x : Grid d)
    (t : Bool → Grid d) (ht : ∀ b, (x-t b,b) ∈ S) :
    (∑ e ∈ S, if e.1+t e.2 = x then F e else 0) =
      F (x-t true,true) + F (x-t false,false) := by
  have he (e : Edge d) : (if e.1+t e.2 = x then F e else 0) =
      (if e = (x-t true,true) then F e else 0) + (if e = (x-t false,false) then F e else 0) := by
    rcases e with ⟨z,b⟩
    cases b <;> simp [eq_sub_iff_add_eq]
  simp only [he,sum_add_distrib,sum_ite_eq',if_pos (ht _)]

theorem div_eq (u v : Grid d) (A : Finset (Grid d)) (F : Edge d → ℝ) (x : Grid d) (hx : x ∈ A) :
    Paper1Phase.FluxReal.divergence (edges u v A) Prod.fst (target u v) F x = div u v F x := by
  have hs := incidence_sum (S:=edges u v A) F x (fun _ => 0)
    (fun b => by simpa only [sub_zero] using (incident (u:=u) (v:=v) A hx b).1)
  simp only [add_zero,sub_zero] at hs
  have ht := incidence_sum (S:=edges u v A) F x (direction u v) (fun b => (incident A hx b).2)
  rw [Paper1Phase.FluxReal.divergence,sum_sub_distrib,hs]
  unfold target
  rw [ht]
  simp only [direction,div,Bool.false_eq_true,if_true,if_false]
  ring

def fluxCount (u v : Grid d) (φ : ℝ) (A : Finset (Grid d)) (F : Edge d → ℝ) :=
  φ * A.card - net (edges u v A) A Prod.fst (target u v) F

def boundarySize (u v : Grid d) (A : Finset (Grid d)) :=
  (boundary (edges u v A) A Prod.fst (target u v)).card

theorem count_integral_ae (hd : 2 ≤ d) (φ : ℝ) :
    let u := axis d 0
    let v := axis d 1
    ∀ᵐ w ∂law d, ∀ U : Grid d → ℝ, ∀ A : Finset (Grid d), ∃ k : ℤ,
      fluxCount u v φ A (masked u v φ w U) = k ∧ |(k:ℝ) - φ*A.card| ≤ (boundarySize u v A:ℝ)/2 := by
  intro u v
  filter_upwards [all_integral hd φ] with a ha
  intro U A
  let F := masked u v φ a U
  have hi (x : Grid d) (hx : x ∈ A) : ∃ k : ℤ,
      φ - Paper1Phase.FluxReal.divergence (edges u v A) Prod.fst (target u v) F x = k := by
    rw [div_eq _ _ _ _ _ hx]
    exact ha U x
  obtain ⟨k,hk⟩ := integer_count _ _ _ _ _ _ hi
  refine ⟨k,hk,?_⟩
  rw [← hk]
  exact count_deviation _ _ _ _ _ _ (fun e _ => mask_bound u v φ a U e)

theorem capacity {φ : ℝ} {K : ℤ} {N b : ℕ}
    (ha : (b:ℝ) ≤ min φ (1-φ) * N) (hk : |(K:ℝ) - φ*N| ≤ (b:ℝ)/2) :
    0 ≤ K ∧ K ≤ N ∧ min φ (1-φ) / 2 * N ≤ (K:ℝ) ∧
      (K:ℝ) ≤ (1 - min φ (1-φ) / 2) * N := by
  have hp := mul_le_mul_of_nonneg_right (min_le_left φ (1-φ)) (Nat.cast_nonneg (α:=ℝ) N)
  have hq := mul_le_mul_of_nonneg_right (min_le_right φ (1-φ)) (Nat.cast_nonneg (α:=ℝ) N)
  obtain ⟨hl,hu⟩ := abs_le.mp hk
  have h0 := Nat.cast_nonneg (α:=ℝ) b
  have hx : 0 ≤ (K:ℝ) := by linarith
  have hy : (K:ℝ) ≤ (N:ℝ) := by linarith
  exact ⟨by exact_mod_cast hx,by exact_mod_cast hy,by linarith,by linarith⟩

#print axioms direction
#print axioms target
#print axioms edges
#print axioms incident
#print axioms incidence_sum
#print axioms div_eq
#print axioms fluxCount
#print axioms boundarySize
#print axioms count_integral_ae
#print axioms capacity
end Paper1.Closure.Flow
end
