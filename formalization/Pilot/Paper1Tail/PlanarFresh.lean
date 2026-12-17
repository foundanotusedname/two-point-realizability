import Pilot.Paper1Tail.PlanarStage
import Pilot.Paper1Closure.Faces

/-! Resampling the mark at a node leaves all incoming errors and every
other node on the same level unchanged. -/
open MeasureTheory Paper1Phase.FluxReal Paper1Full.Resampling Paper1.Closure.Faces
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} [DecidableEq I] (k : ℕ) (L : I → ℕ) (P : I → Finset I)
  (β : I → I → ℝ) (b V : I → ℝ)

theorem noise_earlier (h : Layered L P) {i j : I} (hij : i ≠ j) (ho : L i ≤ L j)
    (ω : I → ℝ) (u : ℝ) :
    noise k L P β b V i (replace j (ω,u)) = noise k L P β b V i ω := by
  suffices ∀ n i, L i = n → i ≠ j → L i ≤ L j →
      noise k L P β b V i (replace j (ω,u)) = noise k L P β b V i ω from this _ i rfl hij ho
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha hne hle
    have he : load k L P β b V a (replace j (ω,u)) = load k L P β b V a ω := by
      unfold load
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have hh := h a c hc
      rw [ih (L c) (by omega) c rfl (by intro e; subst c; omega) (by omega)]
    rw [noise_eq k L P β b V h,noise_eq k L P β b V h a ω,he]
    simp [replace,hne]

theorem noise_fresh (h : Layered L P) (i : I) (ω : I → ℝ) (u : ℝ) :
    noise k L P β b V i (replace i (ω,u)) = error k (load k L P β b V i ω) (V i) u := by
  have he : load k L P β b V i (replace i (ω,u)) = load k L P β b V i ω := by
    unfold load
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hh := h i j hj
    rw [noise_earlier k L P β b V h (i:=j) (j:=i) (by intro e; subst j; omega) (by omega)]
  rw [noise_eq k L P β b V h,he]
  simp [replace]

theorem refresh (i : I) (G : (I → ℝ) → ℝ) (hg : Measurable G) (hi : Integrable G (iid uniform I)) :
    (∫ ω, G ω ∂iid uniform I) = ∫ ω, ∫ u, G (replace i (ω,u)) ∂uniform ∂iid uniform I := by
  have hp := replace_preserving i
  have he := integral_map (μ:=(iid uniform I).prod uniform) hp.measurable.aemeasurable
    hg.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.trans (integral_prod _ ((hp.integrable_comp hg.aestronglyMeasurable).mpr hi))

#print axioms noise_earlier
#print axioms noise_fresh
#print axioms refresh
end Paper1Tail.Planar
end
