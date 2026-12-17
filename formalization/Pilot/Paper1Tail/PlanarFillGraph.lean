import Pilot.Paper1Tail.PlanarFillKernel
import Pilot.Paper1Tail.PlanarCovariance

/-! Condition on the layered graph. The site formulas here use the
actual recursive four-slot counts. No count moment is an input. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Phase.FluxReal
open Paper1Tail.Planar (Layered budget load noise count coeff touch)
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 2000000
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} {d : ℕ} (k : ℕ) (L : I → ℕ) (P : I → Finset I)
  (β : I → I → ℝ) (b V : I → ℝ) (A : Grid d → Finset I)
  {owner : Grid d → Grid d} {cell : Grid d → Finset (Grid d)} {φ : ℝ} {D : ℕ}

def totalAt (ω : I → ℝ) (a : Grid d) := Planar.count k L P β b V (A a) ω

theorem total_meas (a : Grid d) : Measurable (fun ω => totalAt k L P β b V A ω a) := by
  unfold totalAt Planar.count
  refine Finset.measurable_sum _ (fun i _ => Measurable.add ?_ (Planar.noise_meas k L P β b V i))
  unfold load
  exact measurable_const.sub (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (Planar.noise_meas k L P β b V j))

theorem sum_base (a : Grid d) {n : ℕ} (ha : (A a).card = 4)
    (hb : ∀ i ∈ A a, b i = φ*n/4) : ∑ i ∈ A a, b i = φ*n := by
  rw [sum_congr rfl hb,sum_const,ha,nsmul_eq_mul]
  norm_num
  ring

theorem total_feasible (h : Layered L P) (a : Grid d) {n : ℕ}
    (ha : (A a).card = 4) (hb : ∀ i ∈ A a, b i = φ*n/4)
    (hd : ∀ i ∈ A a, (P i).card ≤ D) (hβ : ∀ i ∈ A a, ∀ j ∈ P i, |β j i| ≤ 1)
    (hn : budget k D+1 < min φ (1-φ)*n) (ω : I → ℝ) : Feasible n (totalAt k L P β b V A ω a) :=
  feasible_interior (Planar.count_feasible k L P β b V h _ ha hb hd hβ hn ω)

variable [DecidableEq I]

def graphForm (P : I → Finset I) (β : I → I → ℝ) (V : I → ℝ) (A : Grid d → Finset I)
    (a c : Grid d) := ∑ i ∈ touch P (A a) ∪ touch P (A c),
      V i * coeff P β (A a) i * coeff P β (A c) i

theorem graph_mean (h : Layered L P) (hk : 1 ≤ k) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ (k:ℝ)^2)
    (a : Grid d) {n : ℕ} (ha : (A a).card = 4) (hb : ∀ i ∈ A a, b i = φ*n/4) :
    (∫ ω, totalAt k L P β b V A ω a - φ*n ∂iid uniform I) = 0 := by
  rw [← sum_base b A a ha hb]
  exact Planar.count_centered k L P β b V h hk hv (A a)

theorem graph_cross (h : Layered L P) (hk : 1 ≤ k) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ (k:ℝ)^2)
    (a c : Grid d) {n m : ℕ} (ha : (A a).card = 4) (hb : ∀ i ∈ A a, b i = φ*n/4)
    (hc : (A c).card = 4) (hg : ∀ i ∈ A c, b i = φ*m/4) :
    (∫ ω, (totalAt k L P β b V A ω a - φ*n) * (totalAt k L P β b V A ω c - φ*m)
      ∂iid uniform I) = graphForm P β V A a c := by
  rw [← sum_base b A a ha hb,← sum_base b A c hc hg]
  exact Planar.count_covariance k L P β b V h hk hv _ _ _ subset_union_left subset_union_right

theorem graph_moments (h : Layered L P) (hk : 1 ≤ k) (hv : ∀ i, 1 ≤ V i ∧ V i ≤ (k:ℝ)^2)
    (hc : ∀ u a, u ∈ cell a ↔ owner u = a)
    (ha : ∀ a, (cell a).Nonempty → (A a).card = 4)
    (hb : ∀ a, (cell a).Nonempty → ∀ i ∈ A a, b i = φ*(cell a).card/4)
    (hd : ∀ i, (P i).card ≤ D) (hβ : ∀ i, ∀ j ∈ P i, |β j i| ≤ 1)
    (hn : ∀ a, (cell a).Nonempty → budget k D+1 < min φ (1-φ)*(cell a).card) :
    let Y := filled owner cell (totalAt k L P β b V A)
    (∀ x, (∫ ω, ∫ w, Y x ω w ∂law d ∂iid uniform I) = φ) ∧
    (∀ x y, (∫ ω, ∫ w, Y x ω w * Y y ω w ∂law d ∂iid uniform I) - φ^2 =
      entry φ owner cell (graphForm P β V A) x y) ∧
    (∀ a, (cell a).Nonempty → graphForm P β V A a a ≤ (budget k D)^2) := by
  have hf (a) (hs : (cell a).Nonempty) : ∀ᵐ ω ∂iid uniform I,
      Feasible (cell a).card (totalAt k L P β b V A ω a) :=
    ae_of_all _ (total_feasible k L P β b V A h a (ha a hs) (hb a hs) (fun i _ => hd i)
      (fun i _ => hβ i) (hn a hs))
  have hz (a) (hs : (cell a).Nonempty) := graph_mean k L P β b V A h hk hv a (ha a hs) (hb a hs)
  have hp (a c) (hs : (cell a).Nonempty) (ht : (cell c).Nonempty) := graph_cross k L P β b V A h hk hv
    a c (ha a hs) (hb a hs) (ha c ht) (hb c ht)
  refine ⟨filled_mean hc (total_meas k L P β b V A) hf hz,
    filled_covariance hc (total_meas k L P β b V A) hf hz hp,fun a hs => ?_⟩
  rw [← hp a a hs hs]
  exact variance_bound (total_meas k L P β b V A a) (ae_of_all _
    (Planar.count_bound k L P β b V (A a) (ha a hs) (hb a hs) (fun i _ => hd i) (fun i _ => hβ i)))

#print axioms total_meas
#print axioms sum_base
#print axioms total_feasible
#print axioms graph_mean
#print axioms graph_cross
#print axioms graph_moments
end Paper1Tail.PlanarFill
end
