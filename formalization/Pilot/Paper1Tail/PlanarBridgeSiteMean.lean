import Pilot.Paper1Tail.PlanarBridgeSiteMoment

/-! The mean needs valid conditional variances only on the graph of
actual bottom centers. No hypothesis on any unused site is made. -/
open MeasureTheory Finset Paper1Tail.Kernel Paper1Tail.Planar.Lattice
open Paper1Phase.FluxReal Paper1Full.Resampling
open Paper1Tail.PlanarFill (CountMarks countLaw)
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Bridge
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 2500000
variable {B : ℝ} (J ε : ℝ) {r : Priorities} {z : Scene B r} {Y : Post → Plane}

theorem site_mean (k : ℕ) (d : Triple) (Λ : ℝ) (b : Post → ℝ)
    (a : Bottom B r) (x : ℝ) (ha : ∀ j, b (j,a.val) = x / 4)
    (hz : completed B r z.1) (hY : ∀ n, Y (Lattice.raw B r n) = z.2 n)
    (hw : ∀ n, 0 < ∑ p ∈ choices B J r z n, values B J r z ε n p)
    (hk : 1 ≤ k) (hvar : ∀ n, 1 ≤ variance Λ (choices B J r z) (values B J r z ε) n ∧
      variance Λ (choices B J r z) (values B J r z ε) n ≤ (k:ℝ)^2) :
    (∫ m, siteCount B J ε r z.1 Y k d Λ b a.val m - x ∂countLaw Post) = 0 := by
  let e := embedNode (centerMap B r)
  let L := grade B r z
  let P := parents B J r z
  let T := choices B J r z
  let W := values B J r z ε
  let b₀ := fun n => b (Lattice.raw B r n)
  let β := arrows (target B r) (fun t v => bary (displacement z.2 (target B r) t v))
  let L' := siteLevel B r z.1
  let P' := siteParents B J r z.1
  let T' := siteTable B J r z.1
  let W' := siteValue B J ε r z.1 Y
  let U := window L P (fiber a)
  have h := graph_layered hz J
  have hh := raw_projection e k d Λ (L:=L) (P:=P) (β:=β) (b:=b₀) (T:=T) (W:=W)
    (L':=L') (P':=P') (β':=siteArrow Y) (b':=b) (T':=T') (W':=W') (U:=U)
    (window_closed L P h (fiber a)) (fun n _ => siteParents_map hz J n)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ hp => siteValue_eq ε hz hY hp)
    (fun i _ _ _ _ hp _ => siteArrow_eq hz hY hp i) (fun n _ => hw n)
  have ha' : (fiber a).map e = fiber a.val := fiber_map (centerMap B r) a
  have hx : ∑ i ∈ fiber a, b₀ i = x := fiber_sum a ha
  change (∫ m, raw k d Λ L' P' (siteArrow Y) b T' W' (fiber a.val) m.1 m.2 - x ∂countLaw Post) = 0
  rw [integral_prod _ (raw_integrable k d Λ L' P' (siteArrow Y) b T' W' _ x)]
  apply integral_eq_zero_of_ae
  filter_upwards [hh] with ω hω
  have he (u) : raw k d Λ L' P' (siteArrow Y) b T' W' (fiber a.val) ω u =
      raw k d Λ L P β b₀ T W (fiber a) (project e ω) (project e u) := by
    rw [← ha']
    exact hω u _ (self_window L P (fiber a))
  let α := fun j => β j (Paper1Tail.Planar.select d T W (project e ω) j)
  have hm := Paper1Tail.PlanarFill.total_meas k L P α b₀ (variance Λ T W) (fun _ : Grid 2 => fiber a) 0
  have hm' : Measurable (fun u => raw k d Λ L P β b₀ T W (fiber a) (project e ω) u - x) :=
    hm.sub measurable_const
  simp only [he]
  refine (project_integral e hm').trans ?_
  rw [← hx]
  exact count_centered k L P α b₀ (variance Λ T W) h hk hvar (fiber a)

#print axioms site_mean
end Paper1Tail.Planar.Bridge
end
