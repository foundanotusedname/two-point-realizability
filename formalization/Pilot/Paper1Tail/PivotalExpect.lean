import Pilot.Paper1Tail.PivotalStream
import Pilot.Paper1Tail.PivotalLaw

/-! Integrating out a fresh layer. The conditional mean is the previous
value, and products at distinct positions are supermartingales. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Phase.FluxReal Paper1.Boxes
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {d : ℕ} {φ : ℝ}

theorem next_loads (φ : ℝ) (ω : Field d) (k : ℕ) (u : Grid d → Layer d k) :
    loads φ (refreshField k (ω,u)) (k+1) =
      stage (scale_pos k) (fun a => (u a).1) (loads φ ω k) (fun a => (u a).2) := by
  rw [loads,loads_past φ ω k u le_rfl]
  have he (x : Grid d) : refreshField k (ω,u) x k = u x := Function.update_self _ _ _
  have hw : marks (refreshField k (ω,u)) k = fun a => (u a).1 := funext fun x => congrArg Prod.fst (he x)
  have ht : coins (refreshField k (ω,u)) k = fun a => (u a).2 := funext fun x => congrArg Prod.snd (he x)
  rw [hw,ht]

theorem split_layer (hφ : 0 ≤ φ ∧ φ ≤ 1) (k : ℕ) {F : (Grid d → ℝ) → ℝ}
    (hf : Measurable F) (hb : ∀ y, (∀ x, 0 ≤ y x ∧ y x ≤ 1) → 0 ≤ F y ∧ F y ≤ 1) :
    (∫ ω, F (loads φ ω (k+1)) ∂source d) =
      ∫ ω, ∫ w, ∫ t, F (stage (scale_pos k) w (loads φ ω k) t)
        ∂tapes d (scale k) ∂iid uniform (Grid d) ∂source d := by
  have hm : Measurable (fun ω : Field d => F (loads φ ω (k+1))) := hf.comp (loads_measurable _ _)
  refine (refresh_integral (layerLaw d) k _ hm (bounded_integrable hm
    (fun ω => hb _ (loads_range hφ ω _)))).trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  let H := fun u : Grid d → Layer d k => F (loads φ (refreshField k (ω,u)) (k+1))
  have hh : Measurable H := hm.comp ((refreshField_law (layerLaw d) (Grid d) k).measurable.comp
    (measurable_const.prodMk measurable_id))
  refine (Layers.integrate uniform (tape (Fintype.card (cube d (scale k)))) H hh
    (bounded_integrable hh (fun u => hb _ (loads_range hφ _ _)))).trans ?_
  simp only [H,next_loads,Layers.join]

theorem loads_mean (hφ : 0 ≤ φ ∧ φ ≤ 1) (k : ℕ) (x : Grid d) :
    (∫ ω, loads φ ω k x ∂source d) = φ := by
  induction k with
  | zero => simp [loads]
  | succ k ih =>
    refine (split_layer hφ k (measurable_pi_apply x) (fun _ h => h x)).trans ?_
    simp_rw [fun ω w => stage_mean (scale_pos k) w (loads_range hφ ω k) x]
    simpa using ih

theorem loads_product_integrable (hφ : 0 ≤ φ ∧ φ ≤ 1) (k : ℕ) (x y : Grid d) :
    Integrable (fun ω => loads φ ω k x * loads φ ω k y) (source d) := by
  have hm (a : Grid d) := (measurable_pi_apply a).comp (loads_measurable (d:=d) φ k)
  exact bounded_integrable ((hm x).mul (hm y)) (fun ω => pair_range _ (loads_range hφ ω k) x y)

theorem loads_product (hφ : 0 ≤ φ ∧ φ ≤ 1) (k : ℕ) {x y : Grid d} (hxy : x ≠ y) :
    (∫ ω, loads φ ω (k+1) x * loads φ ω (k+1) y ∂source d) ≤
      ∫ ω, loads φ ω k x * loads φ ω k y ∂source d := by
  have hm : Measurable (fun f : Grid d → ℝ => f x * f y) := (measurable_pi_apply x).mul (measurable_pi_apply y)
  refine (split_layer hφ k hm (fun f h => pair_range f h x y)).trans_le ?_
  refine integral_mono_of_nonneg ?_ (loads_product_integrable hφ k x y) ?_
  · exact ae_of_all _ fun ω => integral_nonneg fun w => integral_nonneg fun t =>
      (pair_range _ (stage_range (scale_pos k) w (loads_range hφ ω k) t) x y).1
  · refine ae_of_all _ fun ω => ?_
    refine le_trans ?_ (show (∫ _ : Grid d → ℝ, loads φ ω k x * loads φ ω k y ∂iid uniform (Grid d))
      ≤ loads φ ω k x * loads φ ω k y by simp)
    refine integral_mono_of_nonneg ?_ (integrable_const _) (ae_of_all _ fun w =>
      stage_product (scale_pos k) w (loads_range hφ ω k) hxy)
    exact ae_of_all _ fun w => integral_nonneg fun t =>
      (pair_range _ (stage_range (scale_pos k) w (loads_range hφ ω k) t) x y).1

#print axioms next_loads
#print axioms split_layer
#print axioms loads_mean
#print axioms loads_product_integrable
#print axioms loads_product
end Paper1Tail.Pivotal
end
