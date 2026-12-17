import Pilot.Paper1Full.CellTransport

/-! Combining the mark and the independent rounding variable in one iid label. -/
open MeasureTheory Finset Paper1Phase.FluxReal
open Paper1Full.Resampling Paper1Full.CellTransport Paper1Full.CellVariance
noncomputable section
namespace Paper1Full.TorusEstimate
local instance : IsProbabilityMeasure uniform := uniform_prob
variable {I D : Type} [Fintype I]

theorem iid_finite (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iid ν I = Measure.pi (fun _ : I => ν) := by
  simpa using finite_law ν (id : I → I) Function.injective_id

theorem split_labels (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (F : (I → ℝ × ℝ) → ℝ) (hF : Measurable F) (hi : Integrable F (iid (ν.prod uniform) I)) :
    (∫ x, F x ∂iid (ν.prod uniform) I) =
      ∫ w, ∫ u, F (fun i => (w i,u i)) ∂iid uniform I ∂iid ν I := by
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ I
  have hp : MeasurePreserving E (iid (ν.prod uniform) I) ((iid ν I).prod (iid uniform I)) := by
    have h : iid (ν.prod uniform) I = Measure.pi (fun _ : I => ν.prod uniform) := by
      simpa using finite_law (ν.prod uniform) (id : I → I) Function.injective_id
    rw [h,iid_finite ν,iid_finite uniform]
    exact measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => ν) (fun _ => uniform)
  have hs : MeasurePreserving E.symm ((iid ν I).prod (iid uniform I)) (iid (ν.prod uniform) I) := hp.symm
  have hI : Integrable (fun x => F (E.symm x)) ((iid ν I).prod (iid uniform I)) :=
    (hs.integrable_comp hF.aestronglyMeasurable).mpr hi
  have he := integral_map (μ := (iid ν I).prod (iid uniform I)) hs.measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [hs.map_eq] at he
  exact he.trans (integral_prod _ hI)

theorem raw_eq (b : Bool) : (Resampling.bit b : ℝ) = CellRound.val b := by
  cases b <;> norm_num [Resampling.bit,CellRound.val]

variable {d r : ℕ} [Fintype D] [DecidableEq D]

theorem upper (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ → ℕ) (hn : ∀ i, 4*r < n i) [∀ i : Fin d, NeZero (n i)]
    (F : (box d r → ℝ × ℝ) → Bool) (hF : Measurable F)
    (e : D → Torus d n) (he : Function.Injective e) (p : (Torus d n → ℝ) → Torus d n → D)
    (hm : ∀ z, MeasurableSet {w | z ∈ univ.image (root e (p w))})
    (b : ℝ) (hb : ∀ z, (iid ν (Torus d n)).real {w | z ∈ univ.image (root e (p w))} ≤ b)
    {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1)
    (hsite : ∀ (w u : Torus d n → ℝ) i, F (fun j => (w (torusWindow n i j),u (torusWindow n i j))) =
      draw φ e (p w) i (u (root e (p w) i))) :
    density (ν.prod uniform) F = φ ∧ susceptibility (ν.prod uniform) (center F φ) ≤ b/4 := by
  let V := ∏ i ∈ range d, (n i:ℝ)
  let Z := fun (ω : Torus d n → ℝ × ℝ) => ∑ i, Resampling.bit (F (fun j => ω (torusWindow n i j)))
  have hcard : (Fintype.card (Torus d n) : ℝ) = V := by
    simp only [Torus,Fintype.card_pi,ZMod.card,Nat.cast_prod]
    exact Fin.prod_univ_eq_prod_range (fun i => (n i:ℝ)) d
  have hV : 0 < V := by rw [← hcard]; positivity
  have hZ : Measurable (fun ω => (Z ω : ℝ)) := by
    simp only [Z,Int.cast_sum]
    exact Finset.measurable_sum _ fun i _ => (raw_meas F hF).comp
      (measurable_pi_lambda _ (fun j => measurable_pi_apply (torusWindow n i j)))
  have hpoint (w u : Torus d n → ℝ) :
      (Z (fun i => (w i,u i)) : ℝ) = ∑ i, CellRound.val (draw φ e (p w) i (u (root e (p w) i))) := by
    simp only [Z,Int.cast_sum,hsite,raw_eq]
  obtain ⟨hi,hii,hm1,hv⟩ := torus_moments (ν.prod uniform) F hF n hn
  change Integrable (fun ω => (Z ω:ℝ)) (iid (ν.prod uniform) (Torus d n)) at hi
  change (∫ ω, (Z ω:ℝ) ∂iid (ν.prod uniform) (Torus d n)) = density (ν.prod uniform) F * V at hm1
  have hmean : density (ν.prod uniform) F = φ := by
    apply mul_right_cancel₀ hV.ne'
    rw [← hm1,split_labels ν _ hZ hi]
    have hx (w : Torus d n → ℝ) : (∫ u, (Z (fun i => (w i,u i)) : ℝ) ∂iid uniform (Torus d n)) = φ*V := by
      simp_rw [hpoint]
      have hm' (i) : Measurable (fun x => CellRound.val (draw φ e (p w) i x)) :=
        (measurable_of_finite CellRound.val).comp (draw_meas _ _ _ _)
      have hj (i) : Integrable (fun u => CellRound.val (draw φ e (p w) i (u (root e (p w) i))))
          (iid uniform (Torus d n)) := by
        have hh : MeasurePreserving (fun u => u (root e (p w) i)) (iid uniform (Torus d n)) uniform :=
          ⟨measurable_pi_apply _,eval_law _ _⟩
        exact (hh.integrable_comp (hm' i).aestronglyMeasurable).mpr (draw_int _ _ _ _)
      rw [integral_finset_sum _ (fun i _ => hj i)]
      calc
        _ = ∑ _i : Torus d n, φ := sum_congr rfl fun i _ =>
          (coordinate_integral uniform _ (hm' i) (root e (p w) i)).trans (draw_expectation h0 h1 _ _ _)
        _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,hcard,mul_comm]
    simp_rw [hx]
    simp
  refine ⟨hmean,?_⟩
  rw [hmean] at hii hv
  have hZ2 : Measurable (fun ω => ((Z ω:ℝ)-φ*V)^2) := (hZ.sub measurable_const).pow_const _
  change (∫ ω, ((Z ω:ℝ) - φ*V)^2 ∂iid (ν.prod uniform) (Torus d n)) = V * susceptibility (ν.prod uniform) (center F φ) at hv
  apply le_of_mul_le_mul_left _ hV
  rw [← hv,split_labels ν _ hZ2 hii]
  have hx (w u : Torus d n → ℝ) : ((Z (fun i => (w i,u i)):ℝ)-φ*V)^2 =
      (∑ i, fluct φ e (p w) i (u (root e (p w) i)))^2 := by
    simp only [hpoint,fluct,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hcard,mul_comm φ V]
  simp_rw [hx]
  exact (random_partition_bound (iid ν (Torus d n)) e he p hm b hb h0 h1).trans
    (by rw [hcard,mul_div_assoc])

#print axioms iid_finite
#print axioms split_labels
#print axioms raw_eq
#print axioms upper
end Paper1Full.TorusEstimate
end
