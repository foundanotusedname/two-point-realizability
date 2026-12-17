import Pilot.Paper1Closure.CountMoments
import Pilot.Paper1Closure.BinaryBox

/-! Number of boundary edges for the two oriented directions from a finite set. -/
open Paper1.Boxes Paper1Full.Resampling Finset Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d n : ℕ}

def overlap (A : Finset (Grid d)) (z : Grid d) : ℝ :=
  ∑ x ∈ A, if x+z ∈ A then (1:ℝ) else 0

theorem sum_out (u v : Grid d) (A : Finset (Grid d)) (f : Edge d → ℝ) :
    (∑ e ∈ edges u v A, if e.1 ∈ A then f e else 0) =
      ∑ x ∈ A, (f (x,true) + f (x,false)) := by
  have he (e : Edge d) : (if e.1 ∈ A then f e else 0) =
      ∑ x ∈ A, if e.1 = x then f e else 0 := by rw [sum_ite_eq]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have h := incidence_sum (S:=edges u v A) f x (fun _ => 0)
    (fun b => by simpa only [sub_zero] using (incident (u:=u) (v:=v) A hx b).1)
  simpa only [add_zero,sub_zero] using h

theorem sum_in (u v : Grid d) (A : Finset (Grid d)) :
    (∑ e ∈ edges u v A, if target u v e ∈ A then (1:ℝ) else 0) = 2 * A.card := by
  have he (e : Edge d) : (if target u v e ∈ A then (1:ℝ) else 0) =
      ∑ x ∈ A, if target u v e = x then (1:ℝ) else 0 := by rw [sum_ite_eq]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ A, (1+1:ℝ) := by
      refine sum_congr rfl fun x hx => ?_
      exact incidence_sum (S:=edges u v A) (fun _ => 1) x (direction u v)
        (fun b => (incident A hx b).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

theorem boundary_overlap (u v : Grid d) (A : Finset (Grid d)) :
    (boundarySize u v A:ℝ) = 4 * A.card - 2 * (overlap A u + overlap A v) := by
  have he (e : Edge d) : weight u v A e * weight u v A e =
      (if e.1 ∈ A then (1:ℝ) else 0) + (if target u v e ∈ A then (1:ℝ) else 0) -
      2 * (if e.1 ∈ A then (if target u v e ∈ A then (1:ℝ) else 0) else 0) := by
    rw [sign_off]
    unfold sign
    split_ifs <;> norm_num
  rw [← weight_self]
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_out u v A (fun _ => 1),sum_in,
    sum_out u v A (fun e => if target u v e ∈ A then (1:ℝ) else 0)]
  simp only [sum_const,nsmul_eq_mul,target,direction,if_true,Bool.false_eq_true,if_false,
    sum_add_distrib,overlap]
  ring

def boxSites (d n : ℕ) : Finset (Grid d) := (univ : Finset (Site d n)).image embed

theorem embed_injective : Function.Injective (embed (d:=d) (n:=n)) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  unfold embed at hi
  omega

theorem box_sites_card (d n : ℕ) : (boxSites d n).card = n^d := by
  rw [boxSites,card_image_of_injective _ embed_injective,card_univ]
  simp [Site,Fintype.card_fun]

theorem box_overlap (hn : 0 < n) (z : Grid d) :
    overlap (boxSites d n) z = (n:ℝ)^d * window n z := by
  have he (x : Site d n) : (if embed x+z ∈ boxSites d n then (1:ℝ) else 0) =
      ∑ y : Site d n, if diff x y = z then (1:ℝ) else 0 := by
    by_cases h : embed x+z ∈ boxSites d n
    · obtain ⟨y,_,hy⟩ := mem_image.mp h
      have h1 : diff x y = z := by
        change embed y - embed x = _
        rw [hy,add_sub_cancel_left]
      rw [if_pos h,sum_eq_single y]
      · rw [if_pos h1]
      · intro l _ hl
        refine if_neg (fun hl' => hl (embed_injective ?_))
        have h2 : embed l - embed x = z := hl'
        rw [hy,sub_eq_iff_eq_add.mp h2,add_comm]
      · simp
    · rw [if_neg h]
      symm
      apply sum_eq_zero
      intro y _
      refine if_neg fun hy => h (mem_image.mpr ⟨y,mem_univ _,?_⟩)
      change embed y - embed x = z at hy
      rw [sub_eq_iff_eq_add.mp hy,add_comm]
  rw [overlap,boxSites,sum_image embed_injective.injOn]
  change (∑ x : Site d n, if embed x + z ∈ boxSites d n then (1:ℝ) else 0) = _
  simp_rw [he]
  rw [← Fintype.sum_prod_type (fun p : Site d n × Site d n => if diff p.1 p.2 = z then (1:ℝ) else 0),
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact ordered_pair_card hn z

#print axioms overlap
#print axioms sum_out
#print axioms sum_in
#print axioms boundary_overlap
#print axioms boxSites
#print axioms embed_injective
#print axioms box_sites_card
#print axioms box_overlap
end Paper1.Closure.Flow
end
