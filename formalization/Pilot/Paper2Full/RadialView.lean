import Pilot.Paper2Full.WindowFill
import Pilot.Paper2Full.FiniteGNZ
import Pilot.Paper3Full.PoissonLocal

/-! Random finite configurations seen from a moving origin. No quotient by
permutations is needed because the resulting object is a counting measure. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1500000
variable {d : ℕ}

def fromOrigin (y : Space d) (x : Box (Space d)) : Measure (Space d) :=
  fill 0 (fun i => x.2 i - y)

theorem on_strata {D : Type} [MeasurableSpace D] {G : Box (Space d) → D}
    (h : ∀ n : ℕ, Measurable (fun x : Fin n → Space d => G ⟨n,x⟩)) : Measurable G := by
  rw [measurable_iff_comap_le]
  apply le_iInf
  intro n
  rw [← measurable_iff_le_map,measurable_iff_comap_le,MeasurableSpace.comap_comp]
  exact (h n).comap_le

theorem fromOrigin_measurable :
    Measurable (fun p : Space d × Box (Space d) => fromOrigin p.1 p.2) := by
  let key : Box (Space d) → ℕ := Sigma.fst
  have hk : Measurable key := on_strata (fun _ => measurable_const)
  let coord := fun (n : ℕ) (x : Box (Space d)) (i : Fin n) =>
    if h : i.val < x.1 then x.2 ⟨i.val,h⟩ else 0
  have hcoord (n : ℕ) (i : Fin n) : Measurable (fun x : Box (Space d) => coord n x i) := by
    apply on_strata
    intro k
    by_cases hi : i.val < k
    · simpa only [coord, dif_pos hi] using
        (measurable_pi_apply (⟨i.val,hi⟩ : Fin k) : Measurable (fun z : Fin k → Space d => z ⟨i.val,hi⟩))
    · simp only [coord,dif_neg hi]
      exact measurable_const
  let V (n : ℕ) (p : Space d × Box (Space d)) := fill 0 (fun i => coord n p.2 i - p.1)
  have hm (n : ℕ) : Measurable (V n) := (fill_meas 0 n).comp
    (measurable_pi_lambda _ fun i => ((hcoord n i).comp measurable_snd).sub measurable_fst)
  have hV (p : Space d × Box (Space d)) : V (key p.2) p = fromOrigin p.1 p.2 := by
    unfold V fromOrigin key
    apply congrArg (fill 0)
    funext i
    simp [coord,i.isLt]
  intro s hs
  have he : (fun p : Space d × Box (Space d) => fromOrigin p.1 p.2) ⁻¹' s =
      ⋃ n : ℕ, (fun p : Space d × Box (Space d) => key p.2) ⁻¹' {n} ∩ (V n ⁻¹' s) := by
    ext p
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · exact fun hp => ⟨_,rfl,by rw [hV]; exact hp⟩
    · rintro ⟨n,rfl,h⟩
      rw [hV] at h
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun n => ((hk.comp measurable_snd) (measurableSet_singleton n)).inter (hm n hs)

theorem fromOrigin_shift (v y : Space d) (x : Box (Space d)) :
    (fromOrigin y x).map (fun z => v+z) = fromOrigin (-v+y) x := by
  have hm : Measurable (fun z : Space d => v+z) := measurable_const.add measurable_id
  unfold fromOrigin fill
  rw [zero_add,zero_add]
  generalize (Finset.univ : Finset (Fin x.1)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,Measure.map_add _ _ hm,Measure.map_dirac hm,ih]
    have he : x.2 i - (-v+y) = v+(x.2 i-y) := by abel
    simp only [he]

#print axioms on_strata
#print axioms fromOrigin_measurable
#print axioms fromOrigin_shift
end Paper2.Selection
end
