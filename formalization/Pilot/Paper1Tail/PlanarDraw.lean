import Pilot.Paper1Phase.FluxReal

/-! A single uniform mark selects an entry of a finite table. The weights
may be measurable functions of the preceding history. -/
open MeasureTheory Set Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} (d : I) (w : I → ℝ)

def drawList : List I → ℝ → I
  | [], _ => d
  | i :: l, u => if u < (l.map w).sum then drawList l u else i

theorem drawList_meas {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {p : Ω → I → ℝ} {u : Ω → ℝ} (hp : ∀ i, Measurable fun x => p x i)
    (hu : Measurable u) (l : List I) : Measurable fun x => drawList d (p x) l (u x) := by
  have hs (k : List I) : Measurable fun x => (k.map (p x)).sum := by
    induction k with
    | nil => exact measurable_const
    | cons i k ih => simpa only [List.map_cons,List.sum_cons] using (hp i).add ih
  induction l with
  | nil => exact measurable_const
  | cons i l ih => exact Measurable.ite (measurableSet_lt hu (hs l)) ih measurable_const

theorem drawList_mem (l : List I) {u : ℝ} (hu : 0 ≤ u) (ht : u < (l.map w).sum) :
    drawList d w l u ∈ l ∧ 0 < w (drawList d w l u) := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil] at ht; exact (not_lt.mpr hu ht).elim
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons] at ht
    rw [drawList]
    split
    next h => exact ⟨List.mem_cons_of_mem i (ih h).1,(ih h).2⟩
    next h => exact ⟨List.mem_cons_self,by linarith⟩

theorem join_intervals {a b c : ℝ} {F G : ℝ → ℝ} (ha : 0 ≤ a) (hb : a ≤ b)
    (h₁ : EqOn F G (Ico 0 a)) (h₂ : EqOn (fun _ => c) G (Ico a b))
    (hi : IntegrableOn F (Ico 0 a)) :
    IntegrableOn G (Ico 0 b) ∧ (∫ u in Ico 0 b, G u) = (b-a)*c + ∫ u in Ico 0 a, F u := by
  have hd : Disjoint (Ico 0 a) (Ico a b) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hy.1) hx.2
  have hj : IntegrableOn (fun _ => c) (Ico a b) :=
    integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
  have ia := hi.congr_fun h₁ measurableSet_Ico
  have ib := hj.congr_fun h₂ measurableSet_Ico
  rw [← Ico_union_Ico_eq_Ico ha hb]
  refine ⟨ia.union ib,?_⟩
  rw [setIntegral_union hd measurableSet_Ico ia ib,setIntegral_congr_fun measurableSet_Ico h₁.symm,
    setIntegral_congr_fun measurableSet_Ico h₂.symm,setIntegral_const,
    Real.volume_real_Ico_of_le hb,smul_eq_mul,add_comm]

theorem drawList_integral (l : List I) (hw : ∀ i ∈ l, 0 ≤ w i) (f : I → ℝ) :
    IntegrableOn (fun u => f (drawList d w l u)) (Ico 0 (l.map w).sum) ∧
    (∫ u in Ico 0 (l.map w).sum, f (drawList d w l u)) = (l.map fun i => w i * f i).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,he⟩ := ih (fun j hj => hw j (List.mem_cons_of_mem i hj))
    let s := (l.map w).sum
    have hs : 0 ≤ s := List.sum_nonneg (fun y hy => by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact hw j (List.mem_cons_of_mem i hj))
    have ht : s ≤ w i + s := le_add_of_nonneg_left (hw i List.mem_cons_self)
    have h := join_intervals (F:=fun u => f (drawList d w l u))
      (G:=fun u => f (drawList d w (i::l) u)) (c:=f i) hs ht
      (fun u hu => by change f (drawList d w l u) = f (drawList d w (i::l) u); rw [drawList,if_pos hu.2])
      (fun u hu => by change f i = f (drawList d w (i::l) u); rw [drawList,if_neg (not_lt.mpr hu.1)]) hi
    rw [add_sub_cancel_right] at h
    unfold s at h
    rw [he] at h
    simpa only [List.map_cons,List.sum_cons] using h

#print axioms join_intervals
#print axioms drawList_meas
#print axioms drawList_mem
#print axioms drawList_integral
end Paper1Tail.Planar
end
