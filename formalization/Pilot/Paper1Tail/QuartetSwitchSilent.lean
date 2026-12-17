import Pilot.Paper1Tail.QuartetSwitchOpen

/-! A silent switch leaves the original matching unchanged for every input.
No switch can change the value at zero when the displacement list omits zero. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ} {H : Type}
set_option maxHeartbeats 1800000

theorem rewired_silent (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d)
    (x y : Grid d) : rewired D i m h (fun _ => 0) x y =
      edge D x y ×ˢ (Set.univ : Set ((Grid d → ℝ) × (Grid d → H) × (Grid d → ℝ))) := by
  have ht (j : H) (b : Corner) : touch D i m h (fun _ => 0) x j b = ∅ := by
    ext ω
    apply iff_false_intro
    intro a
    exact not_lt_of_ge a.2.2.2.1 a.2.2.2.2
  ext ω
  simp [rewired,involved,changed,ht]

variable [Fintype H] [Nonempty H] [MeasurableSpace H]

theorem kernel_zero_switch (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d)
    (C : Grid d → ℝ) : kernel D i m h (fun _ => 0) C = C := by
  funext u
  rw [kernel,rewired_silent,switchLaw,measureReal_prod_prod,measureReal_univ_eq_one,mul_one,
    sub_self,zero_div,add_zero]

theorem kernel_origin (D : Finset (Grid d)) (i : Fin d) (m : ℕ) {h : H → Grid d}
    (t : H → ℝ) (C : Grid d → ℝ) (h₀ : ∀ j, h j ≠ 0) : kernel D i m h t C 0 = C 0 := by
  have he : rewired D i m h t 0 0 = ∅ := by
    ext ω
    exact iff_false_intro (rewired_irrefl h₀)
  simp [kernel,he,edge]

theorem axis_list {i j : Fin d} (hij : i ≠ j) :
    (∀ _ : Unit, unitVec j ∈ box d 1) ∧ (∀ _ : Unit, unitVec j ≠ 0) ∧
    (∀ _ : Unit, unitVec j ≠ unitVec i) ∧ (∀ _ : Unit, unitVec j ≠ -unitVec i) := by
  refine ⟨fun _ => (box_mem _).mpr ?_,fun _ => unit_ne j,?_,?_⟩
  · intro k
    by_cases e : k = j <;> norm_num [unitVec,e]
  · intro _ h
    have := congrFun h i
    simp [unitVec,hij] at this
  · intro _ h
    have := congrFun h i
    simp [unitVec,hij] at this

#print axioms rewired_silent
#print axioms kernel_zero_switch
#print axioms kernel_origin
#print axioms axis_list
end Paper1Tail.QuartetSwitch
end
