import Pilot.Paper1Tail.QuartetSwitchIID
import Pilot.Paper1Tail.QuartetSwitchRates

/-! Identification of the unoriented mass with twice the oriented edge
probability. This is the factor entering minus eight times covariance. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} [Fintype H] [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]
  {i : Fin d} {D : Finset (Grid d)} {h : H → Grid d} {t : H → ℝ}
set_option maxHeartbeats 2100000

theorem rewired_even (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ) (z : Grid d) :
    (switchLaw d H).real (rewired D i m h t 0 (-z)) = (switchLaw d H).real (rewired D i m h t 0 z) := by
  have hs : MeasurePreserving (shift z) (iid (markLaw d H) (Grid d)) (iid (markLaw d H) (Grid d)) :=
    ⟨shift_meas z,injective_law (markLaw d H) (fun i => z+i) (fun _ _ he => add_left_cancel he)⟩
  have he : (unpack ∘ shift z) ⁻¹' rewired D i m h t 0 (-z) = unpack ⁻¹' rewired D i m h t 0 z := by
    ext w
    simp only [Set.mem_preimage,Function.comp_apply,unpack_shift,← rewired_shift,add_zero,add_neg_cancel]
    exact ⟨rewired_symm,rewired_symm⟩
  have hm (u) : MeasurableSet (rewired D i m h t 0 u) := rewired_meas
  rw [← ((unpack_law d H).comp hs).measureReal_preimage (hm (-z)).nullMeasurableSet,
    he,(unpack_law d H).measureReal_preimage (hm z).nullMeasurableSet]

theorem new_mass (D : Finset (Grid d)) (t : H → ℝ) (hm : ∀ j, h j ∈ box d m)
    (h₀ : ∀ j, h j ≠ 0) (h₁ : ∀ j, h j ≠ unitVec i) (h₂ : ∀ j, h j ≠ -unitVec i)
    (u : Grid d) (hu : u ≠ 0) :
    (switchLaw d H).real (newClass D i m h t 0 u) =
      2 * (switchLaw d H).real (rewired D i m h t 0 u) := by
  have hn : u ≠ -u := by
    intro he
    apply hu
    ext k
    have hk := congrFun he k
    simp only [Pi.neg_apply,Pi.zero_apply] at hk ⊢
    omega
  have he : newClass D i m h t 0 u = rewired D i m h t 0 u ∪ rewired D i m h t 0 (-u) := by
    ext ω
    simp only [newClass,Set.mem_setOf_eq,Set.mem_union,sub_zero,sameDir]
    constructor
    · rintro ⟨y,hy,e|e⟩
      · exact Or.inl (e ▸ hy)
      · exact Or.inr (e ▸ hy)
    · exact fun ha => ha.elim (fun hb => ⟨_,hb,Or.inl rfl⟩) (fun hb => ⟨_,hb,Or.inr rfl⟩)
  have hd : Disjoint (rewired D i m h t 0 u) (rewired D i m h t 0 (-u)) :=
    Set.disjoint_left.mpr fun _ ha hb => hn (rewired_unique hm h₀ h₁ h₂ ha hb)
  rw [he,measureReal_union hd rewired_meas,rewired_even,two_mul]

#print axioms rewired_even
#print axioms new_mass
end Paper1Tail.QuartetSwitch
end
