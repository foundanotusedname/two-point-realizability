import Pilot.Paper1Tail.QuartetSwitchClasses

/-! Direction masses of the actual rewired random matching. The fixed
contributions of the reserved squares are added after taking these masses. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} [Fintype H] [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]
  {i : Fin d} {D : Finset (Grid d)} {h : H → Grid d} {t : H → ℝ}
set_option maxHeartbeats 1800000

theorem horizontal_mass (D : Finset (Grid d)) (hm : ∀ j, h j ∈ box d m) (x : Grid d)
    (h₀ : ∀ j, h j ≠ 0) (he : ∀ j, ¬sameDir (h j) (unitVec i))
    (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) :
    (switchLaw d H).real (newClass D i m h t x (unitVec i)) =
      (switchLaw d H).real (oldClass H D x (unitVec i)) - 4 * ∑ j, weight D i (4*(m+1)) h j * t j := by
  have hi : MeasurableSet (involved D i m h t x) := MeasurableSet.iUnion (changed_meas x)
  rw [horizontal_eq he,measureReal_diff old_horizontal hi,
    involved_mass hm x h₀ (fun j e => he j (Or.inl e)) (fun j e => he j (Or.inr e)) ht]

theorem transversal_mass (D : Finset (Grid d)) (hm : ∀ j, h j ∈ box d m) (x : Grid d) (j : H)
    (h₀ : h j ≠ 0) (he : ¬sameDir (h j) (unitVec i)) (hd : ∀ k, sameDir (h k) (h j) → k = j)
    (ht : t j ∈ Set.Icc (0:ℝ) 1) :
    (switchLaw d H).real (newClass D i m h t x (h j)) =
      (switchLaw d H).real (oldClass H D x (h j)) + 4 * (weight D i (4*(m+1)) h j * t j) := by
  have hd' : Disjoint (oldClass H D x (h j)) (changed D i m h t x j) :=
    (old_disjoint he).mono_right (Set.subset_iUnion _ j)
  rw [transversal_eq j he hd,measureReal_union hd' (changed_meas x j),
    changed_mass hm x j h₀ (fun e => he (Or.inl e)) (fun e => he (Or.inr e)) ht]

theorem old_mass (H : Type) [Fintype H] [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (D : Finset (Grid d)) (u : Grid d) (hu : u ≠ 0) :
    (switchLaw d H).real (oldClass H D 0 u) = 4 * baseRate D u := by
  have hn : u ≠ -u := by
    intro he
    apply hu
    ext k
    have hk := congrFun he k
    simp only [Pi.neg_apply,Pi.zero_apply] at hk ⊢
    omega
  have he : oldClass H D 0 u = (edge D 0 u ∪ edge D 0 (-u)) ×ˢ (Set.univ : Set ((Grid d → ℝ) × (Grid d → H) × (Grid d → ℝ))) := by
    ext ω
    simp only [oldClass,Set.mem_setOf_eq,Set.mem_prod,Set.mem_univ,and_true,Set.mem_union,sub_zero,sameDir]
    constructor
    · rintro ⟨y,hy,rfl|rfl⟩
      · exact Or.inl hy
      · exact Or.inr hy
    · exact fun ha => ha.elim (fun hb => ⟨_,hb,Or.inl rfl⟩) (fun hb => ⟨_,hb,Or.inr rfl⟩)
  have hd : Disjoint (edge D 0 u) (edge D 0 (-u)) :=
    Set.disjoint_left.mpr fun _ ha hb => hn (edge_unique D ha hb)
  have hb := baseRate_even D u
  rw [he,switchLaw,measureReal_prod_prod,measureReal_univ_eq_one,mul_one,measureReal_union hd (edge_meas D 0 _)]
  unfold baseRate at hb ⊢
  linarith

theorem open_rewiring (D : Finset (Grid d)) (hm : ∀ j, h j ∈ box d m)
    (h₀ : ∀ j, h j ≠ 0) (he : ∀ j, ¬sameDir (h j) (unitVec i))
    (hd : ∀ j k, sameDir (h k) (h j) → k = j)
    (r : Option H → ℝ) (hr : 0 ≤ r none) (p : stdSimplex ℝ (Option H))
    (hp₀ : p.val none = r none + 4 * baseRate D (unitVec i))
    (hp₁ : ∀ j, p.val (some j) = r (some j) + 4 * baseRate D (h j)) :
    ∃ U : Set (stdSimplex ℝ (Option H)), IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U,
      (∀ j, 0 < q.val j) ∧ ∃ t : H → ℝ, (∀ j, t j ∈ Set.Ioo (0:ℝ) 1) ∧
        q.val none = r none + (switchLaw d H).real (newClass D i m h t 0 (unitVec i)) ∧
        (∀ j, q.val (some j) = r (some j) + (switchLaw d H).real (newClass D i m h t 0 (h j))) ∧
        ∀ u, ¬sameDir u (unitVec i) → (∀ j, ¬sameDir (h j) u) →
          newClass D i m h t 0 u = oldClass H D 0 u := by
  have hp : 0 < p.val none := by rw [hp₀]; linarith [(unit_rates D i).1]
  obtain ⟨U,hU,hne,hu⟩ := switch_open p hp (weight D i (4*(m+1)) h)
    (fun j => weight_pos D i _ h j (h₀ j) (fun e => he j (Or.inl e)) (fun e => he j (Or.inr e)))
  refine ⟨U,hU,hne,fun q hq => ?_⟩
  obtain ⟨hq',t,ht,hq₀,hq₁⟩ := hu q hq
  have hc (j) := Set.Ioo_subset_Icc_self (ht j)
  refine ⟨hq',t,ht,?_,fun j => ?_,fun _ a b => outside_eq a b⟩
  · rw [horizontal_mass D hm 0 h₀ he hc,old_mass H D _ (unit_ne i),hq₀,hp₀]
    ring
  · rw [transversal_mass D hm 0 j (h₀ j) (he j) (hd j) (hc j),old_mass H D _ (h₀ j),hq₁,hp₁]
    ring

#print axioms horizontal_mass
#print axioms transversal_mass
#print axioms old_mass
#print axioms open_rewiring
end Paper1Tail.QuartetSwitch
end
