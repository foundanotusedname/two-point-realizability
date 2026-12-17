import Pilot.Paper1Tail.QuartetSwitchLocal
import Pilot.Paper1Tail.QuartetPartner

/-! On the product input law the additional local decision is bounded
by a deterministic radius. It preserves the entire original free set. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.RiskSummability Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} [Fintype H] [Nonempty H] [MeasurableSpace H]
  {i : Fin d} {D : Finset (Grid d)} {h : H → Grid d} {t : H → ℝ}
set_option maxHeartbeats 1800000

theorem forget_switch (d : ℕ) (H : Type) [Fintype H] [Nonempty H] [MeasurableSpace H] :
    MeasurePreserving Prod.fst (switchLaw d H) (law d) :=
  ⟨measurable_fst,by rw [switchLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩

theorem rewired_perfect (hd : 0 < d) (D : Finset (Grid d)) (t : H → ℝ)
    (hm : ∀ j, h j ∈ box d m) (h₀ : ∀ j, h j ≠ 0)
    (h₁ : ∀ j, h j ≠ unitVec i) (h₂ : ∀ j, h j ≠ -unitVec i) :
    ∀ᵐ ω ∂switchLaw d H, ∀ x, free D ω.1 x ↔ ∃! y, ω ∈ rewired D i m h t x y := by
  filter_upwards [(forget_switch d H).quasiMeasurePreserving.ae (perfect_off_tiles D hd)] with ω hω
  intro x
  constructor
  · intro ha
    obtain ⟨y,hy⟩ := (same_domain (ω:=ω) (D:=D) (x:=x) (i:=i) (m:=m) (h:=h) (t:=t)).mpr
      (((hω x).mp ha).exists)
    exact ⟨y,hy,fun _ hz => rewired_unique hm h₀ h₁ h₂ hz hy⟩
  · rintro ⟨y,hy,_⟩
    obtain ⟨_,he⟩ := same_domain.mp ⟨y,hy⟩
    exact edge_free D he

def radius (D : Finset (Grid d)) (m : ℕ) (ω : SwitchField d H) :=
  max (readRadius D ω.1) (6*(m+1)+8)

theorem radius_certificate (hd : 0 < d) (hD : D ⊆ box d 1) (i : Fin d) (t : H → ℝ)
    (hm : ∀ j, h j ∈ box d m) :
    ∀ᵐ ω ∂switchLaw d H, ∀ ω', agree ω ω' 0 (radius D m ω) →
      radius D m ω = radius D m ω' ∧ ∀ y, (ω ∈ rewired D i m h t 0 y ↔ ω' ∈ rewired D i m h t 0 y) := by
  filter_upwards [(forget_switch d H).quasiMeasurePreserving.ae (result_certificate D hd hD)] with ω hω
  intro ω' ha
  have hv : ∀ v ∈ box d (readRadius D ω.1), ω.1 v = ω'.1 v := by
    intro v hmem
    exact (ha v (by rw [sub_zero]; exact box_mono (le_max_left _ _) hmem)).1
  obtain ⟨hres,hr⟩ := hω ω'.1 hv
  refine ⟨congrArg (fun n => max n (6*(m+1)+8)) hr,fun y => ?_⟩
  apply rewired_local hD hm (fun v hv => ha v (box_mono (le_max_right _ _) hv))
  intro z
  rw [result_edge,result_edge,hres]

omit [Fintype H] [Nonempty H] in
theorem radius_measurable (D : Finset (Grid d)) (m : ℕ) :
    Measurable (radius (H:=H) D m) :=
  (measurable_of_countable (fun n : ℕ => max n (6*(m+1)+8))).comp
    ((readRadius_measurable D).comp measurable_fst)

theorem radius_tail (D : Finset (Grid d)) (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (switchLaw d H).real {ω | s < (radius D m ω : ℝ)} ≤ (45+6*((m:ℝ)+1))^d / (1+s)^d := by
  by_cases ha : (6:ℝ)*((m:ℝ)+1)+8 ≤ s
  · have he : {ω : SwitchField d H | s < (radius D m ω : ℝ)} =
        Prod.fst ⁻¹' {ω | s < (readRadius D ω : ℝ)} := by
      ext ω
      simp only [radius,Set.mem_setOf_eq,Set.mem_preimage,Nat.cast_max,Nat.cast_add,Nat.cast_mul,
        Nat.cast_one,Nat.cast_ofNat,lt_max_iff,not_lt_of_ge ha,or_false]
    have hm : MeasurableSet {ω | s < (readRadius D ω : ℝ)} := measurableSet_lt
      measurable_const ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (readRadius_measurable D))
    rw [he,(forget_switch d H).measureReal_preimage hm.nullMeasurableSet]
    apply (readRadius_tail D hs).trans
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity)
  · apply (measureReal_mono (Set.subset_univ _)).trans
    rw [measureReal_univ_eq_one,one_le_div (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

#print axioms radius_measurable
#print axioms radius_tail
#print axioms forget_switch
#print axioms rewired_perfect
#print axioms radius
#print axioms radius_certificate
end Paper1Tail.QuartetSwitch
end
