import Pilot.Paper1Tail.QuartetSwitchKey
import Pilot.Paper1Tail.QuartetSwitchCertificate

/-! Measurable keys and signs, equivariance at every site, and certification
of the representative and its sign on all completions of the input. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity Paper1Full.RiskSummability
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
open Paper1Tail.Pivotal (scale)
open scoped Classical
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} {i : Fin d} {D : Finset (Grid d)} {h : H → Grid d} {t : H → ℝ}
  {x y z : Grid d} {ω : SwitchField d H}
set_option maxHeartbeats 1900000

theorem rewired_range (hm : ∀ j, h j ∈ box d m) (he : ω ∈ rewired D i m h t 0 y) :
    y ∈ box d (radius D m ω) := by
  rcases he with ⟨_,hn,k,hk⟩|⟨j,b,_,rfl⟩
  · have hb : nextMate D ω.1 k 0 - 0 ∈ box d (scale k) := mate_range _ _ _ _ _
    rw [hk,sub_zero] at hb
    rw [radius,readRadius,edge_stop D hn hk]
    exact box_mono (le_max_of_le_left (by unfold scale; omega)) hb
  · apply box_mono (le_max_right _ _)
    apply (box_mem _).mpr
    intro a
    have ha := (box_mem _).mp (vertex_bound (hm j) i b) a
    have hb := (box_mem _).mp (vertex_bound (hm j) i (across b)) a
    simp only [partner,Pi.add_apply,Pi.sub_apply,Pi.zero_apply]
    omega

theorem key_range (hm : ∀ j, h j ∈ box d m) (ω : SwitchField d H) :
    key D i m h t ω 0 ∈ box d (radius D m ω) := by
  rcases key_spec D i m h t ω 0 with he|he
  · rw [he,box_mem]
    simp
  · exact rewired_range hm he.1

theorem outgoing_shift (ω : SwitchField d H) (a x y : Grid d) :
    outgoing D i m h t ω (a+x) (a+y) ↔ outgoing D i m h t (translate a ω) x y := by
  simp only [outgoing,rewired_shift a,pointsTo,add_sub_add_left_eq_sub]

variable (hm : ∀ j, h j ∈ box d m) (h₀ : ∀ j, h j ≠ 0)
  (h₁ : ∀ j, h j ≠ unitVec i) (h₂ : ∀ j, h j ≠ -unitVec i)
include hm h₀ h₁ h₂

theorem key_shift (ω : SwitchField d H) (a x : Grid d) :
    key D i m h t ω (a+x) = a + key D i m h t (translate a ω) x := by
  rw [key_iff hm h₀ h₁ h₂,outgoing_shift,add_right_inj]
  rcases (key_iff hm h₀ h₁ h₂ (D:=D) (t:=t) (ω:=translate a ω) (x:=x)).mp rfl with he|he
  · exact Or.inl he
  · refine Or.inr ⟨he.1,?_⟩
    rintro ⟨z,hz⟩
    apply he.2
    exact ⟨z-a,(outgoing_shift _ _ _ _).mp (by rwa [add_sub_cancel])⟩

theorem sign_shift (ω : SwitchField d H) (a x : Grid d) :
    sign D i m h t ω (a+x) = sign D i m h t (translate a ω) x := by
  simp only [sign,key_shift hm h₀ h₁ h₂ ω a,add_right_inj]

theorem key_congr {ω' : SwitchField d H}
    (he : ∀ y, ω ∈ rewired D i m h t x y ↔ ω' ∈ rewired D i m h t x y) :
    key D i m h t ω x = key D i m h t ω' x := by
  rw [key_iff hm h₀ h₁ h₂]
  simp only [outgoing,he]
  exact (key_iff hm h₀ h₁ h₂).mp rfl

variable [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]

theorem key_meas : Measurable (key D i m h t) := by
  apply measurable_pi_lambda
  intro x
  apply measurable_to_countable'
  intro y
  change MeasurableSet {ω | key D i m h t ω x = y}
  have hmeas (z : Grid d) : MeasurableSet {ω | outgoing D i m h t ω x z} :=
    (rewired_meas (D:=D) (i:=i) (m:=m) (h:=h) (t:=t) (x:=x) (y:=z)).inter (MeasurableSet.const _)
  have hn : MeasurableSet {ω | ∃ z, outgoing D i m h t ω x z} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion hmeas
  simp only [key_iff hm h₀ h₁ h₂,Set.setOf_or,Set.setOf_and]
  exact (hmeas y).union ((MeasurableSet.const _).inter hn.compl)

theorem sign_meas : Measurable (sign D i m h t) := by
  apply measurable_pi_lambda
  intro x
  exact Measurable.ite (((measurable_pi_apply x).comp (key_meas hm h₀ h₁ h₂ (D:=D) (t:=t)))
    (measurableSet_singleton x)) measurable_const measurable_const

omit [MeasurableSingletonClass H] in
theorem key_certificate [Nonempty H] (hd : 0 < d) (hD : D ⊆ box d 1) (t : H → ℝ) :
    ∀ᵐ ω ∂switchLaw d H, key D i m h t ω 0 ∈ box d (radius D m ω) ∧
    ∀ ω', agree ω ω' 0 (radius D m ω) → radius D m ω = radius D m ω' ∧
      key D i m h t ω 0 = key D i m h t ω' 0 ∧ sign D i m h t ω 0 = sign D i m h t ω' 0 := by
  filter_upwards [radius_certificate hd hD i t hm] with ω ha
  refine ⟨key_range hm ω,fun ω' he => ?_⟩
  obtain ⟨hr,hk⟩ := ha ω' he
  have heq := key_congr hm h₀ h₁ h₂ hk
  exact ⟨hr,heq,by rw [sign,sign,heq]⟩

#print axioms rewired_range
#print axioms key_range
#print axioms outgoing_shift
#print axioms key_shift
#print axioms sign_shift
#print axioms key_congr
#print axioms key_meas
#print axioms sign_meas
#print axioms key_certificate
end Paper1Tail.QuartetSwitch
end
