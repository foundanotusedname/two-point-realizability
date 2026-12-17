import Pilot.Paper1Full.AnchorDensity

/-!
Paper 1, Section 3. The event that a torus site is used as an anchor is
precisely the pullback of the infinite-grid event under periodic extension.
Only labels in the difference set of the candidate cube enter the event.
-/
open MeasureTheory Finset ProbabilityTheory
open Paper1Full.Resampling Paper1Full.AnchorDensity
noncomputable section
namespace Paper1Full.TorusAnchors
set_option maxHeartbeats 650000
variable {d l : ℕ} {n : ℕ → ℕ}

def pick (hl : 0 < l) (n : ℕ → ℕ) (w : Torus d n → ℝ) (i : Torus d n) : cube d l :=
  displacement d hl (fun u => w (i - modMap n u.val))

theorem pick_meas (hl : 0 < l) (n : ℕ → ℕ) (i : Torus d n) :
    Measurable (fun w => pick hl n w i) := by
  have hf : Measurable (displacement d hl) := (Classical.choose_spec (displacement_exists d hl)).1
  exact hf.comp (measurable_pi_lambda _ (fun u => measurable_pi_apply (i - modMap n u.val)))

theorem cube_box (u : cube d l) : u.val ∈ box d (2*l) := by
  apply (box_mem _).mpr
  intro i
  have h := (cube_mem _ _).mp u.property i
  omega

theorem e_injective (hn : ∀ i, 4*(2*l) < n i) :
    Function.Injective (fun u : cube d l => modMap n u.val) := by
  intro u v h
  exact Subtype.ext (mod_inj n (r:=l) (fun i => by specialize hn i; omega)
    (cube_box u) (cube_box v) h)

theorem grid_local (hl : 0 < l) (w w' : Grid d → ℝ)
    (h : ∀ i ∈ box d (2*l), w i = w' i) : w ∈ used hl 0 ↔ w' ∈ used hl 0 := by
  have he (x : Grid d) (hx : x ∈ cube d l) : anchor hl x w = anchor hl x w' := by
    apply anchor_local
    intro u hu
    apply h
    apply (box_mem _).mpr
    intro i
    have ha := (cube_mem _ _).mp hx i
    have hb := (cube_mem _ _).mp hu i
    rw [Pi.sub_apply]
    omega
  constructor
  · rintro ⟨x,hx⟩
    have hc := displacement_mem hl x w
    rw [hx,sub_zero] at hc
    exact ⟨x,(he x hc).symm.trans hx⟩
  · rintro ⟨x,hx⟩
    have hc := displacement_mem hl x w'
    rw [hx,sub_zero] at hc
    exact ⟨x,(he x hc).trans hx⟩

theorem local_probability {I K : Type} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (S : Finset I) (f : I → K) (hf : Set.InjOn f (S : Set I)) (E : Set (I → ℝ))
    (hm : MeasurableSet E) (hl : ∀ w w' : I → ℝ, (∀ i ∈ S, w i = w' i) → (w ∈ E ↔ w' ∈ E)) :
    (iid μ K).real ((fun w : K → ℝ => w ∘ f) ⁻¹' E) = (iid μ I).real E := by
  classical
  let fill := fun (w : S → ℝ) (i : I) => if h : i ∈ S then w ⟨i,h⟩ else 0
  have hfill : Measurable fill := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ S
    · simpa only [fill,dif_pos h] using (measurable_pi_apply (X := fun _ : S => ℝ) ⟨i,h⟩)
    · simp only [fill,dif_neg h]; exact measurable_const
  let B := fill ⁻¹' E
  have hB : MeasurableSet B := hfill hm
  have ho (w : I → ℝ) : (fun i : S => w i.val) ∈ B ↔ w ∈ E :=
    hl (fill (fun i => w i.val)) w (fun i hi => by simp [fill,hi])
  let g := fun w : K → ℝ => fun i : S => w (f i.val)
  let k := fun w : I → ℝ => fun i : S => w i.val
  have hg : MeasurePreserving g (iid μ K) (Measure.pi (fun _ : S => μ)) :=
    ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (f i.val)),
      finite_law μ (fun i : S => f i.val) (fun i j hij => Subtype.ext (hf i.2 j.2 hij))⟩
  have hk : MeasurePreserving k (iid μ I) (Measure.pi (fun _ : S => μ)) :=
    ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply i.val),
      finite_law μ (fun i : S => i.val) Subtype.val_injective⟩
  have he : (fun w : K → ℝ => w ∘ f) ⁻¹' E = g ⁻¹' B := Set.ext (fun w => (ho (w ∘ f)).symm)
  have he' : k ⁻¹' B = E := Set.ext ho
  rw [he,hg.measureReal_preimage hB.nullMeasurableSet,← hk.measureReal_preimage hB.nullMeasurableSet,he']

def liftAt (z : Torus d n) (x : Grid d) := z + modMap n x

theorem pick_lift (hl : 0 < l) (z : Torus d n) (w : Torus d n → ℝ) (x : Grid d) :
    pick hl n w (liftAt z x) = displacement d hl (fun u => (w ∘ liftAt z) (x-u.val)) := by
  simp only [pick,liftAt,Function.comp_apply,map_sub,add_sub_assoc]

variable [∀ i : Fin d, NeZero (n i)]

def event (hl : 0 < l) (z : Torus d n) :=
  {w : Torus d n → ℝ | z ∈ univ.image (fun i => i - modMap n (pick hl n w i).val)}

theorem event_eq (hl : 0 < l) (z : Torus d n) :
    event hl z = (fun w : Torus d n → ℝ => w ∘ liftAt z) ⁻¹' used hl 0 := by
  ext w
  constructor
  · intro hw
    obtain ⟨i,_,hi⟩ := mem_image.mp hw
    let x := (pick hl n w i).val
    have he : liftAt z x = i := (sub_eq_iff_eq_add.mp hi).symm
    refine ⟨x,?_⟩
    unfold anchor
    rw [← pick_lift, he]
    exact sub_self _
  · rintro ⟨x,hx⟩
    refine mem_image.mpr ⟨liftAt z x,mem_univ _,?_⟩
    rw [pick_lift]
    have he := sub_eq_zero.mp hx
    unfold liftAt
    exact (sub_eq_iff_eq_add.mpr (congrArg (fun y => z + modMap n y) he))

theorem used_measurable (hl : 0 < l) (z : Torus d n) :
    MeasurableSet {w : Torus d n → ℝ | z ∈ univ.image (fun i => i - modMap n (pick hl n w i).val)} := by
  change MeasurableSet (event hl z)
  rw [event_eq]
  exact (measurable_pi_lambda _ (fun i => measurable_pi_apply (liftAt z i))) (used_meas hl 0)

theorem used_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (hl : 0 < l)
    (hn : ∀ i, 4*(2*l) < n i) (z : Torus d n) :
    (iid μ (Torus d n)).real (event hl z) = (iid μ (Grid d)).real (used hl 0) := by
  rw [event_eq]
  refine local_probability μ (box d (2*l)) (liftAt z) ?_ _ (used_meas _ _) (grid_local hl)
  intro x hx y hy h
  exact mod_inj n (r:=l) (fun i => by specialize hn i; omega) hx hy (add_left_cancel h)

theorem used_bound (hl : 0 < l) (hn : ∀ i, 4*(2*l) < n i) (z : Torus d n) :
    (iid uniformMark (Torus d n)).real
      {w | z ∈ univ.image (fun i => i - modMap n (pick hl n w i).val)} ≤ (4:ℝ)^d / (l:ℝ)^d :=
  (used_probability uniformMark hl hn z).le.trans (uniform_marks hl (0 : Grid d))

#print axioms pick_meas
#print axioms cube_box
#print axioms e_injective
#print axioms grid_local
#print axioms local_probability
#print axioms pick_lift
#print axioms event_eq
#print axioms used_measurable
#print axioms used_probability
#print axioms used_bound

end Paper1Full.TorusAnchors
end
