import Pilot.Paper3Full.GhostOverlap

/-! Symmetry of the trilinear convolution integral, and an upper bound
on the overlap defect using only the squared norm of b*b. -/
open MeasureTheory Set Paper3.Ghost Paper3.GhostOverlap
open Paper3.BallSlice (E)
noncomputable section
namespace Paper3.ModelTriple
set_option maxHeartbeats 1100000
variable {d : ℕ} {a b c J : E d → ℝ} {A B C H : ℝ}

def mix (b c : E d → ℝ) (x : E d) := ∫ y, b y * c (x-y)
def tri (a b c : E d → ℝ) := ∫ x, a x * mix b c x

theorem mix_meas (hb : Good volume B b) (hc : Good volume C c) : Measurable (mix b c) := by
  have hm : StronglyMeasurable (Function.uncurry (fun x y => b y * c (x-y))) :=
    ((hb.meas.comp measurable_snd).mul (hc.meas.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  exact hm.integral_prod_right.measurable

theorem mix_nonneg (hb : Good volume B b) (hc : Good volume C c) (x : E d) : 0 ≤ mix b c x :=
  integral_nonneg fun _ => mul_nonneg (hb.box _).1 (hc.box _).1

theorem mix_int (hb : Good volume B b) (hc : Good volume C c) (x : E d) :
    Integrable (fun y => b y * c (x-y)) := by
  apply hb.int.mono' (hb.meas.mul (hc.meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  filter_upwards with y
  change ‖b y * c (x-y)‖ ≤ b y
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb.box _).1 (hc.box _).1)]
  exact mul_le_of_le_one_right (hb.box _).1 (hc.box _).2

theorem tri_int (ha : Good volume A a) (hb : Good volume B b) (hc : Good volume C c) :
    Integrable (fun x => a x * mix b c x) := by
  apply (ha.int.mul_const B).mono' (ha.meas.mul (mix_meas hb hc)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha.box _).1 (mix_nonneg hb hc _))]
  exact mul_le_mul_of_nonneg_left ((integral_mono (mix_int hb hc x) hb.int fun _ =>
    mul_le_of_le_one_right (hb.box _).1 (hc.box _).2).trans hb.mass) (ha.box _).1

theorem flip (a b c : E d → ℝ) : tri a b c = tri a c b := by
  apply integral_congr_ae
  filter_upwards with x
  change a x * (∫ y, b y * c (x-y)) = a x * (∫ y, c y * b (x-y))
  have hn : MeasurePreserving (fun z : E d => -z) volume volume :=
    (LinearIsometryEquiv.neg ℝ).measurePreserving
  letI : (volume : Measure (E d)).IsNegInvariant := ⟨hn.map_eq⟩
  rw [← integral_sub_left_eq_self (fun y => b y * c (x-y)) volume x]
  simp only [sub_sub_self,mul_comm]

theorem swap (ha : Good volume A a) (hb : Good volume B b) (hc : Good volume C c)
    (he : ∀ x, c (-x) = c x) : tri a b c = tri b a c := by
  have hi : Integrable (Function.uncurry (fun x y => a x * (b y * c (x-y)))) (volume.prod volume) := by
    apply (ha.int.mul_prod hb.int).mono'
      ((ha.meas.comp measurable_fst).mul ((hb.meas.comp measurable_snd).mul
        (hc.meas.comp (measurable_fst.sub measurable_snd)))).aestronglyMeasurable
    filter_upwards with z
    change ‖a z.1 * (b z.2 * c (z.1-z.2))‖ ≤ a z.1 * b z.2
    rw [Real.norm_eq_abs,← mul_assoc]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (ha.box _).1 (hb.box _).1) (hc.box _).1)]
    exact mul_le_of_le_one_right (mul_nonneg (ha.box _).1 (hb.box _).1) (hc.box _).2
  unfold tri mix
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  change a x * (b y * c (x-y)) = b y * (a x * c (y-x))
  rw [show c (x-y) = c (y-x) by rw [← he (y-x),neg_sub],mul_left_comm]

theorem sq_int (hb : Good volume B b) : Integrable (fun x => conv volume b x ^ 2) := by
  apply ((conv_integrable hb).mul_const B).mono' ((conv_meas hb).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_left (conv_box hb x).2 (conv_box hb x).1

/-- Replace each of the two factors in turn. The error is bounded by
integrating (b-J)(b*b) twice. No estimate of the norm of b-J is needed. -/
theorem defect (hb : Good volume B b) (hj : Good volume B J) (hle : J ≤ b)
    (heb : ∀ x, b (-x) = b x) (hej : ∀ x, J (-x) = J x)
    {k : ℝ} (hk : 0 ≤ k) (hg : ∀ x, b x - J x ≤ k * conv volume b x) :
    (∫ x, J x * conv volume b x) ≤ gain volume J + 2*k * ∫ x, conv volume b x ^ 2 := by
  have hd {c : E d → ℝ} (hc : Good volume B c) (hcb : c ≤ b) :
      tri b J c - tri J J c ≤ k * ∫ x, conv volume b x ^ 2 := by
    unfold tri
    rw [← integral_sub (tri_int hb hj hc) (tri_int hj hj hc),← integral_const_mul]
    refine integral_mono ((tri_int hb hj hc).sub (tri_int hj hj hc)) ((sq_int hb).const_mul k) ?_
    intro x
    change b x * mix J c x - J x * mix J c x ≤ k * conv volume b x ^ 2
    have hx : mix J c x ≤ conv volume b x :=
      integral_mono (mix_int hj hc x) (slice_int hb x) fun _ =>
        mul_le_mul (hle _) (hcb _) (hc.box _).1 (hb.box _).1
    rw [← sub_mul,sq,← mul_assoc]
    exact mul_le_mul (hg x) hx (mix_nonneg hj hc x) (mul_nonneg hk (conv_box hb x).1)
  have h1 := hd hb le_rfl
  have h2 := hd hj hle
  rw [← swap hj hb hb heb,flip J J b,swap hj hb hj hej] at h1
  change tri J b b ≤ tri J J J + 2*k * ∫ x, conv volume b x ^ 2
  linarith only [h1,h2]

#print axioms mix_meas
#print axioms mix_nonneg
#print axioms mix_int
#print axioms tri_int
#print axioms flip
#print axioms swap
#print axioms sq_int
#print axioms defect
end Paper3.ModelTriple
end
