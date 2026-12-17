import Pilot.Paper2Full.ShotProduct
import Pilot.Paper2Full.TargetKernel

/-! First and mixed second moments for the conditional intensity of a cluster process. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 1200000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {Z : Ω → Measure (Space d)} {b ρ T : ℝ} {k : Space d → ℝ}

def field (Z : Ω → Measure (Space d)) (k : Space d → ℝ) (x : Space d) :=
  shot Z (fun u => k (x-u))

theorem kernel_shift (hs : Continuous k) (hc : HasCompactSupport k) (x : Space d) :
    Continuous (fun u => k (x-u)) ∧ HasCompactSupport (fun u => k (x-u)) := by
  refine ⟨hs.comp (continuous_const.sub continuous_id),?_⟩
  obtain ⟨D,hD,h⟩ := exists_compact_iff_hasCompactSupport.2 hc
  refine exists_compact_iff_hasCompactSupport.1 ⟨(fun u => x-u) '' D,
    hD.image (continuous_const.sub continuous_id),?_⟩
  intro u hu
  exact h (x-u) (fun hx => hu ⟨x-u,hx,sub_sub_cancel x u⟩)

theorem kernel_pair (hs : Continuous k) (hc : HasCompactSupport k) (x y : Space d) :
    Integrable (fun u => k (x-u) * k (y-u)) ∧
    (∫ u, k (x-u) * k (y-u)) = targetKernel k (x-y) := by
  obtain ⟨hx,hm⟩ := kernel_shift hs hc x
  refine ⟨(hx.mul (kernel_shift hs hc y).1).integrable_of_hasCompactSupport (hm.mul_right),?_⟩
  unfold targetKernel
  rw [← integral_sub_left_eq_self (fun u => k u * k (u-(x-y))) volume x]
  simp only [show ∀ u, x-u-(x-y) = y-u from fun u => by abel]

theorem field_mean (h : IsPair P Z b (fun _ => 1)) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hm : (∫ u, k u) = 1) (x : Space d) :
    Integrable (field Z k x) P ∧ (∫ z, field Z k x z ∂P) = b := by
  obtain ⟨hx,hd⟩ := kernel_shift hs hc x
  have ha := shot_mean h hx.measurable (hx.integrable_of_hasCompactSupport hd) (fun u => hn (x-u))
  rw [integral_sub_left_eq_self k volume x,hm,one_mul] at ha
  exact ha

theorem field_pair (h : IsPair P Z b (fun _ => 1)) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hm : (∫ u, k u) = 1) (x y : Space d) :
    Integrable (fun z => field Z k x z * field Z k y z) P ∧
    (∫ z, field Z k x z * field Z k y z ∂P) = b^2 + targetKernel k (x-y) * b := by
  obtain ⟨hx,hd⟩ := kernel_shift hs hc x
  obtain ⟨hy,he⟩ := kernel_shift hs hc y
  obtain ⟨hi,hp⟩ := kernel_pair hs hc x y
  have ha := shot_pair h hx.measurable hy.measurable (hx.integrable_of_hasCompactSupport hd)
    (hy.integrable_of_hasCompactSupport he) (fun u => hn (x-u)) (fun u => hn (y-u)) hi
  rw [integral_sub_left_eq_self k volume x,integral_sub_left_eq_self k volume y,hp,hm,
    one_mul,one_mul] at ha
  exact ha

variable [IsProbabilityMeasure P]

theorem affine_pair {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : Integrable (fun z => X z * Y z) P) (h1 : (∫ z, X z ∂P) = b)
    (h2 : (∫ z, Y z ∂P) = b) {w : ℝ} (h3 : (∫ z, X z * Y z ∂P) = b^2 + w*b) (ρ T : ℝ) :
    Integrable (fun z => (ρ-b*T+T*X z)*(ρ-b*T+T*Y z)) P ∧
      (∫ z, (ρ-b*T+T*X z)*(ρ-b*T+T*Y z) ∂P) = ρ^2 + b*T^2*w := by
  let a := ρ-b*T
  have he : (fun z => (ρ-b*T+T*X z)*(ρ-b*T+T*Y z)) =
      (fun z => a^2 + (a*T) * (X z + Y z) + T^2 * (X z * Y z)) := by
    funext z
    dsimp [a]
    ring
  have hA : Integrable (fun z => a^2 + (a*T) * (X z + Y z)) P :=
    (integrable_const _).add ((hX.add hY).const_mul _)
  rw [he]
  refine ⟨hA.add (hXY.const_mul _),?_⟩
  have hB : Integrable (fun z => a*T*(X z + Y z)) P := (hX.add hY).const_mul _
  rw [integral_add hA (hXY.const_mul _), integral_add (integrable_const _) hB,
    integral_const_mul, integral_const_mul, integral_add hX hY,h1,h2,h3,integral_const]
  simp [a]
  ring

theorem intensity_pair (h : IsPair P Z b (fun _ => 1)) (hs : Continuous k)
    (hc : HasCompactSupport k) (hn : ∀ u, 0 ≤ k u) (hm : (∫ u, k u) = 1)
    (x y : Space d) (ρ T : ℝ) :
    Integrable (fun z => (ρ-b*T+T*field Z k x z)*(ρ-b*T+T*field Z k y z)) P ∧
      (∫ z, (ρ-b*T+T*field Z k x z)*(ρ-b*T+T*field Z k y z) ∂P) =
        ρ^2 + b*T^2*targetKernel k (x-y) := by
  obtain ⟨hi,h1⟩ := field_mean h hs hc hn hm x
  obtain ⟨hj,h2⟩ := field_mean h hs hc hn hm y
  obtain ⟨hij,h3⟩ := field_pair h hs hc hn hm x y
  exact affine_pair hi hj hij h1 h2 h3 ρ T

#print axioms field
#print axioms kernel_shift
#print axioms kernel_pair
#print axioms field_mean
#print axioms field_pair
#print axioms affine_pair
#print axioms intensity_pair
end Paper2.Rare
end
