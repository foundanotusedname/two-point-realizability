import Pilot.Paper1Boxes.Representatives
import Pilot.Paper1Boxes.Filling

/-! A uniform fixed-count component moves every legal law into the
relative interior while preserving each one-site marginal exactly. -/
open Paper1.Boxes Finset
noncomputable section
namespace Paper1.Closure
variable {d n k : ℕ} {φ t : ℝ} {S : Type} [Fintype S] [DecidableEq S]

def mix (t : ℝ) (a b : Finset S → ℝ) := (1-t) • a + t • b

omit [DecidableEq S] in
theorem mix_avg (a b g : Finset S → ℝ) (t : ℝ) :
    avg (mix t a b) g = (1-t) * avg a g + t * avg b g := by
  simp [avg,mix,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem mix_positive {a b : Finset S → ℝ} (ha : Legal k φ a) (hb : Legal k φ b)
    (hb' : ∀ X : Finset S, X.card = k → 0 < b X) (ht : 0 < t) (ht' : t ≤ 1) :
    Legal k φ (mix t a b) ∧ ∀ X : Finset S, X.card = k → 0 < mix t a b X := by
  have ht0 := sub_nonneg.mpr ht'
  refine ⟨⟨fun X => add_nonneg (mul_nonneg ht0 (ha.1 X)) (mul_nonneg ht.le (hb.1 X)),
    fun X h => ?_,?_,fun i => ?_⟩,fun X h => ?_⟩
  · simp [mix,ha.2.1 X h,hb.2.1 X h]
  · rw [mix_avg,ha.2.2.1,hb.2.2.1]
    ring
  · rw [mix_avg,ha.2.2.2 i,hb.2.2.2 i]
    ring
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht0 (ha.1 X)) (mul_pos ht (hb' X h))

theorem box_uniform (hk : 2 ≤ k) (hs : k+2 ≤ n^d) :
    Legal k ((k:ℝ)/(n:ℝ)^d) (uniform k : Finset (Site d n) → ℝ) := by
  have hc : Fintype.card (Site d n) = n^d := by simp [Site,Fintype.card_fun]
  simpa only [hc,Nat.cast_pow] using uniform_legal (S:=Site d n) (k:=k) (by omega) (by omega)

theorem mix_interior (hk : 2 ≤ k) (hs : k+2 ≤ n^d) {a : Finset (Site d n) → ℝ}
    (ha : Legal k ((k:ℝ)/(n:ℝ)^d) a) (ht : 0 < t) (ht' : t ≤ 1) :
    let φ := (k:ℝ)/(n:ℝ)^d
    let M := boxMap d n φ (representative d n)
    M (mix t a (uniform k)) ∈ intrinsicInterior ℝ (M '' {p | Legal k φ p}) := by
  intro φ M
  have hc : Fintype.card (Site d n) = n^d := by simp [Site,Fintype.card_fun]
  obtain ⟨h,h'⟩ := mix_positive ha (box_uniform hk hs) (uniform_positive (by omega)) ht ht'
  exact (box_interior hk hs (representative d n) _).mpr ⟨_,h,h',rfl⟩

theorem coefficient_mix (φ : ℝ) (a b : Finset (Site d n) → ℝ) (t : ℝ) (z : Disp d) :
    let M := boxMap d n φ (representative d n)
    let f := fun c => coeff (representative d n) (M c) z
    f (mix t a b) - f a = t * (f b - f a) := by
  intro M f
  unfold f mix
  rw [map_add,map_smul,map_smul]
  unfold coeff
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms mix
#print axioms mix_avg
#print axioms mix_positive
#print axioms box_uniform
#print axioms mix_interior
#print axioms coefficient_mix
end Paper1.Closure
end
