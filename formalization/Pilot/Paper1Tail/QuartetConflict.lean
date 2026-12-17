import Pilot.Paper1Tail.QuartetEligibility

/-! Two eligible requests sharing any site coincide on every site and
every prescribed role. This is deterministic, including interval endpoints. -/
open Finset Paper1Full.Resampling Paper1Tail.QuartetMesh
noncomputable section
namespace Paper1Tail.Request
variable {K d : ℕ} {s L : ℝ} {i j : ℕ}

theorem dyadic_step (hL : 0 < L) (h : i < j) : 2*(L*2^i) ≤ L*2^j := by
  rw [show 2*(L*2^i) = L*2^(i+1) by rw [pow_succ]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hL.le

theorem level_unique (hd : 0 < d) (hL : 0 < L) {c c' : Fin K} {t : ℝ}
    (h : t ∈ colour c (width d (L*2^i))) (h' : t ∈ colour c' (width d (L*2^j))) : i = j := by
  rcases lt_trichotomy i j with hl|he|hr
  · exact False.elim (separated_colours c c' (width_pos _ (by positivity)).le
      (width_pos _ (by positivity)).le (width_drop hd (by positivity) (dyadic_step hL hl)) h h')
  · exact he
  · exact False.elim (separated_colours c' c (width_pos _ (by positivity)).le
      (width_pos _ (by positivity)).le (width_drop hd (by positivity) (dyadic_step hL hr)) h' h)

theorem in_competition {x y z w : Grid d} (hs : 0 < s) (hx : ‖z-x‖ < 2*s)
    (hy : ‖z-y‖ < 2*s) (hw : ‖w-y‖ < 2*s) : w ∈ mesh x (6*s) := by
  rw [in_mesh _ _ (by positivity)]
  have h := norm_add_le (w-y) ((z-x)-(z-y))
  rw [show w-y+((z-x)-(z-y)) = w-x by abel] at h
  linarith [norm_sub_le (z-x) (z-y)]

theorem same_support (hd : 0 < d) (hL : 0 < L) {x y z : Grid d}
    {S T : Finset (Grid d)} {r r' : Grid d → Fin 5} {ω : Grid d → ℝ}
    (hs : ∀ a ∈ S, ‖a-x‖ < 2*(L*2^i)) (ht : ∀ b ∈ T, ‖b-y‖ < 2*(L*2^j))
    (hz : z ∈ S) (hw : z ∈ T) (ha : ω ∈ eligible K x S r (L*2^i))
    (hb : ω ∈ eligible K y T r' (L*2^j)) : i = j ∧ S = T ∧ ∀ a ∈ S, r a = r' a := by
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp ha
  obtain ⟨c',hc'⟩ := Set.mem_iUnion.mp hb
  have h1 := role_colour c (r z) (width_pos _ (by positivity)).le (prescribed_at hc.1 hz)
  have h2 := role_colour c' (r' z) (width_pos _ (by positivity)).le (prescribed_at hc'.1 hw)
  have he := level_unique hd hL h1 h2
  subst j
  have hp := (width_pos d (show 0 < L*2^i by positivity)).le
  have hcc := unique_colour hp h1 h2
  subst c'
  have hst : S = T := by
    ext w
    constructor
    · intro h
      exact no_extra hc' (in_competition (by positivity) (ht z hw) (hs z hz) (hs w h))
        (role_colour c _ hp (prescribed_at hc.1 h))
    · intro h
      exact no_extra hc (in_competition (by positivity) (hs z hz) (ht z hw) (ht w h))
        (role_colour c _ hp (prescribed_at hc'.1 h))
  subst T
  exact ⟨rfl,rfl,fun a h => unique_role hp (prescribed_at hc.1 h) (prescribed_at hc'.1 h)⟩

#print axioms dyadic_step
#print axioms level_unique
#print axioms in_competition
#print axioms same_support
end Paper1Tail.Request
end
