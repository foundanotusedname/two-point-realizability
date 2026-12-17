import Pilot.Paper1Tail.PlanarBridgePack
import Pilot.Paper1Tail.PlanarBridgeReindex

/-! Combine local nonzero candidates and reindex by level, color and the
four base cells. No nonvanishing assumption on the scale Λ is needed. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {Q J : Type}
set_option maxHeartbeats 1800000

theorem table_sum (L : Node Q → ℕ) (T : Node Q → Finset J) (W : Node Q → J → ℝ)
    (R : Node Q → J → Fin 3 → Node Q) (U : Finset (Node Q)) (Λ : ℝ)
    (g : Node Q → J → ℝ) (f : ℕ → Fin 4 → (Fin 4 → Q) → ℝ)
    (hcol : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → ∀ k, (R n b k).1 = n.1.succAbove k)
    (hinj : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → ∀ d ∈ T n, W n d ≠ 0 → R n b = R n d → b = d)
    (hv : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → W n b * g n b = f (L n) n.1 (pack n (R n b)))
    (hcover : ∀ j c q, f j c q ≠ 0 → (c,q c) ∈ U ∧ L (c,q c) = j ∧
      ∃ b ∈ T (c,q c), W (c,q c) b ≠ 0 ∧ ∀ k, R (c,q c) b k = (c.succAbove k,q (c.succAbove k))) :
    ∑ n ∈ U, ∑ b ∈ T n, Λ * W n b * g n b = ∑' j, ∑ c, Λ * ∑' q, f j c q := by
  classical
  let B : Finset (Σ _ : Node Q, J) := U.sigma fun n => (T n).filter (fun b => W n b ≠ 0)
  let key := fun t : (Σ _ : Node Q, J) => (L t.1,t.1.1,pack t.1 (R t.1 t.2))
  let v := fun t : (Σ _ : Node Q, J) => W t.1 t.2 * g t.1 t.2
  have hm {n : Node Q} {b : J} (h : Sigma.mk (β:=fun _ : Node Q => J) n b ∈ B) :
      b ∈ T n ∧ W n b ≠ 0 := mem_filter.mp (mem_sigma.mp h).2
  have hi : Set.InjOn key ↑B := by
    rintro ⟨n,b⟩ hn ⟨m,d⟩ hd eq
    change (L n,n.1,pack n (R n b)) = (L m,m.1,pack m (R m d)) at eq
    obtain ⟨hc,hq⟩ := Prod.mk.inj (Prod.mk.inj eq).2
    have hnm := unpack_source hc hq
    subst m
    obtain ⟨hb,hw⟩ := hm hn
    obtain ⟨hd',hw'⟩ := hm hd
    have hbd := hinj n b hb hw d hd' hw' (unpack_target (hcol n b hb hw) (hcol n d hd' hw') hq)
    rw [hbd]
  have heq : ∀ t ∈ B, v t = f (key t).1 (key t).2.1 (key t).2.2 := by
    rintro ⟨n,b⟩ h
    exact hv n b (hm h).1 (hm h).2
  have hc (j c q) (h : f j c q ≠ 0) : ∃ t ∈ B, key t = (j,c,q) := by
    obtain ⟨hn,hl,b,hb,hw,hr⟩ := hcover j c q h
    refine ⟨⟨(c,q c),b⟩,mem_sigma.mpr ⟨hn,mem_filter.mpr ⟨hb,hw⟩⟩,?_⟩
    exact Prod.ext hl (Prod.ext rfl (pack_eq hr))
  refine Eq.trans ?_ (reindex B key v f Λ hi heq hc)
  unfold B
  rw [Finset.sum_sigma]
  refine sum_congr rfl fun n _ => ?_
  have hf (b) (_ : b ∈ T n) (h : Λ * W n b * g n b ≠ 0) : W n b ≠ 0 := by
    intro hz
    exact h (by rw [hz,mul_zero,zero_mul])
  rw [← sum_filter_of_ne (p:=fun b => W n b ≠ 0) (f:=fun b => Λ * W n b * g n b) hf]
  exact sum_congr rfl fun b _ => mul_assoc Λ (W n b) (g n b)

#print axioms table_sum
end Paper1Tail.Planar.Bridge
end
