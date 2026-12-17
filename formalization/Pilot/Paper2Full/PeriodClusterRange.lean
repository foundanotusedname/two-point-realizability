import Pilot.Paper2Full.PeriodJointDiagonal

/-!
# From interval constraints on all subsequential limits to near-range estimates

The lower and upper endpoints need not be attained or chosen measurably.
The subsequence hypothesis allows a different limiting measure for each
sequence and each fixed template.
-/

open Set Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1000000
variable {Q : Type} {U : Q → ℝ} {F : ℕ → ℝ}

theorem interval_approx {c ε : ℝ} (he : 0 < ε)
    (hb : ∃ a b, ∀ q, U q ∈ Icc a b)
    (hc : ∀ a b, (∀ q, U q ∈ Icc a b) → c ∈ Icc a b) :
    ∃ q r, U q - ε < c ∧ c < U r + ε := by
  obtain ⟨a,b,h⟩ := hb
  have hl : ∃ q, U q - ε < c := by
    by_contra! hn
    have hh := (hc (c+ε) b (fun q => ⟨by linarith [hn q],(h q).2⟩)).1
    linarith
  have hr : ∃ q, c < U q + ε := by
    by_contra! hn
    have hh := (hc a (c-ε) (fun q => ⟨(h q).1,by linarith [hn q]⟩)).2
    linarith
  obtain ⟨q,hq⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨q,r,hq,hr⟩

theorem nearRange_of_clusters (hb : ∃ a b, ∀ q, U q ∈ Icc a b)
    (hc : ∀ i : ℕ → ℕ, StrictMono i → ∃ (k : ℕ → ℕ) (c : ℝ),
      Tendsto (fun n => F (i (k n))) atTop (𝓝 c) ∧
      ∀ a b, (∀ q, U q ∈ Icc a b) → c ∈ Icc a b) : nearRange U F := by
  intro ε he
  by_contra hn
  have hfreq := not_eventually.mp hn
  obtain ⟨i,hi,hs⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨k,c,ht,hc⟩ := hc i hi
  obtain ⟨q,r,hq,hr⟩ := interval_approx he hb hc
  obtain ⟨n,hnl,hnr⟩ := ((ht.eventually (lt_mem_nhds hq)).and
    (ht.eventually (gt_mem_nhds hr))).exists
  exact hs (k n) ⟨q,r,le_of_lt hnl,le_of_lt hnr⟩

#print axioms interval_approx
#print axioms nearRange_of_clusters

end Paper2.Period
