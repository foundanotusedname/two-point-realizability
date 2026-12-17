import Pilot.Paper2Full.GibbsMoments
import Pilot.Paper2Full.HardSupport
import Pilot.Paper2Full.EndpointObstruction

/-! Paper 2, fixed finite range, allowing hard exclusions and diverging couplings.
Memory r+1 is an upper bound, so constant interactions include the on-site case. -/
open MeasureTheory Finset Filter Topology
noncomputable section
namespace Paper2.Lattice.Interval
variable {r : ℕ}

theorem representation {μ : Measure Config} [IsProbabilityMeasure μ]
    (hst : stationary μ) {u : Bool → ℝ} {J : Fin (r+1) → Bool → Bool → ℝ}
    (hu : ∀ b, 0 < u b) (hJ : ∀ i a b, 0 < J i a b) (hd : DLR μ (pairWeight u J)) :
    ∃ p : Weight r, (∀ w b, 0 < p w b) ∧ (∀ w, p w false + p w true = 1) ∧
      matching Prod.fst arrive (edgeWeight (mass μ) p) ∧ rowLog p ∧
      (∫ ω, spin (ω 0) ∂μ) = (∑ w : Word (r+1), mass μ w * obs w) ∧
      ∀ k : ℕ, (∫ ω, spin (ω 0) * spin (ω k) ∂μ) = lag (mass μ) p k := by
  have hw : ∀ w b, 0 < pairWeight u J w b := fun w b =>
    mul_pos (hu b) (prod_pos fun i _ => hJ i (w i) b)
  obtain ⟨d,v,p,hpos,hv,hp,hs,he⟩ := Perron.stochastic hw
  have h := normalize_DLR hd hpos hv he
  refine ⟨p,hp,hs,word_matching h hp hs hst,
    Perron.normalized_row hw (rowLog_product_weight hu hJ) hpos hv he,?_,word_correlation h hp hs⟩
  simpa only [obs,block_end] using word_mean h hp hs obs

theorem lattice_obstruction {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (μ : ℕ → Measure Config) [∀ n, IsProbabilityMeasure (μ n)] (hlaw : ∀ n, pairLaw (μ n) r)
    (hm : Tendsto (fun n => ∫ ω, spin (ω 0) ∂μ n) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫ ω, spin (ω 0) * spin (ω 1) ∂μ n) atTop (𝓝 (-s/2)))
    (ht : ∀ j : ℕ, 2 ≤ j → Tendsto (fun n => ∫ ω, spin (ω 0) * spin (ω j) ∂μ n)
      atTop (𝓝 0)) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_positive_pairLaw hlaw hs0 hs1 hm h1 ht)
  choose u J hu hJ hd using fun n : ℕ => hN (n+N) (by omega)
  have hrep := fun n : ℕ => representation (hlaw (n+N)).1 (hu n) (hJ n) (hd n)
  choose p hp hs hb hlog hmean hlag using hrep
  have hshift : Tendsto (fun n : ℕ => n+N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  apply no_word_sequence_closed hs0 hs1 (fun n => mass (μ (n+N))) p
    (fun _ _ => measureReal_nonneg) (fun n => mass_sum _ r) hp hs hb hlog
  · have he : (fun n => ∑ w : Word (r+1), mass (μ (n+N)) w * obs w) =
        (fun n : ℕ => ∫ ω, spin (ω 0) ∂μ (n+N)) := funext fun n => (hmean n).symm
    rw [he]
    exact hm.comp hshift
  · have he : (fun n => lag (mass (μ (n+N))) (p n) 1) =
        (fun n : ℕ => ∫ ω, spin (ω 0) * spin (ω 1) ∂μ (n+N)) := by
      funext n
      simpa using (hlag n 1).symm
    rw [he]
    exact h1.comp hshift
  · intro j hj
    have he : (fun n => lag (mass (μ (n+N))) (p n) j) =
        (fun n : ℕ => ∫ ω, spin (ω 0) * spin (ω j) ∂μ (n+N)) := funext fun n => (hlag n j).symm
    rw [he]
    exact (ht j hj).comp hshift

#print axioms representation
#print axioms lattice_obstruction
end Paper2.Lattice.Interval
end
