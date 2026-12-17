import Pilot.Paper1Boxes.GreedyCells

/-! Paper 1, Proposition on boxes. Capacity and packing of the random cells,
using two coordinates of each plane, uniformly in the ambient dimension. -/
open MeasureTheory Finset Paper1Full.Resampling
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Greedy
set_option maxHeartbeats 1500000
variable {d q s r : ℕ}

def cell (r : ℕ) (w : Tape d) (b : Grid d) :=
  (ball b (square d r)).filter fun x => owner r w x = b

theorem ball_iff (b x : Grid d) (R : Finset (Grid d)) : x ∈ ball b R ↔ x-b ∈ R := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    simpa using hz
  · exact fun h => mem_image.mpr ⟨_,h,by abel⟩

theorem cell_iff {w : Tape d} (h : ∀ x, (options r w x).Nonempty) (b x : Grid d) :
    x ∈ cell r w b ↔ owner r w x = b := by
  rw [cell,mem_filter,ball_iff]
  refine ⟨fun hh => hh.2,fun he => ⟨?_,he⟩⟩
  rw [← he]
  simpa using square_neg (owner_member (h x)).2

def fillSquare (d s : ℕ) (t : Fin (4*s) × Fin (4*s)) : Grid d :=
  fun i => if i.val = 0 then (t.1.val:ℤ)-2*s else if i.val = 1 then (t.2.val:ℤ)-2*s else 0

theorem fill_inj (hd : 2 ≤ d) (s : ℕ) : Function.Injective (fillSquare d s) := by
  intro t u he
  have h₁ := congrFun he (⟨0,by omega⟩ : Fin d)
  have h₂ := congrFun he (⟨1,by omega⟩ : Fin d)
  simp [fillSquare] at h₁ h₂
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

theorem fill_mem (d s : ℕ) (t : Fin (4*s) × Fin (4*s)) :
    fillSquare d s t ∈ square d (4*s/2) := by
  rw [square_mem]
  have h₁ := t.1.isLt
  have h₂ := t.2.isLt
  constructor
  · intro i
    unfold fillSquare
    split_ifs <;> omega
  · intro i hi
    simp [fillSquare,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]

theorem capacity (hd : 2 ≤ d) (hs : q ≤ s*s) {w : Tape d} {b : Grid d}
    (hc : centers (square d (4*s)) w b) : 16*q ≤ (cell (4*s) w b).card := by
  let f := fun t => b+fillSquare d s t
  have hi : Function.Injective f := fun _ _ h => fill_inj hd s (add_left_cancel h)
  have hsub : univ.image f ⊆ cell (4*s) w b := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    have ht : f t - b ∈ square d (4*s/2) := by simpa [f] using fill_mem d s t
    apply mem_filter.mpr
    refine ⟨(ball_iff _ _ _).mpr ?_, owns_inner hc ht⟩
    rw [square_mem] at ht ⊢
    exact ⟨fun i => by have := ht.1 i; omega,ht.2⟩
  have hh := card_le_card hsub
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fin] at hh
  exact (show 16*q ≤ 4*s*(4*s) by nlinarith).trans hh

def band (r : ℕ) (x : ℤ) : Fin 4 :=
  if x < -(r:ℤ) then 0 else if x ≤ 0 then 1 else if x ≤ (r:ℤ)+1 then 2 else 3

theorem band_span {x y : ℤ} (hx : -((2*r+1:ℕ):ℤ) ≤ x ∧ x ≤ ((2*r+1:ℕ):ℤ))
    (hy : -((2*r+1:ℕ):ℤ) ≤ y ∧ y ≤ ((2*r+1:ℕ):ℤ)) (h : band r x = band r y) :
    -(r:ℤ) ≤ y-x ∧ y-x ≤ r := by
  unfold band at h
  split_ifs at h <;> norm_num at h <;> omega

def binPair (r : ℕ) (hd : 2 ≤ d) (b x : Grid d) : Fin 4 × Fin 4 :=
  (band r ((x-b) ⟨0,by omega⟩),band r ((x-b) ⟨1,by omega⟩))

def nearby (r : ℕ) (w : Tape d) (b : Grid d) :=
  (ball b (square d (2*r+1))).filter (centers (square d r) w)

theorem packing (hd : 2 ≤ d) (r : ℕ) (w : Tape d) (b : Grid d) : (nearby r w b).card ≤ 16 := by
  have hinj : Set.InjOn (binPair r hd b) (nearby r w b) := by
    intro x hx y hy he
    obtain ⟨hx,hcx⟩ := mem_filter.mp hx
    obtain ⟨hy,hcy⟩ := mem_filter.mp hy
    rw [ball_iff,square_mem] at hx hy
    apply separated (fun _ => square_neg) w hcx hcy
    have hz (i : Fin d) (hi : 2 ≤ i.val) : (y-x) i = 0 := by
      have h1 := hx.2 i hi
      have h2 := hy.2 i hi
      simp only [Pi.sub_apply] at h1 h2 ⊢
      omega
    rw [square_mem]
    refine ⟨?_,hz⟩
    intro i
    by_cases hi : 2 ≤ i.val
    · rw [hz i hi]
      omega
    have hh : band r ((x-b) i) = band r ((y-b) i) := by
      by_cases he0 : i.val = 0
      · rw [show i = (⟨0,by omega⟩ : Fin d) from Fin.ext he0]
        exact congrArg Prod.fst he
      · rw [show i = (⟨1,by omega⟩ : Fin d) from Fin.ext (by simp; omega)]
        exact congrArg Prod.snd he
    have hb := band_span (hx.1 i) (hy.1 i) hh
    simp only [Pi.sub_apply] at hb ⊢
    omega
  have hn := card_le_univ ((nearby r w b).image (binPair r hd b))
  rw [card_image_of_injOn hinj] at hn
  simpa using hn

theorem neighbor_bound (hd : 2 ≤ d) {w : Tape d} {b : Grid d}
    (hc : centers (square d r) w b) : ((nearby r w b).erase b).card ≤ 15 := by
  have hb : b ∈ nearby r w b := mem_filter.mpr ⟨(ball_iff _ _ _).mpr
    (by rw [sub_self]; exact square_zero d _),hc⟩
  rw [card_erase_of_mem hb]
  have := packing hd r w b
  omega

theorem adjacent {w : Tape d} (h : ∀ x, (options r w x).Nonempty) {x y : Grid d}
    (he : y-x ∈ square d 1) : owner r w y ∈ nearby r w (owner r w x) := by
  obtain ⟨_,hx⟩ := owner_member (h x)
  obtain ⟨hc,hy⟩ := owner_member (h y)
  refine mem_filter.mpr ⟨(ball_iff _ _ _).mpr ?_,hc⟩
  rw [square_mem] at hx hy he ⊢
  constructor
  · intro i
    have h1 := hx.1 i
    have h2 := hy.1 i
    have h3 := he.1 i
    simp only [Pi.sub_apply] at h1 h2 h3 ⊢
    omega
  · intro i hi
    have h1 := hx.2 i hi
    have h2 := hy.2 i hi
    have h3 := he.2 i hi
    simp only [Pi.sub_apply] at h1 h2 h3 ⊢
    omega

theorem cells_ae (hd : 2 ≤ d) (hs : q ≤ s*s) : ∀ᵐ w ∂tapeLaw d,
    (∀ x, (options (4*s) w x).Nonempty) ∧
    ∀ b, centers (square d (4*s)) w b →
      16*q ≤ (cell (4*s) w b).card ∧ ((nearby (4*s) w b).erase b).card ≤ 15 := by
  filter_upwards [maximal_finitary (square_zero d (4*s)) (fun _ => square_neg)] with w hw
  refine ⟨?_,fun b hb => ⟨capacity hd hs hb,neighbor_bound hd hb⟩⟩
  intro x
  obtain ⟨z,hz,hc⟩ := hw.2.1 x
  exact ⟨z,mem_filter.mpr ⟨hz,hc⟩⟩

#print axioms cell
#print axioms ball_iff
#print axioms cell_iff
#print axioms fillSquare
#print axioms fill_inj
#print axioms fill_mem
#print axioms capacity
#print axioms band
#print axioms band_span
#print axioms binPair
#print axioms nearby
#print axioms packing
#print axioms neighbor_bound
#print axioms adjacent
#print axioms cells_ae
end Paper1.Boxes.Greedy
end
