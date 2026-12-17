import Pilot.Paper1Closure.SpillProbability
import Pilot.Paper1Boxes.Transport

/-! Position labels for the actual retained boxes, indexed relative to their
lower corner. Translating an observation point within a retained box leaves
both its greedy center and its full-box membership unchanged. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1Full.Conservation (shift)
open Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n r : ℕ} {α : ℝ} {w : Tape d} {x : Grid d}

def coords (_ : Unit) (i : Site d n) : Grid d := fun k => (i k).val

theorem coords_inj : Function.Injective (coords (d:=d) (n:=n) ()) := by
  intro i j h
  funext k
  exact Fin.ext (Int.ofNat_injective (congrFun h k))

def relative (hn : 0 < n) (c x : Grid d) : Site d n := fun i =>
  ⟨((x i - c i) % (n:ℤ)).toNat,by
    have h := Int.emod_lt_of_pos (x i - c i) (by omega : 0 < (n:ℤ))
    omega⟩

theorem relative_corner (hn : 0 < n) (c x : Grid d) :
    corner n c x + coords () (relative hn c x) = x := by
  funext i
  change x i - (x i - c i) % (n:ℤ) + (((x i-c i) % (n:ℤ)).toNat:ℤ) = x i
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (n:ℤ) ≠ 0)),sub_add_cancel]

theorem relative_shift (hn : 0 < n) (u c x : Grid d) : relative hn (u+c) (u+x) = relative hn c x := by
  apply coords_inj
  have ht := relative_corner hn (u+c) (u+x)
  rw [corner_shift,add_assoc] at ht
  have he : corner n c x + coords () (relative hn (u+c) (u+x)) = x := add_left_cancel ht
  exact add_left_cancel (he.trans (relative_corner hn c x).symm)

theorem tile_coords (b : Grid d) (i : Site d n) : b+coords () i ∈ tile n b := by
  rw [in_tile]
  intro k
  change b k ≤ b k + ((i k).val:ℤ) ∧ b k + ((i k).val:ℤ) < b k + n
  omega

def atSite (α : ℝ) (hn : 0 < n) (r : ℕ) (x : Grid d) (w : Tape d) : Option (Unit × Site d n) :=
  let c := cellOwner r w x
  if corner n c x ∈ kept α n c (region r w c) then some ((),relative hn c x) else none

theorem kept_tr (α : ℝ) (u c : Grid d) (n : ℕ) (A : Finset (Grid d)) :
    kept α n (u+c) (tr u A) = tr u (kept α n c A) := by
  rw [kept,full_tr,moved_tr,tr_sdiff,kept]

theorem atSite_shift (α : ℝ) (hn : 0 < n) (r : ℕ) (u x : Grid d) (w : Tape d) :
    atSite α hn r (u+x) w = atSite α hn r x (shift u w) := by
  simp only [atSite,← cell_shift,region_tr,kept_tr,corner_shift,mem_tr,relative_shift,shift]
  rfl

theorem retain_move (hn : 0 < n) (hw : ∀ q, (available r w q).Nonempty)
    {i : Site d n} (h : atSite α hn r x w = some ((),i)) (j : Site d n) :
    atSite α hn r (x+(coords () j-coords () i)) w = some ((),j) := by
  let c := cellOwner r w x
  let b := corner n c x
  have hb : b ∈ kept α n c (region r w c) := by
    by_contra hh
    change corner n (cellOwner r w x) x ∉ kept α n (cellOwner r w x) (region r w (cellOwner r w x)) at hh
    simp [atSite,hh] at h
  have hi : relative hn c x = i := by
    change (if b ∈ kept α n c (region r w c) then some ((),relative hn c x) else none) = _ at h
    simpa [hb] using h
  have hbx : b + coords () i = x := hi ▸ relative_corner hn c x
  have hy : x + (coords () j - coords () i) = b + coords () j := by
    calc
      x + (coords () j - coords () i) = (b+coords () i)+(coords () j-coords () i) := by rw [hbx]
      _ = _ := by abel
  have ht := tile_coords b j
  have hs : tile n b ⊆ region r w c := (mem_filter.mp (mem_sdiff.mp hb).1).2
  have hc : cellOwner r w (b+coords () j) = c := (in_region hw).mp (hs ht)
  have hk : corner n c (b+coords () j) = b := corner_const (x:=x) ht
  have hp : relative hn c (b+coords () j) = j := by
    apply coords_inj
    have he := relative_corner hn c (b+coords () j)
    rw [hk] at he
    exact add_left_cancel he
  rw [hy]
  simp only [atSite,hc,hk,if_pos hb,hp]

theorem retained_reroot (α : ℝ) (hn : 0 < n) (r : ℕ) :
    Reroot (atSite (d:=d) α hn r 0) coords shift (tapeLaw d) := by
  rintro ⟨⟩ i j
  filter_upwards [cell_local d r] with w hw
  have hh := fun q => (hw q).1
  rw [← atSite_shift,add_zero]
  constructor
  · intro h
    simpa only [zero_add] using retain_move hn hh h j
  · intro h
    have he := retain_move hn hh h i
    rw [show coords () j-coords () i+(coords () i-coords () j) = 0 by abel] at he
    exact he

#print axioms coords
#print axioms coords_inj
#print axioms relative
#print axioms relative_corner
#print axioms relative_shift
#print axioms tile_coords
#print axioms atSite
#print axioms kept_tr
#print axioms atSite_shift
#print axioms retain_move
#print axioms retained_reroot
end Paper1.Closure.Tiling
end
