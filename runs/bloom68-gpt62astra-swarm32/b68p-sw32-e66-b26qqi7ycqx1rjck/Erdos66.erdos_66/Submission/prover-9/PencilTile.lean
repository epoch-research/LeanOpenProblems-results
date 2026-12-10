import Submission.AtlasCode
import Submission.PencilCells
import Submission.PencilAccuracy

/-! # Realizing a patched, coloured pencil at a fixed prime as a canonical `Tile` -/

namespace Erdos66.Pencil

open Finset

/-- The input row estimate is in ordinary absolute units.  The number of colours
per raw cell need not be bounded independently of the prime. -/
theorem tile_of_patched {k p s h : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hp : k^2 ≤ p)
    (hs : 2 ≤ s) (U V : Finset (ZMod p)) (c : ZMod p → Fin h)
    (hkU : U.card = k) (hkV : V.card = k^2)
    (hU : ∀ u∈U, u ≠ 0) (hUV : ∀ u∈U, ∀ v∈U, u+v ≠ 0) (hc : Separating U c)
    (hsize : (U.biUnion old ∪ V.image (fun y => (0,y))).card = k*(p-1)+k^2)
    (hrow : ∀ n, |(cnt (U.biUnion old ∪ V.image (fun y => (0,y)))
      (U.biUnion old ∪ V.image (fun y => (0,y))) n : ℝ) - (k:ℝ)^2| ≤ 2*(k:ℝ)*Real.sqrt k+2*k+2) :
    ∃ t : Roll.Tile, t.p = p ∧ t.s = s ∧ t.K = k+k^2 ∧ t.H = (k+k^2)*h ∧ t.Good (50/Real.sqrt k) := by
  cases p with
  | zero => exfalso; nlinarith
  | succ q =>
    have hp' : 2 < q+1 := by nlinarith
    have hF : ringChar (ZMod (q+1)) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have h2 : (2:ZMod (q+1)) ≠ 0 := by
      have hz : ¬ (q+1) ∣ 2 := fun hd => (not_le_of_gt hp') (Nat.le_of_dvd (by decide) hd)
      simpa using mt (CharP.cast_eq_zero_iff (ZMod (q+1)) (q+1) 2).mp hz
    let C : Idx U V → Finset (AtlasCode.Space (q+1)) := cell U V
    let f : Idx U V → AtlasCode.Space (q+1) → Fin h := cellColor c
    have hH : 0 < h := Nat.zero_lt_of_lt (c 0).isLt
    have hcnt := cellUnion U V
    change univ.biUnion C = _ at hcnt
    have hsize' : (univ.biUnion C).card = k*((q+1)-1)+k^2 := hcnt ▸ hsize
    have hh (n : AtlasCode.Space (q+1)) := relative_accuracy hk hp hsize'
      (show |(cnt (univ.biUnion C) (univ.biUnion C) n : ℝ) - (k:ℝ)^2| ≤ _ by
        rw [hcnt]; exact hrow n)
      (show (∑ i : Idx U V, cnt (C i) (C i) n) ≤ 2*k+1 by
        rw [← hkU]; exact cell_self (V:=V) hF h2 hU hUV n)
    let t := AtlasCode.tile C f hp'.le hs hH
    have hK : Fintype.card (Idx U V) = k+k^2 := by rw [idx_card,hkU,hkV]
    refine ⟨t,rfl,rfl,hK,congrArg (·*h) hK,?_⟩
    apply AtlasCode.tile_good C f hp'.le hs hH (fun hi hj => cell_sep (V:=V) hU hi hj) (50/Real.sqrt k)
    · exact (hh 0).1
    · exact fun n => (hh n).2.1
    · exact fun n => (hh n).2.2
    · exact fun i j n => cell_raw hF hU hUV i j n
    · exact fun i j hij a b n => cell_light c h2 hU hc i j hij a b n
    · exact fun i y => cell_section hU i y

end Erdos66.Pencil
