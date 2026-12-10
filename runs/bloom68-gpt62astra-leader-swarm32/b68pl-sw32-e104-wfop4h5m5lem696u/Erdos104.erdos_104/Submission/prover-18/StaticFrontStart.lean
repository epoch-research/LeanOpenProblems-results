import Submission.StaticFrontInput
import Submission.AdditivePlane

/-!
# Literal static quota failure produces dense genuine split records

The field pair, static role, flags, and all three pair caps of the common
startup type are realized here using the original Euclidean tiles. Excluding
`Sequence` is therefore sufficient to obtain `StaticQuota ℝ`.
-/

noncomputable section
open Finset
open Erdos104.StaticGerms
namespace Erdos104.StaticFront

private abbrev finFlag {n h : ℕ} (T : Tile ℝ n h) (e : ↥T.centers) (r : Fin 3) : ↥(T.pts r) :=
  ⟨T.flag e r,T.onRoster e r⟩

open Classical in
private theorem flagCap {n h : ℕ} (T : Tile ℝ n h) (r s : Fin 3) (hrs : r≠s) (i : T.pts r) (j : T.pts s) :
    ((univ:Finset ↥T.centers).filter (fun e ↦ finFlag T e r=i ∧ finFlag T e s=j)).card ≤ 2 := by
  classical
  let U := (univ:Finset ↥T.centers).filter (fun e ↦ finFlag T e r=i ∧ finFlag T e s=j)
  let p : T.centers ↪ Pt ℝ := ⟨Subtype.val,Subtype.val_injective⟩
  have hne : i.val≠j.val := fun eq ↦ hrs (T.separate r s _ i.prop (eq.symm ▸ j.prop))
  apply (card_map p (s:=U)) ▸ AdditiveStatic.two_cap (U.map p) hne ?_ ?_
  · intro q hq; obtain ⟨e,he,rfl⟩ := mem_map.mp hq
    have h₀ : T.flag e r=i.val := congrArg Subtype.val (mem_filter.mp he).2.1
    exact h₀ ▸ T.onUnit e r
  · intro q hq; obtain ⟨e,he,rfl⟩ := mem_map.mp hq
    have h₀ : T.flag e s=j.val := congrArg Subtype.val (mem_filter.mp he).2.2
    exact h₀ ▸ T.onUnit e s

open scoped Erdos104.StaticGerms in
/-- The split record is directly over the two complex hyperreal layers and on
the original site and center types; in particular the old real placement is
not reconstructed by a specialization of the split coordinates. -/
def ofTile {n h : ℕ} (T : Tile ℝ n h) (m : T.Realization (Scalar ℝ) 2) : Row where
  width := n
  roster := T.pts
  centers := T.centers
  flag := finFlag T
  size := T.width
  separate := T.separate
  proper := T.onUnit
  cap := flagCap T
  split := SplitGerms.real_records (A:=fun r ↦ ↥(T.pts r)) (Q:=↥T.centers)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (finFlag T) 2 m.site m.center m.injSite m.injCenter m.hit m.fixed m.moving

/-- Contrapositive startup. The large-width choice is made after seeing the
single density constant, leaving enough room for seven witnesses per role. -/
theorem start (bad : ¬AdditiveStatic.StaticQuota ℝ) : Nonempty Sequence := by
  classical
  unfold AdditiveStatic.StaticQuota at bad
  push Not at bad
  obtain ⟨D,hD⟩ := bad
  have H (n:ℕ) := hD (n+128*D)
  choose w hw h T ht hd using H
  have pos : 0<D := by by_contra! hz; have := hd 0; simp [Nat.le_zero.mp hz] at this
  let row n := ofTile (T n) (Classical.choice (ht n))
  refine ⟨D,pos,row,hw,fun n ↦ ?_⟩
  change (w n)^2 ≤ D*Fintype.card ↥(T n).centers
  rw [Fintype.card_coe]; exact (hd n).le

theorem quota_of_no_sequence (ban : IsEmpty Sequence) : AdditiveStatic.StaticQuota ℝ :=
  Classical.byContradiction fun h ↦ not_nonempty_iff.mpr ban (start h)

end Erdos104.StaticFront
end
