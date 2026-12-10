import Submission.EGOuterBands
import Submission.EGOuterNear
import Submission.EGOuterFar

/-! # Linear cycle-and-edge partition

Take a maximum cut, with smaller side `B`, and a second maximum cut `(X,Y)`
inside the larger side. Each of `X` and `Y` has a twofold spoke reserve into
`B`. The one-sided cleanup spends those spokes separately and leaves marked
sets `TX` and `TY` of size at most `|B|/8` each. Besides the single bipartite
batch between `X` and `Y`, only the three graphs on `TX`, `TY`, and `B`
remain. Their total order is at most `5/8` of the original order.
-/
namespace EG
open Finset Thin
variable {V : Type*} [DecidableEq V]

private theorem rejoin_pack {P C : Edges V} {a b : ℕ} (hc : C ⊆ P)
    (p : Pack (P\C) a) (q : Pack C b) : Pack P (a+b) :=
  sdiff_union_of_subset hc ▸ p.join q sdiff_disjoint

private theorem pack_of_partial_zero {E : Edges V} {k : ℕ} (p : Partial E k 0) : Pack E k := by
  obtain ⟨R, _, hc, pack⟩ := p
  have hz : R = ∅ := Finset.card_eq_zero.mp (by omega)
  simpa only [hz, Finset.sdiff_empty] using pack

/-- Every finite simple graph supported on `S` admits a linear-size partition. -/
theorem linear_pack (E : Edges V) (S : Finset V) (hE : On E S) : Pack E (2^52*S.card) := by
  classical
  by_cases hz : S = ∅
  · subst S
    have empty : E = ∅ := edge_ext (by
      intro x y
      have bad : s(x,y) ∉ E := fun h ↦ Finset.notMem_empty _ (hE x y h).1
      simp [bad])
    subst E; simpa using (Pack.empty (V := V))
  have hn : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  obtain ⟨A,B,hs,hd,hba,first,_⟩ := max_cut E S hE
  obtain ⟨X,Y,hA,hxy,_,sx,sy⟩ := max_cut (inside E A) A (on_inside hE A)
  have hxa : X ⊆ A := hA ▸ subset_union_left
  have hya : Y ⊆ A := hA ▸ subset_union_right
  have shore : Outer.ShoreStatement V := Outer.shore_of_layers Outer.near Outer.far
  obtain ⟨TX,_,mtx,CX,hCX,honX,px⟩ := shore X B (inside E X) (cross E X B) (hd.mono_left hxa)
    (on_inside hE _) (across_cross _ _ _) (spare_cut E hA hxy first sx)
  obtain ⟨TY,_,mty,CY,hCY,honY,py⟩ := shore Y B (inside E Y) (cross E Y B) (hd.mono_left hya)
    (on_inside hE _) (across_cross _ _ _) (spare_cut E (union_comm X Y ▸ hA) hxy.symm first sy)
  have hcs : A.card+B.card=S.card := (card_union_of_disjoint hd).symm.trans (congrArg Finset.card hs)
  have hca : X.card+Y.card=A.card := (card_union_of_disjoint hxy).symm.trans (congrArg Finset.card hA)
  have hxlt : TX.card < S.card := by omega
  have hylt : TY.card < S.card := by omega
  have hblt : B.card < S.card := by omega
  have cx := linear_pack CX TX honX
  have cy := linear_pack CY TY honY
  have cb := linear_pack (inside E B) B (on_inside hE _)
  have pc := bip_pack (cross E X Y) X Y hxy (across_cross _ _ _)
  have px' := rejoin_pack (hCX.trans (subset_union_left : inside E X ⊆ inside E X ∪ cross E X B)) px cx
  have py' := rejoin_pack (hCY.trans (subset_union_left : inside E Y ⊆ inside E Y ∪ cross E Y B)) py cy
  have p := Thin.merge hE (hA ▸ hs) hxy (hd.mono_left hxa) (hd.mono_left hya)
    (Partial.ofPack px') (Partial.ofPack py') (Partial.ofPack cb) (Partial.ofPack pc)
  exact (pack_of_partial_zero p).mono (by omega)
termination_by S.card

end EG
