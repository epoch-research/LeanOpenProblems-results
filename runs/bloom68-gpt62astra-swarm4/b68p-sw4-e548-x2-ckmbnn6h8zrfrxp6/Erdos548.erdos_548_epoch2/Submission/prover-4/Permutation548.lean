import Submission.Prefix548
import Submission.Count548
import Submission.TreeSchedule548

/-!
# Counting flagged prefixes of a tree scan

Delete a leaf, root the remaining tree at its parent, and embed the vertices by
scanning a permutation of the host. In the absence of the full tree every neighbor
of the starting vertex is reached during an attempted edge of this scan. For a fixed
attempted edge, the order and marked neighbor can be encoded in just one order:
reroot the previously successful tree at the current parent and place the rejection
blocks in the corresponding parent slots. The new scan decodes these blocks and
its vertex images uniquely. Counting the injections bounds the average degree.
-/

namespace Erdos548.Permutation

open Scan

private theorem access_of_valid {α : Type*} {r : α} {L : List (α × α)}
    (h : Valid r L) : Block.Access Prod.fst Prod.snd {r} L := by
  induction h with
  | nil => trivial
  | snoc h hp hc ih => exact Block.access_snoc ih _ (by simpa [nodes] using hp)

private theorem flag_ext {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {f g : Count.Flag G} (h : (f.1.val,f.2.val) = (g.1.val,g.2.val)) : f = g := by
  cases f with
  | mk a b =>
    cases g with
    | mk c d =>
      obtain rfl : a = c := Count.Order.ext (congrArg Prod.fst h)
      obtain rfl : b = d := Subtype.ext (congrArg Prod.snd h)
      rfl

/-- If no flagged order has a completed copy avoiding its mark, the degree sum
is at most the number of scheduled edges times the number of host vertices. -/
theorem edge_bound_of_no_completion {α V : Type*} [Fintype V] [Nonempty V]
    {L : List (α × α)} {r : α} (hv : Valid r L) (G : SimpleGraph V)
    (hno : ∀ t : Count.Flag G, ¬ ∃ x : α → V, x r = t.1.head ∧
      (∀ e ∈ L, G.Adj (x e.1) (x e.2)) ∧ ((nodes r L).map x).Nodup ∧
      ∀ u ∈ nodes r L, x u ≠ t.2.val) :
    2 * G.edgeSet.ncard ≤ L.length * Fintype.card V := by
  classical
  let P (i : Fin L.length) := L.take i.val
  let Z (i : Fin L.length) := L[i.val].1
  let Q (i : Fin L.length) := L[i.val].2
  let O (i : Fin L.length) := P i ++ [(Z i,Q i)]
  have hre (i : Fin L.length) :=
    (hv.take i.val).reroot_mark (hv.step i.val i.isLt).1 (hv.step i.val i.isLt).2
  choose M F hM hnodes hperm hparent hedges using hre
  change ∀ i, (nodes (Z i) (M i)).Perm (nodes r (O i)) at hnodes
  change ∀ i, ((M i).map (F i)).Perm (O i) at hperm
  have hpres (t : Count.Flag G) : ∃ (i : Fin L.length) (x : α → V) (B : α × α → List V)
      (W : List V), x (Q i) = t.2.val ∧ t.1.val = x r :: Block.pack (O i) Prod.snd x B W ∧
      Block.Sound G.Adj (M i) Prod.fst Prod.snd x (B ∘ F i) := by
    have hn : (t.1.head :: t.1.val.tail).Nodup := t.1.cons_head_tail ▸ t.1.nodup
    have hb : t.2.val ∈ t.1.val.tail := by
      have hb' := t.1.mem t.2.val
      rw [← t.1.cons_head_tail] at hb'
      exact (List.mem_cons.mp hb').resolve_left (G.ne_of_adj t.2.property).symm
    obtain ⟨A,z,w,C,x,B,W,hs,hr,hw,hA,hB,hpack⟩ :=
      exists_marked_prefix G.Adj hv hn hb (hno t)
    let i : Fin L.length := ⟨A.length, by simp [hs]⟩
    have hP : P i = A := by simp [P,i,hs]
    have hz : Z i = z := by simp [Z,i,hs]
    have hq : Q i = w := by simp [Q,i,hs]
    have hO : O i = A ++ [(z,w)] := by simp only [O,hP,hz,hq]
    refine ⟨i,x,B ∘ Prod.snd,W,hq ▸ hw,?_,?_⟩
    · rw [← t.1.cons_head_tail, hO]; exact hpack
    intro e he
    refine ⟨?_,?_⟩
    · rcases hedges i e he with hp | hp | hp
      · exact hA _ (by rw [← hP]; exact hp)
      · exact (hA _ (by rw [← hP]; exact hp)).symm
      · rw [show e = (r,w) from hp.trans (congrArg _ hq)]
        rw [hr,hw]; exact t.2.property
    · intro u hu
      have hmem : F i e ∈ O i := (hperm i).mem_iff.mp (List.mem_map_of_mem he)
      have hrej := hB (F i e) (hO ▸ hmem) u hu
      rwa [hparent i e he] at hrej
  choose ix X B W hmark hpack hSound using hpres
  let out (t : Count.Flag G) :=
    X t (Z (ix t)) :: Block.pack (M (ix t)) Prod.snd (X t) (B t ∘ F (ix t)) (W t)
  have hpout (t : Count.Flag G) : (out t).Perm t.1.val := by
    rw [hpack]; symm
    apply Block.repack_perm
    · exact (hnodes (ix t)).symm
    · simpa only [List.map_map] using ((hperm (ix t)).map (B t)).symm
  let enc (t : Count.Flag G) : Fin L.length × Count.Order V :=
    (ix t,t.1.ofPerm (hpout t))
  apply Count.edge_bound_of_injective G enc
  intro s t eqOut
  have hidx : ix s = ix t := congrArg Prod.fst eqOut
  let i := ix t
  have hout : X s (Z i) :: Block.pack (M i) Prod.snd (X s) (B s ∘ F i) (W s) = out t := by
    simpa only [out,hidx,i] using (show out s = out t from congrArg (fun c => c.2.val) eqOut)
  have hsound : Block.Sound G.Adj (M i) Prod.fst Prod.snd (X s) (B s ∘ F i) := by
    simpa only [hidx,i] using hSound s
  have hnm (l : α) : l ∈ nodes r (O i) → l ∈ nodes (Z i) (M i) := (hnodes i).mem_iff.mpr
  have hsl (e : α × α) (he : e ∈ O i) : ∃ g ∈ M i, F i g = e :=
    List.mem_map.mp ((hperm i).mem_iff.mpr he)
  have hdec := Block.marked_eq_of_repack_eq G.Adj (old := O i) (oldChild := Prod.snd)
    (a := r) (w := Q i) (new := M i) (access_of_valid (hM i)) hnm
    (hnm _ (by simp [nodes,O])) hsl hsound (hSound t) hout
  apply flag_ext
  have hold : s.1.val = X s r :: Block.pack (O i) Prod.snd (X s) (B s) (W s) := by
    simpa only [hidx,i] using hpack s
  have hm : X s (Q i) = s.2.val := by
    simpa only [hidx,i] using hmark s
  rw [hold,hpack t,← hm,← hmark t]
  exact hdec

/-- The extremal bound in natural-number form, for arbitrary finite nontrivial trees. -/
theorem tree_contained_of_density {α V : Type*} [Fintype α] [Nontrivial α] [Fintype V]
    [Nonempty V] (T : SimpleGraph α) (hT : T.IsTree) (G : SimpleGraph V)
    (dens : (Fintype.card α - 2) * Fintype.card V < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  obtain ⟨r,l,L,hrl,hL,hlen,hm,he,hends⟩ := TreeSchedule.exists_leaf_schedule T hT
    Valid (fun _ => .nil) (fun h hp hc => h.snoc hp hc)
  by_contra hex
  have hb := edge_bound_of_no_completion hL G (fun t h => by
    obtain ⟨x,hr,hA,hD,hW⟩ := h
    exact hex <| TreeSchedule.isContained_of_partial_leaf_schedule hrl hm he hends x
      (fun a ha b hb => List.inj_on_of_nodup_map hD ha hb) hA t.2.val (by rw [hr]; exact t.2.property)
      hW)
  rw [show Fintype.card α - 2 = L.length by omega] at dens
  omega

end Erdos548.Permutation
