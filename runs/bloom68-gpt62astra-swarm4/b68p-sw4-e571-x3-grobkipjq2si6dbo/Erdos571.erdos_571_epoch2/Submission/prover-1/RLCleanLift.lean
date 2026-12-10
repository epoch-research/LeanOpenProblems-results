import Submission.RLRoute
import Submission.Incidence
import Submission.RLCleanSelect

/-! # Turning an ordinary copy in a selected clean link into a complete short-pole route -/
namespace Erdos571.RLClean
open SimpleGraph Finset
variable {U W V I : Type*}

private theorem norm_edge (H : SimpleGraph U) (s : U → Bool) (e : H.edgeSet) :
    s(rlLeft H s e,rlRight H s e) = e.val := by
  have ho : s(e.val.out.1,e.val.out.2) = e.val := Quot.out_eq _
  cases h : s e.val.out.1
  · simpa [rlLeft, rlRight, h] using ho
  · simpa [rlLeft, rlRight, h] using (Sym2.eq_swap.trans ho : s(e.val.out.2,e.val.out.1) = e.val)

private theorem norm_colors (H : SimpleGraph U) {s : U → Bool}
    (hs : ∀ ⦃u v⦄, H.Adj u v → s u ≠ s v) (e : H.edgeSet) :
    s (rlLeft H s e) = false ∧ s (rlRight H s e) = true := by
  have ho : s(e.val.out.1,e.val.out.2) = e.val := Quot.out_eq _
  have hn := hs (show H.Adj e.val.out.1 e.val.out.2 by
    apply H.mem_edgeSet.mp
    rw [ho]; exact e.2)
  cases h : s e.val.out.1 <;> cases h' : s e.val.out.2 <;> simp_all [rlLeft,rlRight]

private theorem between_map {H : SimpleGraph U} {F : SimpleGraph W} (f : H.Copy F)
    (s : U → Bool) (t : W → Bool) (e : H.edgeSet) :
    s(f (rlLeft H s e),f (rlRight H s e)) =
      s(rlLeft F t (f.mapEdgeSet e),rlRight F t (f.mapEdgeSet e)) := by
  rw [norm_edge,← Sym2.map_mk, norm_edge]
  rfl

/-- Pull a route back along an arbitrary ordinary copy in a preconnected bipartite link.
The copy can globally reverse the colors; in that case poles are swapped and chains reversed. -/
theorem pull_route {H : SimpleGraph U} {F : SimpleGraph W} {G : SimpleGraph V}
    {s : U → Bool} {t : W → Bool} {k : ℕ} (f : H.Copy F) (R : RLRoute F t k G)
    (hc : H.Preconnected) (hs : ∀ ⦃u v⦄, H.Adj u v → s u ≠ s v)
    (ht : ∀ ⦃u v⦄, F.Adj u v → t u ≠ t v) : Nonempty (RLRoute H s k G) := by
  obtain ⟨swap, hswap⟩ := preconnected_boolColorings_xor hc s (fun u => t (f u)) hs
    (fun _ _ ha => ht (f.toHom.map_adj ha))
  cases swap
  · have hE (e : H.edgeSet) :
        f (rlLeft H s e) = rlLeft F t (f.mapEdgeSet e) ∧
        f (rlRight H s e) = rlRight F t (f.mapEdgeSet e) := by
      rcases Sym2.eq_iff.mp (between_map f s t e) with h | h
      · exact h
      · have hbad := congrArg t h.1
        have ha := norm_colors H hs e
        have hb := norm_colors F ht (f.mapEdgeSet e)
        simp only [hswap,ha.1,hb.2,Bool.xor_false] at hbad
        cases hbad
    let w := f.mapEdgeSet.prodMap (Function.Embedding.refl (Fin (k-1)))
    refine ⟨{ branch := f.toEmbedding.trans R.branch, pole := R.pole,
               wire := w.trans R.wire, bp := fun u b => R.bp (f u) b,
               bw := fun u a => R.bw (f u) (w a), pw := fun b a => R.pw b (w a),
               spoke := fun u => ?_, chain := fun e => R.chain (f.mapEdgeSet e),
               left := fun e => ?_, right := fun e => ?_, middle := fun e i => R.middle _ _,
               step := fun e i => R.step _ _ }⟩
    · change G.Adj (R.pole (s u)) (R.branch (f u))
      simpa [hswap] using R.spoke (f u)
    · change R.chain _ 0 = R.branch (f (rlLeft H s e))
      rw [R.left, (hE e).1]
    · change R.chain _ _ = R.branch (f (rlRight H s e))
      rw [R.right, (hE e).2]
  · have hE (e : H.edgeSet) :
        f (rlLeft H s e) = rlRight F t (f.mapEdgeSet e) ∧
        f (rlRight H s e) = rlLeft F t (f.mapEdgeSet e) := by
      rcases Sym2.eq_iff.mp (between_map f s t e) with h | h
      · have hbad := congrArg t h.1
        have ha := norm_colors H hs e
        have hb := norm_colors F ht (f.mapEdgeSet e)
        simp only [hswap,ha.1,hb.1,Bool.xor_true,Bool.not_false] at hbad
        cases hbad
      · exact h
    let flip : Bool ↪ Bool := ⟨not,Bool.not_injective⟩
    let rev : Fin (k-1) ↪ Fin (k-1) := ⟨Fin.rev,Fin.rev_injective⟩
    let w := f.mapEdgeSet.prodMap rev
    refine ⟨{ branch := f.toEmbedding.trans R.branch, pole := flip.trans R.pole,
               wire := w.trans R.wire, bp := fun u b => R.bp (f u) (flip b),
               bw := fun u a => R.bw (f u) (w a), pw := fun b a => R.pw (flip b) (w a),
               spoke := fun u => ?_, chain := fun e i => R.chain (f.mapEdgeSet e) i.rev,
               left := fun e => ?_, right := fun e => ?_, middle := fun e i => ?_,
               step := fun e i => by simpa only [Fin.rev_castSucc, Fin.rev_succ] using
                 (R.step (f.mapEdgeSet e) i.rev).symm }⟩
    · change G.Adj (R.pole (!s u)) (R.branch (f u))
      simpa [hswap] using R.spoke (f u)
    · change R.chain (f.mapEdgeSet e) (Fin.rev 0) = R.branch (f (rlLeft H s e))
      rw [Fin.rev_zero, R.right, (hE e).1]
    · change R.chain (f.mapEdgeSet e) (Fin.last k).rev = R.branch (f (rlRight H s e))
      rw [Fin.rev_last, R.left, (hE e).2]
    · have hidx : (⟨i.val+1, by omega⟩ : Fin (k+1)).rev = ⟨i.rev.val+1,by omega⟩ := by
        apply Fin.ext; simp only [Fin.val_rev]; omega
      change R.chain (f.mapEdgeSet e) _ = R.wire (f.mapEdgeSet e,i.rev)
      rw [hidx]
      exact R.middle _ _

/-- A simple labeled bipartite link with one private length-k routing per edge,
given on a vertex type W of small order. I enumerates exactly its links. -/
structure CleanLink (I W : Type*) (k : ℕ) (G : SimpleGraph V) where
  branch : W ↪ V
  side : W → Bool
  pole : Bool ↪ V
  left : I → W
  right : I → W
  pairInj : Function.Injective fun i => (left i, right i)
  sideL : ∀ i, side (left i) = false
  sideR : ∀ i, side (right i) = true
  wire : (I × Fin (k-1)) ↪ V
  chain : I → Fin (k+1) → V
  left_eq : ∀ i, chain i 0 = branch (left i)
  right_eq : ∀ i, chain i (Fin.last k) = branch (right i)
  middle : ∀ i (j : Fin (k-1)), chain i ⟨j.val+1, by omega⟩ = wire (i,j)
  step : ∀ i (j : Fin k), G.Adj (chain i j.castSucc) (chain i j.succ)
  bp : ∀ w b, branch w ≠ pole b
  bw : ∀ w a, branch w ≠ wire a
  pw : ∀ b a, pole b ≠ wire a
  spoke : ∀ w, G.Adj (pole (side w)) (branch w)

/-- Force one ordinary copy in the small link and lift it; the link ex bound has no
additional restrictions (in particular no rainbow upper is assumed). -/
theorem route_of_cleanLink [Fintype I] [Fintype W] {H : SimpleGraph U} {G : SimpleGraph V}
    {s : U → Bool} {k : ℕ} (C : CleanLink I W k G)
    (hc : H.Preconnected) (hs : ∀ ⦃u v⦄, H.Adj u v → s u ≠ s v)
    (hd : extremalNumber (Fintype.card W) H < Fintype.card I) : Nonempty (RLRoute H s k G) := by
  classical
  let seq (i : I) := s(C.left i,C.right i)
  let F := fromEdgeSet (Set.range seq)
  have hneq (i i' : I) : C.left i ≠ C.right i' := by
    intro h; have hc' := congrArg C.side h; rw [C.sideL, C.sideR] at hc'; contradiction
  have hmap (i) : seq i ∈ F.edgeSet :=
    (F.mem_edgeSet.mpr ((fromEdgeSet_adj _).mpr ⟨⟨i,rfl⟩, hneq i i⟩))
  let inc (i : I) : F.edgeSet := ⟨seq i,hmap i⟩
  have hinj : Function.Injective inc := by
    intro i j h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h : seq i = seq j) with he | he
    · exact C.pairInj (Prod.ext he.1 he.2)
    · exact (hneq _ _ he.1).elim
  have hsurj : Function.Surjective inc := by
    intro e
    have he := e.property
    change e.val ∈ (fromEdgeSet (Set.range seq)).edgeSet at he
    have he' : e.val ∈ Set.range seq \ Sym2.diagSet :=
      Set.mem_of_subset_of_mem (le_of_eq (edgeSet_fromEdgeSet (Set.range seq))) he
    obtain ⟨i,hi⟩ := he'.1
    exact ⟨i,Subtype.ext hi⟩
  let er := Equiv.ofBijective inc ⟨hinj,hsurj⟩
  have he (e : F.edgeSet) : seq (er.symm e) = e.val :=
    congrArg Subtype.val (er.apply_symm_apply e)
  have ht : ∀ ⦃u v⦄, F.Adj u v → C.side u ≠ C.side v := by
    intro u v hadj
    obtain ⟨i,hi⟩ := ((fromEdgeSet_adj _).mp hadj).1
    rcases Sym2.eq_iff.mp hi with hi | hi <;> simp [←hi.1,←hi.2,C.sideL,C.sideR]
  have hor (e : F.edgeSet) :
      C.left (er.symm e) = rlLeft F C.side e ∧ C.right (er.symm e) = rlRight F C.side e := by
    have hE := (he e).trans (norm_edge F C.side e).symm
    rcases Sym2.eq_iff.mp hE with hh | hh
    · exact hh
    · have hh' := congrArg C.side hh.1
      rw [C.sideL, (norm_colors F ht e).2] at hh'; contradiction
  let w := (er.symm.toEmbedding.prodMap (Function.Embedding.refl (Fin (k-1)))).trans C.wire
  let R : RLRoute F C.side k G :=
    { branch := C.branch, pole := C.pole, wire := w,
      bp := C.bp, bw := fun u a => C.bw u _, pw := fun b a => C.pw b _, spoke := C.spoke,
      chain := fun e => C.chain (er.symm e), left := fun e => (C.left_eq _).trans (congrArg C.branch (hor e).1),
      right := fun e => (C.right_eq _).trans (congrArg C.branch (hor e).2),
      middle := fun e i => C.middle _ _, step := fun e i => C.step _ _ }
  have hF : H ⊑ F := by
    by_contra hn
    have hsmall := card_edgeFinset_le_extremalNumber (show H.Free F from hn)
    have heC : #F.edgeFinset = Nat.card I := by
      exact F.edgeFinset_card.trans ((Nat.card_eq_fintype_card.symm).trans (Nat.card_congr er.symm))
    apply hd.not_ge
    calc
      Fintype.card I = #F.edgeFinset := Nat.card_eq_fintype_card.symm.trans heC.symm
      _ ≤ _ := by
        convert! hsmall using 1
        congr 1
        ext e; simp
  obtain ⟨f⟩ := hF
  exact pull_route f R hc hs ht

end Erdos571.RLClean
