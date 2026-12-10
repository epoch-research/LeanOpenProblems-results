import Submission.TuranTheta.Cycles
import Submission.TuranTheta.Sampling

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Cut at the step whose initial vertex has a conflicting label later in the
same half-walk. The second half is read in the opposite direction. -/
namespace TuranTheta
open SimpleGraph Finset
open scoped Fin.NatCast Classical
variable {V U : Type*} {G : SimpleGraph V} {l : ℕ}

abbrev Hit (π : V → U) (a : Idx l) (i : Fin (l+1)) (F : Cyc G l) :=
  π (F.val a) = π (F.val (a + ((i.val+1 : ℕ) : Idx l)))

lemma hit_of_not_injective {π : V → U} {F : Cyc G l} (h : ¬ Function.Injective (π ∘ F.val)) :
    ∃ a i, Hit π a i F := by
  obtain ⟨b,c,hbc,hn⟩ := Function.not_injective_iff.mp h
  obtain ⟨n,hn',he⟩ := idx_positions (c-b)
  obtain _ | n := n
  · simp only [Nat.cast_zero, neg_zero, or_self, sub_eq_zero] at he
    exact (hn he.symm).elim
  let i : Fin (l+1) := ⟨n, by omega⟩
  rcases he with he | he
  · refine ⟨b,i,?_⟩; unfold Hit; change π (F.val b) = π (F.val (b+((n+1:ℕ):Idx l)))
    rw [← he, add_sub_cancel]; exact hbc
  · refine ⟨c,i,?_⟩; unfold Hit; change π (F.val c) = π (F.val (c+((n+1:ℕ):Idx l)))
    have : c+((n+1:ℕ):Idx l) = b := by rw [neg_inj.mp (by simpa using he.symm : -((n+1:ℕ):Idx l) = -(b-c)), add_sub_cancel]
    rw [this]; exact hbc.symm

abbrev Short (G : SimpleGraph V) (π : V → U) (l : ℕ) (i : Fin (l+1)) (x z y : V) :=
  {p : W G l z y // G.Adj x z ∧ π x = π (p.val.getVert i.val)}

abbrev Cut (G : SimpleGraph V) (π : V → U) (l : ℕ) (i : Fin (l+1)) :=
  (xy : V × V) × (((z : V) × Short G π l i xy.1 z xy.2) × W G (l+1) xy.1 xy.2)

private def leftSeq (F : Cyc G l) (a : Idx l) (n : ℕ) := F.val (a + ((n+1:ℕ):Idx l))
private def rightSeq (F : Cyc G l) (a : Idx l) (n : ℕ) := F.val (a - (n:Idx l))

private def leftWalk (F : Cyc G l) (a : Idx l) : W G l (leftSeq F a 0) (leftSeq F a l) :=
  ⟨seqWalk l (leftSeq F a) (fun i _ ↦ by
    simpa only [leftSeq, Nat.cast_add, Nat.cast_one, add_assoc] using F.prop (a + ((i+1:ℕ):Idx l))), length_seqWalk ..⟩

private lemma right_end (F : Cyc G l) (a : Idx l) : rightSeq F a (l+1) = leftSeq F a l := by
  have hn : -((l+1:ℕ):Idx l) = ((l+1:ℕ):Idx l) := by
    apply Fin.ext; rw [idx_neg_val (by omega) (by omega), idx_val (by omega)]; omega
  simp only [rightSeq, leftSeq, sub_eq_add_neg, hn]
private def rightWalk (F : Cyc G l) (a : Idx l) : W G (l+1) (F.val a) (leftSeq F a l) :=
  let p := seqWalk (l+1) (rightSeq F a) (G := G) (fun i _ ↦ by
    have hh : a - ((i+1:ℕ):Idx l) + 1 = a - (i:Idx l) := by push_cast; abel
    simpa only [rightSeq, hh] using (F.prop (a - ((i+1:ℕ):Idx l))).symm)
  ⟨p.copy (by simp [rightSeq]) (right_end F a), by simp [p]⟩

private def encodeCut {π : V → U} {a : Idx l} {i : Fin (l+1)} (c : {F : Cyc G l // Hit π a i F}) :
    Cut G π l i :=
  ⟨(c.val.val a, leftSeq c.val a l),
    (⟨leftSeq c.val a 0, ⟨leftWalk c.val a, by simpa [leftSeq] using c.val.prop a, by
      dsimp only [leftWalk]; rw [vert_seqWalk _ _ _ _ (by omega)]; exact c.prop⟩⟩,
      rightWalk c.val a)⟩

private lemma encodeCut_inj {π : V → U} (a : Idx l) (i : Fin (l+1)) :
    Function.Injective (encodeCut (G := G) (π := π) (a := a) (i := i)) := by
  intro c d he
  have e0 : c.val.val a = d.val.val a := congrArg (fun v : Cut G π l i ↦ v.1.1) he
  have el (n : ℕ) (hn : n ≤ l) : leftSeq c.val a n = leftSeq d.val a n := by
    simpa only [encodeCut, leftWalk, vert_seqWalk _ _ _ _ hn] using
      congrArg (fun v : Cut G π l i ↦ v.2.1.2.val.val.getVert n) he
  have er (n : ℕ) (hn : n ≤ l+1) : rightSeq c.val a n = rightSeq d.val a n := by
    simpa only [encodeCut, rightWalk, Walk.getVert_copy, vert_seqWalk _ _ _ _ hn] using
      congrArg (fun v : Cut G π l i ↦ v.2.2.val.getVert n) he
  apply Subtype.ext; apply Subtype.ext; funext b
  obtain ⟨n,hn,hh | hh⟩ := idx_positions (b-a)
  · cases n with
    | zero => simp only [Nat.cast_zero, sub_eq_zero] at hh; simpa only [hh] using e0
    | succ n =>
      have hb : b = a+((n+1:ℕ):Idx l) := by rw [← hh, add_sub_cancel]
      rw [hb]; exact el n (by omega)
  · have hb : b = a-(n:Idx l) := by rw [sub_eq_add_neg, ← hh, add_sub_cancel]
    rw [hb]; exact er n hn

lemma hit_card_le_cut [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (π : V → U)
    (a : Idx l) (i : Fin (l+1)) : Fintype.card {F : Cyc G l // Hit π a i F} ≤ Fintype.card (Cut G π l i) :=
  Fintype.card_le_of_injective _ (encodeCut_inj a i)

end TuranTheta
