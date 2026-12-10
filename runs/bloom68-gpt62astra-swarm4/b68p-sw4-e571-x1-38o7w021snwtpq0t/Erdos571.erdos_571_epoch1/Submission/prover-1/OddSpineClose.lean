import Submission.OddSpineRoutes

/-! # Resolving the promises, after the last thinning

The skeleton itself exports all inputs to `SP.assemble_singleRich`. This
small stand-alone closure uses just `ShortPath`, so the odd-spine package
also works in a project which has not imported the lower-pattern library.
It avoids the entire table of original and prefix positions, then all paths
already picked. The bound depends only on *final* label counts, not on any
of the intermediate widths or the host size.
-/
namespace Erdos571.OddSpine
open Finset Function SimpleGraph
noncomputable section
variable {V E O : Type*} {G : SimpleGraph V} {r j A : ℕ}

private def reversePath (p : SP.Path G j) : SP.Path G j :=
  ⟨Fin.revPerm.toEmbedding.trans p.val,fun i => by
    change G.Adj (p.val i.castSucc.rev) (p.val i.succ.rev)
    simpa only [Fin.rev_castSucc,Fin.rev_succ] using (p.prop i.rev).symm⟩

private theorem flipRich {x y : V} (hr : SP.Rich G j A x y) : SP.Rich G j A y x := by
  intro W hw; obtain ⟨p,hx,hy,safe⟩ := hr W hw
  refine ⟨reversePath p,?_,?_,?_⟩
  · change p.val (0 : Fin (j+1)).rev = y; rw [Fin.rev_zero]; exact hy
  · change p.val (Fin.last j).rev = x; rw [Fin.rev_last]; exact hx
  · intro i hi hj; apply safe i.rev <;> simp only [Fin.val_rev] <;> omega

private def interiorsApart (p q : SP.Path G j) : Prop :=
  ∀ i l : Fin (j+1), 0 < i.val → i.val < j → 0 < l.val → l.val < j → p.val i ≠ q.val l

private theorem interiorsApart_symm {p q : SP.Path G j} (h : interiorsApart p q) : interiorsApart q p :=
  fun i l hi hi' hl hl' => (h l i hl hl' hi hi').symm

/-- Greedy finite selection with the prior taboo and all other interiors protected. -/
private theorem richFamily (s d : E → V) (rich : ∀ e, SP.Rich G j A (s e) (d e))
    (I : Finset E) (W : Finset V) (cap : W.card + I.card*(j+1) ≤ A) :
    ∃ p : E → SP.Path G j,
      (∀ e ∈ I, (p e).start = s e ∧ (p e).finish = d e ∧ (p e).Avoids W) ∧
      ∀ e ∈ I, ∀ f ∈ I, e ≠ f → interiorsApart (p e) (p f) := by
  classical
  induction I using Finset.induction_on generalizing W with
  | empty =>
    let p e := (rich e ∅ (by simp)).choose
    exact ⟨p,by simp,by simp⟩
  | @insert e I he ih =>
    obtain ⟨p,ps,pf,pa⟩ := rich e W ((Nat.le_add_right ..).trans cap)
    let W' := W ∪ univ.map p.val
    have old : W ⊆ W' := subset_union_left
    have hit (i) : p.val i ∈ W' := mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    have hw : W'.card ≤ W.card + (j+1) := (card_union_le ..).trans_eq (by simp)
    have cap' : W'.card + I.card*(j+1) ≤ A := by
      rw [card_insert_of_notMem he,Nat.add_mul,one_mul] at cap; omega
    obtain ⟨f,good,sep⟩ := ih W' cap'
    let u := update f e p
    have ue : u e = p := update_self ..
    have ui (a) (ha : a ∈ I) : u a = f a := update_of_ne (ne_of_mem_of_not_mem ha he) ..
    have apart (a) (ha : a ∈ I) : interiorsApart p (f a) := by
      intro i l _ _ hl hl' eq
      exact (good a ha).2.2 l hl hl' (eq ▸ hit i)
    refine ⟨u,?_,?_⟩
    · intro a ha; rcases mem_insert.mp ha with rfl|ha
      · rw [ue]; exact ⟨ps,pf,pa⟩
      · rw [ui a ha]; obtain ⟨s',d',clear⟩ := good a ha
        exact ⟨s',d',fun i hi hi' mem => clear i hi hi' (old mem)⟩
    · intro a ha c hc hn
      rcases mem_insert.mp ha with hAE|haI <;> rcases mem_insert.mp hc with hCE|hcI
      · exact (hn (hAE.trans hCE.symm)).elim
      · rw [hAE,ue,ui _ hcI]; exact apart _ hcI
      · rw [hCE,ui _ haI,ue]; exact interiorsApart_symm (apart _ haI)
      · rw [ui _ haI,ui _ hcI]; exact sep _ haI _ hcI hn

/-- Coordinates of a concatenation: the joint is read from the prefix. -/
private def spliceVal (p : SP.Path G r) (q : SP.Path G j) (i : Fin (r+j+1)) : V :=
  if hi : i.val ≤ r then p.val ⟨i.val,by omega⟩ else q.val ⟨i.val-r,by omega⟩

private def splice (p : SP.Path G r) (q : SP.Path G j) (atJoint : p.finish = q.start)
    (cross : ∀ a l, 0 < l.val → p.val a ≠ q.val l) : SP.Path G (r+j) := by
  refine ⟨⟨spliceVal p q,?_⟩,?_⟩
  · intro i l h; apply Fin.ext
    unfold spliceVal at h
    split at h <;> split at h
    · exact congrArg (Fin.val (n := r+1)) (p.val.injective h)
    · exact (cross _ _ (by dsimp; omega) h).elim
    · exact (cross _ _ (by dsimp; omega) h.symm).elim
    · have eq := congrArg Fin.val (q.val.injective h); dsimp at eq; omega
  · intro i; change G.Adj (spliceVal p q i.castSucc) (spliceVal p q i.succ)
    by_cases h : i.val < r
    · let z : Fin r := ⟨i.val,h⟩
      have s : spliceVal p q i.castSucc = p.val z.castSucc := by
        simp only [spliceVal,Fin.val_castSucc,dif_pos h.le]; rfl
      have d : spliceVal p q i.succ = p.val z.succ := by
        simp only [spliceVal,Fin.val_succ,dif_pos (show i.val+1 ≤ r by omega)]; rfl
      rw [s,d]; exact p.prop z
    · by_cases eq : i.val = r
      · have hj : 0 < j := by omega
        have s : spliceVal p q i.castSucc = p.finish := by
          simp only [spliceVal,Fin.val_castSucc,dif_pos eq.le,SP.Path.finish]; congr 1; exact Fin.ext eq
        have d : spliceVal p q i.succ = q.val (⟨0,hj⟩ : Fin j).succ := by
          simp only [spliceVal,Fin.val_succ,dif_neg (show ¬ i.val+1 ≤ r by omega)]
          congr 1; apply Fin.ext; dsimp; omega
        rw [s,atJoint,d]; exact q.prop ⟨0,hj⟩
      · let z : Fin j := ⟨i.val-r,by omega⟩
        have s : spliceVal p q i.castSucc = q.val z.castSucc := by
          simp only [spliceVal,Fin.val_castSucc,dif_neg (show ¬ i.val ≤ r by omega)]; rfl
        have d : spliceVal p q i.succ = q.val z.succ := by
          simp only [spliceVal,Fin.val_succ,dif_neg (show ¬ i.val+1 ≤ r by omega)]
          congr 1; apply Fin.ext; dsimp [z]; omega
        rw [s,d]; exact q.prop z

private theorem splice_start (p : SP.Path G r) (q : SP.Path G j) (h c) :
    (splice p q h c).start = p.start := by
  change spliceVal p q 0 = p.start; simp [spliceVal,SP.Path.start]

private theorem splice_finish (p : SP.Path G r) (q : SP.Path G j) (h c) :
    (splice p q h c).finish = q.finish := by
  change spliceVal p q (Fin.last (r+j)) = q.finish
  cases j with
  | zero => simpa [spliceVal,SP.Path.finish,SP.Path.start,Fin.last] using h
  | succ j => simp [spliceVal,SP.Path.finish,Fin.last]

/-- One actual path per link. Only strict interior positions have to avoid
originals after the rich hop has been installed. -/
structure Completed (G : SimpleGraph V) (g : O ↪ V) (s d : E → O) (k : ℕ) where
  path : E → SP.Path G k
  start : ∀ e, (path e).start = g (s e)
  finish : ∀ e, (path e).finish = g (d e)
  fresh : ∀ e (i : Fin (k+1)), 0 < i.val → i.val < k → ∀ w, (path e).val i ≠ g w
  sep : ∀ ⦃a b : E⦄, a ≠ b → ∀ i l : Fin (k+1),
    0 < i.val → i.val < k → 0 < l.val → l.val < k → (path a).val i ≠ (path b).val l

namespace Stubs
variable {s d : E → O} [Fintype O] [Fintype E]

/-- Resolve *all* rich promises using a single fixed amplitude. The bound
may be increased, for example to the `r+j+2` convention of `AssembleLinks`.
No assumption on the number of vertices in the host; works also for `r=0`. -/
theorem complete (D : Stubs G (SP.Rich G j A) s d r) (ne : ∀ e, s e ≠ d e)
    (cap : Fintype.card O + Fintype.card E * (r+j+1) ≤ A) : Nonempty (Completed G D.orig s d (r+j)) := by
  classical
  let W := univ.map D.points
  have mem (x) : D.points x ∈ W := mem_map.mpr ⟨x,mem_univ _,rfl⟩
  have contains (e) (i) : (D.tail e).val i ∈ W := by
    cases i using Fin.cases with
    | zero => change (D.tail e).start ∈ W; rw [D.start]; exact mem _
    | succ i => rw [D.coord]; exact mem _
  have cost : W.card + (univ : Finset E).card*(j+1) ≤ A := by
    simpa [W,Nat.mul_add,Nat.add_assoc] using cap
  obtain ⟨q,good,sep⟩ := richFamily (fun e => (D.tail e).finish) (fun e => D.orig (d e))
    (fun e => flipRich (D.red e)) univ W cost
  simp only [mem_univ,forall_const] at good sep
  have join (e) : (D.tail e).finish = (q e).start := (good e).1.symm
  have cross (a b) (i : Fin (r+1)) (l : Fin (j+1)) (hl : 0 < l.val) (hj : l.val < j) :
      (D.tail a).val i ≠ (q b).val l := fun eq => (good b).2.2 l hl hj (eq ▸ contains a i)
  have cross' (e) (i : Fin (r+1)) (l : Fin (j+1)) (hl : 0 < l.val) : (D.tail e).val i ≠ (q e).val l := by
    by_cases hj : l.val < j
    · exact cross e e i l hl hj
    · have last : l = Fin.last j := Fin.ext (by simpa using (show l.val = j by omega))
      rw [last]; change _ ≠ (q e).finish; rw [(good e).2.1]
      cases i using Fin.cases with
      | zero => change (D.tail e).start ≠ _; rw [D.start]; exact D.orig.injective.ne (ne e)
      | succ i => exact D.fresh e i.succ (Nat.succ_pos _) _
  let p e := splice (D.tail e) (q e) (join e) (cross' e)
  have classify (e) (i : Fin (r+j+1)) (hi : 0 < i.val) (hj : i.val < r+j) :
      (∃ z : Fin (r+1), 0 < z.val ∧ (p e).val i = (D.tail e).val z) ∨
      ∃ z : Fin (j+1), 0 < z.val ∧ z.val < j ∧ (p e).val i = (q e).val z := by
    by_cases h : i.val ≤ r
    · exact .inl ⟨⟨i.val,by omega⟩,hi,dif_pos h⟩
    · exact .inr ⟨⟨i.val-r,by omega⟩,by dsimp; omega,by dsimp; omega,dif_neg h⟩
  refine ⟨⟨p,fun e => (splice_start ..).trans (D.start e),fun e => (splice_finish ..).trans (good e).2.1,?_,?_⟩⟩
  · intro e i hi hj w
    rcases classify e i hi hj with ⟨z,hz,eq⟩|⟨z,hz,hj,eq⟩ <;> rw [eq]
    · exact D.fresh e z hz w
    · exact fun h => (good e).2.2 z hz hj (h ▸ mem (.inl w))
  · intro a b hn i l hi hj hl hk
    rcases classify a i hi hj with ⟨z,hz,eq⟩|⟨z,hz,hz',eq⟩ <;> rw [eq] <;>
      rcases classify b l hl hk with ⟨v,hv,eq'⟩|⟨v,hv,hv',eq'⟩ <;> rw [eq']
    · exact D.sep hn z v hz hv
    · exact cross a b z v hv hv'
    · exact (cross b a v z hz hz').symm
    · exact sep a b hn z v hz hz' hv hv'
end Stubs
end
end Erdos571.OddSpine
