import Submission.BranchInterfaces
import Submission.BranchLinkThinning

/-! Extract the tip-pair relation of a packed link family and lift a copy of
an ordinary bipartite pattern, in either orientation, to anchored paths. -/

noncomputable section
namespace Erdos571.Branch

open Finset

namespace LinkAux

variable {P Q E V : Type} {G : SimpleGraph V} {h : ℕ}

/-- Exchange the two apex/branch parts and reverse each private interior. -/
private def flipBV : BV P Q E h → BV Q P E h
  | .a => .b
  | .b => .a
  | .left p => .right p
  | .right q => .left q
  | .mid e i => .mid e i.rev

private lemma flipBV_injective : Function.Injective (flipBV : BV P Q E h → BV Q P E h) := by
  have inv (x : BV P Q E h) : flipBV (flipBV x) = x := by cases x <;> simp [flipBV]
  exact Function.LeftInverse.injective inv

private lemma flip_route (l : E → P) (r : E → Q) (e : E) (i : Fin (h+2)) :
    flipBV (route l r e i) = route r l e i.rev := by
  cases i using Fin.cases with
  | zero => simp [route, flipBV]
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      change flipBV (route l r e (Fin.last (h+1))) = route r l e (Fin.last (h+1)).rev
      simp [route, flipBV]
    | cast j => simp [route, flipBV, Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ]

private lemma unswap (l : E → P) (r : E → Q) (H : Anchored G r l h) : Anchored G l r h := by
  obtain ⟨f, hQ, hP, ha⟩ := H
  let flip : BV P Q E h ↪ BV Q P E h := ⟨flipBV, flipBV_injective⟩
  refine ⟨flip.trans f, hP, hQ, fun e i => ?_⟩
  change G.Adj (f (flipBV (route l r e i.castSucc))) (f (flipBV (route l r e i.succ)))
  rw [flip_route, flip_route, Fin.rev_castSucc, Fin.rev_succ]
  exact (ha e i.rev).symm

namespace Packed

variable (F : Packed G h)

open scoped Classical in
private def lefts := F.words.image tipL
open scoped Classical in
private def rights := F.words.image tipR

open scoped Classical in
private def pair (w : F.words) : F.lefts × F.rights :=
  (⟨tipL w.val, mem_image_of_mem _ w.property⟩, ⟨tipR w.val, mem_image_of_mem _ w.property⟩)

open scoped Classical in
private def pairs : Finset (F.lefts × F.rights) := univ.image F.pair

private lemma card_pairs : F.pairs.card = F.words.card := by
  classical
  have inj : Function.Injective F.pair := by
    intro u v he
    apply Subtype.ext (F.separate u u.property v v.property (.inl ⟨?_, ?_⟩))
    · exact congrArg (fun t : F.lefts × F.rights => t.1.val) he.symm
    · exact congrArg (fun t : F.lefts × F.rights => t.2.val) he.symm
  rw [pairs, card_image_of_injective _ inj, card_univ, Fintype.card_coe]

private lemma left_spec (x : F.lefts) : G.Adj F.a x.val ∧ (F.color x.val).val = 1 := by
  classical
  obtain ⟨w, hw, he⟩ := mem_image.mp x.property
  rw [← he, ← (F.path w hw).2.1]
  exact ⟨(F.path w hw).1.2 0, congrArg Fin.val (F.colored w hw ⟨1, by omega⟩)⟩

private lemma right_spec (y : F.rights) : G.Adj F.b y.val ∧ (F.color y.val).val = h+2 := by
  classical
  obtain ⟨w, hw, he⟩ := mem_image.mp y.property
  rw [← he, ← (F.path w hw).2.2]
  exact ⟨((F.path w hw).1.2 (Fin.last (h+2))).symm,
    congrArg Fin.val (F.colored w hw ⟨h+2, by omega⟩)⟩

/-- Numeric positions of the five kinds of embedded vertices. -/
private def position : BV P Q E h → ℕ
  | .a => 0
  | .b => h+3
  | .left _ => 1
  | .right _ => h+2
  | .mid _ i => i.val+2

/-- Realize each edge by its chosen word. The two end tips need not be
private: their embeddings come from the two branch parts, not the edges. -/
private theorem realize (l : E → P) (r : E → Q) (u : P ↪ F.lefts) (v : Q ↪ F.rights)
    (w : E → F.words) (hinj : Function.Injective w) (hw : ∀ e, F.pair (w e) = (u (l e), v (r e))) :
    Anchored G l r h := by
  let f : BV P Q E h → V
    | .a => F.a
    | .b => F.b
    | .left p => (u p).val
    | .right q => (v q).val
    | .mid e i => inside (w e).val i
  have tag (x : BV P Q E h) : (F.color (f x)).val = position x := by
    obtain ⟨t, ht⟩ := F.nonempty
    cases x with
    | a => change (F.color F.a).val = 0; rw [← (F.path t ht).2.1]; exact congrArg Fin.val (F.colored t ht 0)
    | b => change (F.color F.b).val = h+3; rw [← (F.path t ht).2.2]; exact congrArg Fin.val (F.colored t ht _)
    | left p => exact (F.left_spec (u p)).2
    | right q => exact (F.right_spec (v q)).2
    | mid e i => exact congrArg Fin.val (F.colored _ (w e).property ⟨i.val+2, by omega⟩)
  have hf : Function.Injective f := by
    intro x y he
    have ht := (tag x).symm.trans ((congrArg (fun z => (F.color z).val) he).trans (tag y))
    cases x <;> cases y <;> simp only [position] at ht
    case a.a | b.b => rfl
    case left.left =>
      congr 1
      exact u.injective (Subtype.ext he)
    case right.right =>
      congr 1
      exact v.injective (Subtype.ext he)
    case mid.mid e i d j =>
      have hij : i = j := Fin.ext (by omega)
      subst j
      have hed : e = d := hinj (Subtype.ext (F.separate _ (w e).property _ (w d).property (.inr ⟨i, he.symm⟩)))
      rw [hed]
    all_goals exfalso; omega
  have readRoute (e : E) (i : Fin (h+2)) : f (route l r e i) = (w e).val ⟨i.val+1, by omega⟩ := by
    cases i using Fin.cases with
    | zero =>
      exact congrArg (fun t : F.lefts × F.rights => t.1.val) (hw e).symm
    | succ i =>
      cases i using Fin.lastCases with
      | last =>
        simp only [route, Fin.cons_succ, Fin.snoc_last]
        exact congrArg (fun t : F.lefts × F.rights => t.2.val) (hw e).symm
      | cast j => simp only [route, Fin.cons_succ, Fin.snoc_castSucc]; rfl
  refine ⟨⟨f, hf⟩, fun p => (F.left_spec (u p)).1, fun q => (F.right_spec (v q)).1, fun e i => ?_⟩
  change G.Adj (f (route l r e i.castSucc)) (f (route l r e i.succ))
  rw [readRoute, readRoute]
  exact (F.path _ (w e).property).1.2 ⟨i.val+1, by omega⟩

/-- Match the tip pairs to words. Simplicity of the ordinary pattern makes
the resulting edge-to-word assignment injective. -/
private theorem forward (l : E → P) (r : E → Q) (hlr : Function.Injective (fun e => (l e,r e)))
    (u : P ↪ F.lefts) (v : Q ↪ F.rights) (ha : ∀ e, (u (l e),v (r e)) ∈ F.pairs) : Anchored G l r h := by
  classical
  have chooseWord (e : E) : ∃ w : F.words, F.pair w = (u (l e),v (r e)) := by
    simpa [pairs] using ha e
  choose w hw using chooseWord
  refine F.realize l r u v w ?_ hw
  intro e d hed
  have hp := (hw e).symm.trans ((congrArg F.pair hed).trans (hw d))
  exact hlr (Prod.ext (u.injective (congrArg Prod.fst hp)) (v.injective (congrArg Prod.snd hp)))

private theorem lift (l : E → P) (r : E → Q) (hlr : Function.Injective (fun e => (l e,r e)))
    (met : Meets l r (fun x y => (x,y) ∈ F.pairs)) : Anchored G l r h := by
  rcases met with ⟨u,v,hp⟩ | ⟨u,v,hp⟩
  · exact F.forward l r hlr u v hp
  · exact unswap l r (F.forward r l (fun _ _ he => hlr (congrArg Prod.swap he)) v u hp)

end Packed

private theorem card_le_of_adj [Fintype V] {D : ℕ} (bound : Bounded G D) (x : V) (Z : Finset V)
    (near : ∀ z : Z, G.Adj x z.val) : Fintype.card Z ≤ D := by
  classical
  calc
    Fintype.card Z ≤ Fintype.card (G.neighborSet x) :=
      Fintype.card_le_of_injective (fun z : Z => (⟨z.val, near z⟩ : G.neighborSet x))
        (fun _ _ he => Subtype.ext (congrArg (fun s : G.neighborSet x => s.val) he))
    _ = degree G x := by rw [degree, Nat.card_eq_fintype_card]
    _ ≤ D := bound x

end LinkAux

open LinkAux in
/-- A uniformly dense tip-pair relation whose bipartite patterns lift to
anchored subdivisions, including patterns meeting the relation in reverse. -/
theorem linkLaw : LinkLaw := by
  intro h B
  refine ⟨B * (h+4)^(h+4) * ((h+1)*B), ?_⟩
  intro V _ G D hD bound links
  obtain ⟨F, hsize⟩ := packed_of_links hD links
  refine ⟨F.lefts, F.rights, inferInstance, inferInstance, F.pairs, ?_, ?_, ?_, ?_⟩
  · exact card_le_of_adj bound F.a _ (fun x => (F.left_spec x).1)
  · exact card_le_of_adj bound F.b _ (fun y => (F.right_spec y).1)
  · rw [F.card_pairs]; exact hsize
  · intro P Q E _ _ _ l r hlr met
    exact F.lift l r hlr met

end Erdos571.Branch
