import Submission.Frame

/-!
# Counting words that are walks

Deleting an end vertex of a walk has fibres bounded by the corresponding degree;
indeed every neighbor gives an extension. We use this both to extend a prescribed
piece and to count walks with a repeated vertex.
-/

namespace E571
open SimpleGraph Finset
open scoped Classical

/-- A contiguous piece of a walk is a walk. -/
theorem walk_piece {V : Type} {G : SimpleGraph V} {m o l : ℕ} {p : Word V m}
    {h : o + l ≤ m} (hp : WalkWord G p) : WalkWord G (piece p o l h) := by
  intro i
  exact hp ⟨o + i.val, by have := i.isLt; omega⟩

private theorem mem_walks_iff {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {p : Word V m} : p ∈ walks G m ↔ WalkWord G p := by simp [walks]

private def clipFirst {V : Type} {m : ℕ} (p : Word V (m+1)) : Word V m := fun i => p i.succ

private def clipLast {V : Type} {m : ℕ} (p : Word V (m+1)) : Word V m := fun i => p i.castSucc

private theorem walk_clipFirst {V : Type} {G : SimpleGraph V} {m : ℕ} {p : Word V (m+1)}
    (hp : WalkWord G p) : WalkWord G (clipFirst p) := fun i => hp i.succ

private theorem walk_clipLast {V : Type} {G : SimpleGraph V} {m : ℕ} {p : Word V (m+1)}
    (hp : WalkWord G p) : WalkWord G (clipLast p) := fun i => hp i.castSucc

private theorem walk_cons {V : Type} {G : SimpleGraph V} {m : ℕ} {q : Word V m} {a : V}
    (ha : G.Adj a (q 0)) (hq : WalkWord G q) : WalkWord G (Fin.cons a q) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa [Fin.castSucc_succ] using hq i

/-- After deletion of the first vertex, each walk `q` has exactly `degree (q 0)` preimages. -/
private theorem card_clipFirst {V : Type} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    {q : Word V m} (hq : WalkWord G q) :
    ((walks G (m+1)).filter (fun p => clipFirst p = q)).card = G.degree (q 0) := by
  change _ = (G.neighborFinset (q 0)).card
  refine card_bij (fun p _ => p 0) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpw, hpq⟩ := mem_filter.mp hp
    apply (G.mem_neighborFinset _ _).mpr
    rw [← hpq]
    exact ((mem_walks_iff.mp hpw) 0).symm
  · intro p hp r hr hpr
    have h : clipFirst p = clipFirst r := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
    funext i
    exact Fin.cases hpr (fun j => congrFun h j) i
  · intro a ha
    refine ⟨Fin.cons a q, mem_filter.mpr ⟨?_, ?_⟩, Fin.cons_zero ..⟩
    · exact mem_walks_iff.mpr (walk_cons ((G.mem_neighborFinset _ _).mp ha).symm hq)
    · funext i; exact Fin.cons_succ ..

/-- The last vertex distinguishes preimages after deletion of the last vertex. -/
private theorem card_clipLast_le {V : Type} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (q : Word V m) :
    ((walks G (m+1)).filter (fun p => clipLast p = q)).card ≤ G.degree (q (Fin.last m)) := by
  change _ ≤ (G.neighborFinset (q (Fin.last m))).card
  refine card_le_card_of_injOn (fun p : Word V (m+1) => p (Fin.last (m+1))) ?_ ?_
  · intro p hp
    obtain ⟨hpw, hpq⟩ := mem_filter.mp hp
    apply (G.mem_neighborFinset _ _).mpr
    rw [← hpq]
    exact (mem_walks_iff.mp hpw) (Fin.last m)
  · intro p hp r hr hpr
    have h : clipLast p = clipLast r := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
    funext i
    exact Fin.lastCases hpr (fun j => congrFun h j) i

private theorem card_project_le {α β : Type} [DecidableEq β] {A U : Finset α} {B : Finset β}
    (f : α → β) (hA : A ⊆ U) (hf : ∀ a ∈ A, f a ∈ B) {c : ℕ}
    (hc : ∀ b ∈ B, (U.filter (fun a => f a = b)).card ≤ c) :
    A.card ≤ c * B.card := by
  refine card_le_mul_card_image_of_maps_to hf c ?_
  intro b hb
  exact (card_le_card (filter_subset_filter _ hA)).trans (hc _ hb)

private theorem card_walks_zero {V : Type} [Fintype V] (G : SimpleGraph V) :
    (walks G 0).card = Fintype.card V := by
  have hw : walks G 0 = univ := by
    ext p
    simp [walks, WalkWord]
  rw [hw, card_univ]; simp [Word]

/-- A uniform lower degree bound gives at least `d` choices for each additional step. -/
theorem walk_card_ge {V : Type} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (hd : ∀ v, d ≤ G.degree v) (j : ℕ) :
    Fintype.card V * d ^ j ≤ (walks G j).card := by
  induction j with
  | zero => simp [card_walks_zero]
  | succ j ih =>
    calc
      _ = d * (Fintype.card V * d ^ j) := by rw [pow_succ]; ac_rfl
      _ ≤ d * (walks G j).card := Nat.mul_le_mul_left d ih
      _ ≤ _ := by
        refine mul_card_image_le_card_of_maps_to (f := clipFirst) ?_ d ?_
        · intro p hp; exact mem_walks_iff.mpr (walk_clipFirst (mem_walks_iff.mp hp))
        · intro q hq; rw [card_clipFirst G (mem_walks_iff.mp hq)]; exact hd _

/-- Extending a prescribed piece in either direction costs at most `D` per step. -/
theorem piece_extensions_le {V : Type} [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) {m : ℕ} (o l : ℕ) (h : o + l ≤ m)
    (S : Finset (Word V l)) :
    ((walks G m).filter (fun p => piece p o l h ∈ S)).card ≤ S.card * D ^ (m - l) := by
  have full {n : ℕ} (T : Finset (Word V n)) (hn : 0 + n ≤ n) :
      ((walks G n).filter (fun p => piece p 0 n hn ∈ T)).card ≤ T.card := by
    apply card_le_card
    intro p hp
    have he : piece p 0 n hn = p := by funext i; simp [piece]
    simpa only [he] using (mem_filter.mp hp).2
  induction m generalizing o l with
  | zero =>
    obtain rfl : o = 0 := by omega
    obtain rfl : l = 0 := by omega
    simpa using full S h
  | succ m ih =>
    by_cases hl : l = m+1
    · subst l
      obtain rfl : o = 0 := by omega
      simpa using full S h
    · have hl' : l ≤ m := by omega
      calc
        _ ≤ D * (S.card * D ^ (m-l)) := by
          cases o with
          | zero =>
            have h' : 0 + l ≤ m := by omega
            refine (card_project_le clipLast (filter_subset _ _) (B := (walks G m).filter
              (fun p => piece p 0 l h' ∈ S)) ?_ ?_).trans (Nat.mul_le_mul_left D (ih 0 l h' S))
            · intro p hp
              obtain ⟨hw, hs⟩ := mem_filter.mp hp
              exact mem_filter.mpr ⟨mem_walks_iff.mpr (walk_clipLast (mem_walks_iff.mp hw)), hs⟩
            · intro q _; exact (card_clipLast_le G q).trans (hD _)
          | succ o =>
            have h' : o + l ≤ m := by omega
            refine (card_project_le clipFirst (filter_subset _ _) (B := (walks G m).filter
              (fun p => piece p o l h' ∈ S)) ?_ ?_).trans (Nat.mul_le_mul_left D (ih o l h' S))
            · intro p hp
              obtain ⟨hw, hs⟩ := mem_filter.mp hp
              have he : piece (clipFirst p) o l h' = piece p (o+1) l h := by
                funext i; simp [piece, clipFirst, Nat.succ_add]
              exact mem_filter.mpr ⟨mem_walks_iff.mpr (walk_clipFirst (mem_walks_iff.mp hw)), he ▸ hs⟩
            · intro q hq
              rw [card_clipFirst G (mem_walks_iff.mp (mem_filter.mp hq).1)]
              exact hD _
        _ = _ := by rw [show m+1-l = (m-l)+1 by omega, pow_succ]; ac_rfl

/-- At most `D^j` walks of length `j` start at any given vertex. -/
theorem walk_from_le {V : Type} [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) (j : ℕ) (x : V) :
    ((walks G j).filter (fun p => p 0 = x)).card ≤ D ^ j := by
  simpa [piece, funext_iff] using
    piece_extensions_le G hD (m := j) 0 0 (by omega) ({fun _ => x} : Finset (Word V 0))

private theorem walk_card_le {V : Type} [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) (m : ℕ) : (walks G m).card ≤ Fintype.card V * D ^ m := by
  simpa only [card_univ, Nat.mul_comm (D ^ m)] using card_le_mul_card_image_of_maps_to
    (f := fun p : Word V m => p 0) (s := walks G m) (t := univ) (fun _ _ => mem_univ _)
    (D ^ m) (fun x _ => walk_from_le G hD m x)

/-- In a positive-length closed piece the last vertex is forced by the first. -/
private theorem card_closed_le {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ((walks G (r+1)).filter (fun p => p 0 = p (Fin.last (r+1)))).card ≤ (walks G r).card := by
  refine card_le_card_of_injOn clipLast ?_ ?_
  · intro p hp; exact mem_walks_iff.mpr (walk_clipLast (mem_walks_iff.mp (mem_filter.mp hp).1))
  · intro p hp q hq hpq
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun hpq j) i
    exact (mem_filter.mp hp).2.symm.trans ((congrFun hpq 0).trans (mem_filter.mp hq).2)

/-- A specified collision costs one power of the degree, by deleting the last
vertex of the closed piece between the two specified positions. -/
private theorem walk_repeat_at_le {V : Type} [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) {m : ℕ} (i j : Fin (m+1)) (hij : i < j) :
    ((walks G m).filter (fun p => p i = p j)).card ≤ Fintype.card V * D ^ (m-1) := by
  let r := j.val - i.val - 1
  have hr : i.val + (r+1) = j.val := by dsimp [r]; omega
  have h : i.val + (r+1) ≤ m := by have := j.isLt; omega
  let S := (walks G (r+1)).filter (fun p => p 0 = p (Fin.last (r+1)))
  calc
    _ ≤ ((walks G m).filter (fun p => piece p i.val (r+1) h ∈ S)).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hw, he⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨hw, mem_filter.mpr ⟨mem_walks_iff.mpr (walk_piece (mem_walks_iff.mp hw)), ?_⟩⟩
      simpa [piece, hr] using he
    _ ≤ S.card * D ^ (m-(r+1)) := piece_extensions_le G hD i.val (r+1) h S
    _ ≤ (Fintype.card V * D^r) * D ^ (m-(r+1)) :=
      Nat.mul_le_mul_right _ ((card_closed_le G r).trans (walk_card_le G hD r))
    _ = _ := by rw [Nat.mul_assoc, ← pow_add, show r + (m-(r+1)) = m-1 by omega]

/-- Union bound over the ordered positions of a repeated vertex. -/
theorem noninjective_walks_le {V : Type} [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) (m : ℕ) :
    ((walks G m).filter (fun p => ¬ Function.Injective p)).card ≤
      (m + 1) ^ 2 * Fintype.card V * D ^ (m - 1) := by
  let J := (univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)
  let C (ij : Fin (m+1) × Fin (m+1)) := (walks G m).filter (fun p => p ij.1 = p ij.2)
  have hcover : ((walks G m).filter (fun p => ¬ Function.Injective p)) ⊆ J.biUnion C := by
    intro p hp
    obtain ⟨hw, hn⟩ := mem_filter.mp hp
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i, j, he, hne⟩ := hn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mem_biUnion.mpr ⟨(i,j), by simp [J, hlt], mem_filter.mpr ⟨hw, he⟩⟩
    · exact mem_biUnion.mpr ⟨(j,i), by simp [J, hgt], mem_filter.mpr ⟨hw, he.symm⟩⟩
  have hJ : J.card ≤ (m+1)^2 := by
    simpa [pow_two] using (card_filter_le _ _ : J.card ≤ univ.card)
  calc
    _ ≤ (J.biUnion C).card := card_le_card hcover
    _ ≤ ∑ ij ∈ J, (C ij).card := card_biUnion_le
    _ ≤ ∑ _ij ∈ J, Fintype.card V * D ^ (m-1) := sum_le_sum (fun ij hij =>
      walk_repeat_at_le G hD ij.1 ij.2 (mem_filter.mp hij).2)
    _ = J.card * (Fintype.card V * D ^ (m-1)) := by simp
    _ ≤ (m+1)^2 * (Fintype.card V * D ^ (m-1)) := Nat.mul_le_mul_right _ hJ
    _ = _ := by rw [Nat.mul_assoc]


end E571
