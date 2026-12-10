import Submission.WindingLocal
import Submission.BipColor

/-! Construction of an alternating transition permutation with bounded descents. -/
namespace Erdos184.Winding
open Finset

/-- A marked version of the one-descent matching, where the ordering label need only
be one-to-one on each of the two classes, not everywhere. -/
private theorem goodPiece {E B : Type*} [LinearOrder B] (I O : Finset E) (v : E → B)
    (hI : Set.InjOn v (I : Set E)) (hO : Set.InjOn v (O : Set E))
    (hc : I.card = O.card)
    (hcut : ∀ t, (O.filter (fun i => v i ≤ t)).card ≤ (I.filter (fun i => v i ≤ t)).card + 1) :
    ∃ g : E → E, Set.MapsTo g I O ∧ Set.InjOn g I ∧
      ∀ i ∈ I, ∀ j ∈ I, v (g i) < v i → v (g j) < v j → i = j := by
  classical
  have hc' : (I.image v).card = (O.image v).card := by
    simpa [card_image_of_injOn hI, card_image_of_injOn hO] using hc
  have hcut' (t : B) : ((O.image v).filter (· ≤ t)).card ≤
      ((I.image v).filter (· ≤ t)).card + 1 := by
    simpa only [filter_image, card_image_of_injOn (hO.mono (filter_subset _ _)),
      card_image_of_injOn (hI.mono (filter_subset _ _))] using hcut t
  obtain ⟨f, hf⟩ := exists_matching_one_descent (I.image v) (O.image v) hc' hcut'
  let mark (x : E) (h : x ∈ I) : I.image v := ⟨v x, mem_image_of_mem v h⟩
  have preim (y : O.image v) : ∃ z ∈ O, v z = y.val := mem_image.mp y.prop
  choose repr mem_repr label using preim
  let g (x : E) := if h : x ∈ I then repr (f (mark x h)) else x
  have g_mem (x : E) (h : x ∈ I) : g x ∈ O := by simpa [g, h] using mem_repr (f (mark x h))
  have g_label (x : E) (h : x ∈ I) : v (g x) = (f (mark x h)).val := by
    simpa [g, h] using label (f (mark x h))
  refine ⟨g, fun x hx => g_mem x hx, ?_, ?_⟩
  · intro x hx y hy hxy
    apply hI hx hy
    apply congrArg Subtype.val (f.injective ?_ : mark x hx = mark y hy)
    apply Subtype.ext
    rw [← g_label x hx, ← g_label y hy, hxy]
  · intro x hx y hy h1 h2
    rw [g_label x hx] at h1
    rw [g_label y hy] at h2
    apply hI hx hy
    have e : mark x hx = mark y hy := card_le_one_iff.mp hf
      (mem_filter.mpr ⟨mem_univ _, h1⟩) (mem_filter.mpr ⟨mem_univ _, h2⟩)
    exact congrArg Subtype.val e

/-- Match a specified color to the opposite color in each fibre independently. -/
private theorem chooseSide {E A B : Type*} [Fintype E] [LinearOrder A] [LinearOrder B]
    (u : E → A) (v : E → B) (hij : Function.Injective (fun i : E => (u i, v i)))
    (R : E → Bool) (c : Bool) (hbal : FiberBalance u v R) :
    ∃ g : E → E,
      (∀ i, R i = c → u (g i) = u i ∧ R (g i) = !c) ∧
      (∀ i j, R i = c → R j = c → g i = g j → i = j) ∧
      (∀ i j, R i = c → R j = c → u i = u j → v (g i) < v i → v (g j) < v j → i = j) := by
  classical
  let S (x : A) (d : Bool) : Finset E := univ.filter (fun e => u e = x ∧ R e = d)
  have memS (x d e) : e ∈ S x d ↔ u e = x ∧ R e = d := by simp [S]
  have injS (x d) : Set.InjOn v ↑(S x d) := by
    intro i hi j hj he
    exact hij (Prod.ext (((memS _ _ _).mp hi).1.trans ((memS _ _ _).mp hj).1.symm) he)
  have hc (x : A) : (S x c).card = (S x (!c)).card := by
    have hcount (d : Bool) : (S x d).card = fiberCount u R x d := by
      unfold fiberCount
      congr 1
      ext z; simp [S]
    rw [hcount, hcount]
    cases c with
    | false => exact (hbal.1 x).symm
    | true => exact hbal.1 x
  have hpref (x : A) (t : B) :
      ((S x (!c)).filter (fun e => v e ≤ t)).card ≤ ((S x c).filter (fun e => v e ≤ t)).card + 1 := by
    simpa only [S, filter_filter, and_assoc, fiberLeCount, and_left_comm, and_comm,
      Bool.not_not] using hbal.2 x t (!c)
  have piece (x : A) := goodPiece (S x c) (S x (!c)) v (injS _ _) (injS _ _) (hc x) (hpref x)
  choose k hm hi hdesc using piece
  let g (i : E) := k (u i) i
  have hs {i : E} (h : R i = c) : i ∈ S (u i) c := (memS _ _ _).mpr ⟨rfl, h⟩
  have hgm (i : E) (h : R i = c) : u (g i) = u i ∧ R (g i) = !c :=
    (memS _ _ _).mp (hm _ (hs h))
  refine ⟨g, hgm, ?_, ?_⟩
  · intro i j hii hjj he
    have hxy := (hgm i hii).1.symm.trans ((congrArg u he).trans (hgm j hjj).1)
    have hj' := hs hjj
    unfold g at he
    rw [← hxy] at he hj'
    exact hi _ (hs hii) hj' he
  · intro i j hii hjj he hd hd'
    have hj' := hs hjj
    unfold g at hd hd'
    rw [← he] at hd' hj'
    exact hdesc _ i (hs hii) j hj' hd hd'

/-- Balanced fibers give a permutation that follows the oriented heads and alternates
colors. Initially there is at most one descending turn per vertex. -/
theorem exists_transition_loc {E A B : Type*} [Fintype E] [Fintype A] [Fintype B]
    [LinearOrder A] [LinearOrder B] (a : E → A) (b : E → B)
    (hij : Function.Injective (fun e : E => (a e, b e))) (R : E → Bool)
    (ha : FiberBalance a b R) (hb : FiberBalance b a R) :
    ∃ p : Equiv.Perm E, (∀ e, R (p e) = !R e) ∧
      (∀ e, if R e then b (p e) = b e else a (p e) = a e) ∧
      (univ.filter fun e => if R e then a (p e) < a e else b (p e) < b e).card
        ≤ Fintype.card A + Fintype.card B ∧
      (∀ x : A, (univ.filter fun e => R e = false ∧ a e = x ∧ b (p e) < b e).card ≤ 1) ∧
      (∀ y : B, (univ.filter fun e => R e = true ∧ b e = y ∧ a (p e) < a e).card ≤ 1) := by
  classical
  have hji : Function.Injective (fun i : E => (b i, a i)) := by
    intro i j h
    exact hij (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  obtain ⟨g, hgm, hgi, hgd⟩ := chooseSide a b hij R false ha
  obtain ⟨f, hfm, hfi, hfd⟩ := chooseSide b a hji R true hb
  let k (e : E) := if R e then f e else g e
  have kc (i : E) : R (k i) = !R i := by
    cases h : R i <;> simpa only [k, h, Bool.false_eq_true, if_false, if_true] using
      (by first | exact (hgm i h).2 | exact (hfm i h).2 : R _ = !_)
  have ki : Function.Injective k := by
    intro i j he
    have eqc : R i = R j := by
      have hc := congrArg R he
      rw [kc, kc] at hc
      cases hi : R i <;> cases hj : R j <;> simp_all
    cases h : R i
    · have h' := eqc.symm.trans h
      exact hgi i j h h' (by simpa [k,h,h'] using he)
    · have h' := eqc.symm.trans h
      exact hfi i j h h' (by simpa [k,h,h'] using he)
  let p := Equiv.ofBijective k ⟨ki, Finite.surjective_of_injective ki⟩
  refine ⟨p, kc, ?_, ?_, ?_, ?_⟩
  · intro i
    change if R i then b (k i) = b i else a (k i) = a i
    cases h : R i
    · simpa [k,h] using (hgm i h).1
    · simpa [k,h] using (hfm i h).1
  · let head (e : E) : A ⊕ B := if R e then .inr (b e) else .inl (a e)
    let D := univ.filter fun e => if R e then a (p e) < a e else b (p e) < b e
    have hinj : Set.InjOn head (D : Set E) := by
      intro i hi j hj he
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      change (if R i then a (k i) < a i else b (k i) < b i) at hi'
      change (if R j then a (k j) < a j else b (k j) < b j) at hj'
      cases hc : R i <;> cases hc' : R j <;> simp [head, hc, hc'] at he
      · exact hgd i j hc hc' he (by simpa [k, hc] using hi') (by simpa [k, hc'] using hj')
      · exact hfd i j hc hc' he (by simpa [k, hc] using hi') (by simpa [k, hc'] using hj')
    simpa only [card_univ, Fintype.card_sum] using
      card_le_card_of_injOn (s := D) (t := univ) head (fun _ _ => mem_univ _) hinj
  · intro x
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨ci, ai, di⟩ := (mem_filter.mp hi).2
    obtain ⟨cj, aj, dj⟩ := (mem_filter.mp hj).2
    change b (k i) < b i at di
    change b (k j) < b j at dj
    exact hgd i j ci cj (ai.trans aj.symm) (by simpa [k, ci] using di) (by simpa [k, cj] using dj)
  · intro y
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨ci, bi, di⟩ := (mem_filter.mp hi).2
    obtain ⟨cj, bj, dj⟩ := (mem_filter.mp hj).2
    change a (k i) < a i at di
    change a (k j) < a j at dj
    exact hfd i j ci cj (bi.trans bj.symm) (by simpa [k, ci] using di) (by simpa [k, cj] using dj)

/-- The total descent bound. -/
theorem exists_transition {E A B : Type*} [Fintype E] [Fintype A] [Fintype B]
    [LinearOrder A] [LinearOrder B] (a : E → A) (b : E → B)
    (hij : Function.Injective (fun e : E => (a e, b e))) (R : E → Bool)
    (ha : FiberBalance a b R) (hb : FiberBalance b a R) :
    ∃ p : Equiv.Perm E, (∀ e, R (p e) = !R e) ∧
      (∀ e, if R e then b (p e) = b e else a (p e) = a e) ∧
      (univ.filter fun e => if R e then a (p e) < a e else b (p e) < b e).card
        ≤ Fintype.card A + Fintype.card B := by
  obtain ⟨p, alt, inc, bound, _⟩ := exists_transition_loc a b hij R ha hb
  exact ⟨p, alt, inc, bound⟩

end Erdos184.Winding
