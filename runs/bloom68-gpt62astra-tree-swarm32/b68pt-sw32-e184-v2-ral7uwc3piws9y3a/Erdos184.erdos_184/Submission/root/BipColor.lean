import Submission.InvolutionColor

/-!
# Simultaneous discrepancy bounds for two lists of ordered fibers

In a family of ordered lists of even length, pair consecutive elements.  Two such
partitions of a finite ground set give two perfect matchings, which together have a
proper two-colouring. In either family the prefix discrepancy is then at most one.
-/

namespace Erdos184

open Finset Equiv

private def listMate {E : Type*} [DecidableEq E] : List E → E → E
  | x :: y :: xs, e => if e = x then y else if e = y then x else listMate xs e
  | _, e => e

private lemma listMate_props {E : Type*} [DecidableEq E] (l : List E)
    (hn : l.Nodup) (he : Even l.length) (e : E) (he' : e ∈ l) :
    listMate l e ∈ l ∧ listMate l e ≠ e ∧ listMate l (listMate l e) = e := by
  induction l using List.twoStepInduction with
  | nil => simp at he'
  | singleton x => simp at he
  | cons_cons x y l ih _ =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨hxy, hxl⟩, hyl, hn⟩ := hn
    by_cases hx : e = x
    · subst e
      simp [listMate, Ne.symm hxy]
    by_cases hy : e = y
    · subst e
      simp [listMate, hxy, Ne.symm hxy]
    have hel : e ∈ l := by simpa [hx, hy] using he'
    have hev : Even l.length := by
      rcases he with ⟨k, hk⟩
      simp only [List.length_cons] at hk
      exact ⟨k-1, by omega⟩
    obtain ⟨hm, hm', hmm⟩ := ih hn hev hel
    have hmx : listMate l e ≠ x := fun h => hxl (h ▸ hm)
    have hmy : listMate l e ≠ y := fun h => hyl (h ▸ hm)
    simp [listMate, hx, hy, hmx, hmy, hm, hm', hmm]

private def prefixCount {E B : Type*} [LinearOrder B] (l : List E) (v : E → B)
    (t : B) (R : E → Bool) (c : Bool) : ℕ :=
  l.countP fun e => decide (v e ≤ t ∧ R e = c)

private lemma listMate_balanced {E B : Type*} [DecidableEq E] [LinearOrder B]
    (l : List E) (v : E → B) (R : E → Bool) (hn : l.Nodup) (he : Even l.length)
    (hs : l.Pairwise (fun x y => v x ≤ v y))
    (hf : ∀ e ∈ l, R (listMate l e) = !R e) :
    l.countP (fun e => decide (R e = true)) = l.countP (fun e => decide (R e = false)) ∧
    ∀ t c, prefixCount l v t R c ≤ prefixCount l v t R (!c) + 1 := by
  induction l using List.twoStepInduction with
  | nil => simp [prefixCount]
  | singleton x => simp at he
  | cons_cons x y l ih _ =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨hxy, hxl⟩, hyl, hn⟩ := hn
    have hfxy : R y = !R x := by simpa [listMate] using hf x (by simp)
    have hf' (z) (hz : z ∈ l) : R (listMate l z) = !R z := by
      have hzx : z ≠ x := fun he => hxl (he ▸ hz)
      have hzy : z ≠ y := fun he => hyl (he ▸ hz)
      simpa [listMate, hzx, hzy] using hf z (by simp [hz])
    have hev : Even l.length := by
      rcases he with ⟨k, hk⟩
      simp only [List.length_cons] at hk
      exact ⟨k-1, by omega⟩
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hs
    obtain ⟨⟨hxy', hxs'⟩, hys', hs'⟩ := hs
    obtain ⟨hcnt, hpr⟩ := ih hn hev hs' hf'
    refine ⟨?_, ?_⟩
    · simp at hcnt
      cases hx : R x <;> simp [hfxy, hx, hcnt]
    · intro t c
      by_cases hy : v y ≤ t
      · have hx := le_trans hxy' hy
        have := hpr t c
        cases h : R x <;> cases c <;> simp_all [prefixCount, List.countP_cons]
      · have hzero (c' : Bool) : prefixCount l v t R c' = 0 := by
          apply List.countP_eq_zero.mpr
          intro z hz
          simp [not_le.mpr (lt_of_lt_of_le (not_le.mp hy) (hys' z hz))]
        have hzt := hzero true
        have hzf := hzero false
        simp [prefixCount, -List.countP_eq_zero] at hzt hzf
        cases h : R x <;> cases c <;> by_cases hx : v x ≤ t <;>
          simp [prefixCount, hfxy, h, hx, hy, hzt, hzf]

open scoped Classical in
/-- The count at one fiber for a chosen colour. -/
noncomputable def fiberCount {E A : Type*} [Fintype E] (u : E → A) (R : E → Bool) (x : A)
    (c : Bool) : ℕ := (univ.filter fun e => u e = x ∧ R e = c).card

open scoped Classical in
/-- The count at or below a threshold at one fiber for a chosen colour. -/
noncomputable def fiberLeCount {E A B : Type*} [Fintype E] [LE B] (u : E → A) (v : E → B)
    (R : E → Bool) (x : A) (t : B) (c : Bool) : ℕ :=
  (univ.filter fun e => u e = x ∧ v e ≤ t ∧ R e = c).card

/-- Opposite colours have equal totals on each fiber and prefix discrepancy at most one. -/
def FiberBalance {E A B : Type*} [Fintype E] [LE B] (u : E → A) (v : E → B)
    (R : E → Bool) : Prop :=
  (∀ x, fiberCount u R x true = fiberCount u R x false) ∧
  ∀ x t c, fiberLeCount u v R x t c ≤ fiberLeCount u v R x t (!c) + 1

open scoped Classical in
private lemma exists_fiber_pairing {E A B : Type*} [Fintype E] [DecidableEq A] [LinearOrder B]
    (u : E → A) (v : E → B) (heven : ∀ x, Even (univ.filter fun e => u e = x).card) :
    ∃ p : Perm E, Function.Involutive p ∧ (∀ e, p e ≠ e) ∧
      ∀ R : E → Bool, (∀ e, R (p e) = !R e) → FiberBalance u v R := by
  classical
  let s (x : A) := univ.filter fun e => u e = x
  let l (x : A) := (s x).toList.mergeSort fun e f => decide (v e ≤ v f)
  have hmem (x : A) (e : E) : e ∈ l x ↔ u e = x := by simp [l, s]
  have hl (x : A) : (l x).Nodup := (List.mergeSort_perm ..).nodup_iff.mpr (s x).nodup_toList
  have he (x : A) : Even (l x).length := by simpa [l,s] using heven x
  have hs (x : A) : (l x).Pairwise (fun e f => v e ≤ v f) := by
    simpa [l] using List.pairwise_mergeSort (le := fun e f => decide (v e ≤ v f))
      (fun e f g h₁ h₂ => by simpa using le_trans (by simpa using h₁) (by simpa using h₂))
      (fun e f => by simpa using le_total (v e) (v f)) (s x).toList
  let pair (e : E) := listMate (l (u e)) e
  have hp (e : E) := listMate_props (l (u e)) (hl _) (he _) e ((hmem _ _).2 rfl)
  have hu (e : E) : u (pair e) = u e := (hmem ..).1 (hp e).1
  have hinv : Function.Involutive pair := fun e => by
    change listMate (l (u (pair e))) (pair e) = e
    rw [hu]
    exact (hp e).2.2
  let p := hinv.toPerm _
  refine ⟨p, hinv, fun e => (hp e).2.1, ?_⟩
  intro R hR
  have hb (x : A) := listMate_balanced (l x) v R (hl x) (he x) (hs x) (fun e he' => by
    have h : u e = x := (hmem ..).1 he'
    simpa [p, pair, Function.Involutive.toPerm, h] using hR e)
  have hlist (x : A) : (l x).toFinset = s x := by ext e; simp [hmem,s]
  have hcount (x : A) (c : Bool) : fiberCount u R x c =
      (l x).countP (fun e => decide (R e = c)) := by
    rw [← (hl x).card_eq_countP, hlist]
    unfold fiberCount s
    congr 1
    ext e
    simp
  have hcount' (x : A) (t : B) (c : Bool) : fiberLeCount u v R x t c =
      prefixCount (l x) v t R c := by
    unfold prefixCount
    rw [← (hl x).card_eq_countP, hlist]
    unfold fiberLeCount s
    congr 1
    ext e
    simp
  exact ⟨fun x => by simpa only [hcount] using (hb x).1,
    fun x t c => by simpa only [hcount'] using (hb x).2 t c⟩

open scoped Classical in
/-- With both endpoints ordered and even degrees, a bipartite edge set has an orientation
which is balanced on vertices and has neighbour-prefix discrepancies at most one. -/
theorem exists_balanced_bipcolor {E A B : Type*} [Fintype E] [LinearOrder A] [LinearOrder B]
    (a : E → A) (b : E → B)
    (ha : ∀ x, Even (univ.filter fun e => a e = x).card)
    (hb : ∀ y, Even (univ.filter fun e => b e = y).card) :
    ∃ R : E → Bool, FiberBalance a b R ∧ FiberBalance b a R := by
  obtain ⟨p, hp, hfp, hp'⟩ := exists_fiber_pairing a b ha
  obtain ⟨q, hq, hfq, hq'⟩ := exists_fiber_pairing b a hb
  obtain ⟨R, hRp, hRq⟩ := exists_bool_alternating p q hp hq hfp hfq
  exact ⟨R, hp' R hRp, hq' R hRq⟩

end Erdos184
