import Submission.Defs
import Submission.ER
import Submission.Fan

/-! # Row-star lifting on a lexicographic splitting tree -/

namespace EZ595

section Cuts
variable {I A : Type} [LinearOrder I] [LinearOrder A] {x y z : I → A} {i j : I}

private theorem row_split_unique (h : Split x y i) (h' : Split x y j) : i = j := by
  rcases lt_trichotomy i j with hij | hEq | hji
  · exact False.elim (h.2.ne (h'.1 _ hij))
  · exact hEq
  · exact False.elim (h'.2.ne (h.1 _ hji))

private theorem row_split_left (h : Split x y i) (h' : Split y z j) (hij : i < j) :
    Split x z i := by
  refine ⟨fun k hk ↦ (h.1 _ hk).trans (h'.1 _ (hk.trans hij)), ?_⟩
  exact (h'.1 i hij) ▸ h.2

private theorem row_split_right (h : Split x y i) (h' : Split y z j) (hji : j < i) :
    Split x z j := by
  refine ⟨fun k hk ↦ (h.1 _ (hk.trans hji)).trans (h'.1 _ hk), ?_⟩
  exact (h.1 j hji).symm ▸ h'.2

private noncomputable def rowCut [Nonempty I] (x y : I → A) : I := by
  classical
  exact if h : ∃ i, Split x y i then h.choose else Classical.ofNonempty

private theorem rowCut_eq [Nonempty I] (h : Split x y i) : rowCut x y = i := by
  classical
  have he : ∃ k, Split x y k := ⟨i,h⟩
  simpa only [rowCut, dif_pos he] using row_split_unique he.choose_spec h
end Cuts

/-- A prescribed ordered family of row slots can be realized after uniformizing all its
colors. Along a transitive triangle with unequal first two keys the two outgoing rows
at the first vertex have the same owner. -/
theorem row_exists (K S C J : Type) [Nonempty K] [Nonempty S] [Nonempty C] [Nonempty J]
    [LinearOrder J] [WellFoundedLT J] (base : S → K) (leaf : S → K → Prop) :
    Nonempty (Row K S C J base leaf) := by
  classical
  obtain ⟨B, bNe, bOrd, bWell, partition⟩ := ER595.partition 1 (S → K → C) J
  obtain ⟨sOrd, sWell⟩ := exists_wellFoundedLT S
  let I := B ×ₗ S
  let slot (i : I) : S := (ofLex i).2
  obtain ⟨A, aOrd, aNe, fan⟩ := fan_exists I (K → K → C)
  let V := (I → A) × K
  let D (p q : V) : Prop := ∃ i, Split p.1 q.1 i ∧ p.2 = base (slot i) ∧ leaf (slot i) q.2
  let own (p q : V) : S := slot (rowCut p.1 q.1)
  refine ⟨{ V := V, key := Prod.snd, edge := D, owner := own, source := ?_, target := ?_,
            common := ?_, realize := ?_ }⟩
  · rintro p q ⟨i, hi, hp, _⟩
    simpa only [own, rowCut_eq hi] using hp
  · rintro p q ⟨i, hi, _, hq⟩
    simpa only [own, rowCut_eq hi] using hq
  · rintro p q r ⟨i, hi, hp, _⟩ ⟨j, hj, hq, _⟩ ⟨k, hk, hp', _⟩ hpq
    change p.2 ≠ q.2 at hpq
    dsimp only [own]
    rw [rowCut_eq hi, rowCut_eq hk]
    rcases lt_trichotomy i j with hij | hEq | hji
    · exact congrArg slot (row_split_unique (row_split_left hi hj hij) hk)
    · subst j; exact False.elim (hpq (hp.trans hq.symm))
    · have hjk := row_split_unique (row_split_right hi hj hji) hk
      subst k
      exact False.elim (hpq (hp'.trans hq.symm))
  · intro color
    let tab (x y : I → A) (k l : K) : C := color (x,k) (y,l)
    obtain ⟨x, b, _, hx⟩ := fan tab
    let g (q : B) (s : S) (k : K) : C := tab (x (toLex (q,s))) b (base s) k
    obtain ⟨e, he, f, hf⟩ := partition (fun p ↦ g (p 0))
    have hfixed (i : J) : g (e i) = f := by
      let p : Fin 1 → J := fun _ ↦ i
      have hm : StrictMono p := by intro a d had; exact False.elim (had.ne (Subsingleton.elim _ _))
      exact hf p hm
    refine ⟨f, fun t ↦ ?_⟩
    let level (i : J) : I := toLex (e i,t i)
    let pts (i : J) : V := (x (level i), base (t i))
    refine ⟨pts, fun _ ↦ rfl, fun i j hij ↦ ?_⟩
    have hlt : level i < level j := Prod.Lex.left _ _ (he hij)
    obtain ⟨hs, hc⟩ := hx _ _ hlt
    constructor
    · constructor
      · rintro ⟨k, hk, _, hy⟩
        have hki : k = level i := row_split_unique hk hs
        subst k; exact hy
      · intro h
        exact ⟨level i, hs, rfl, h⟩
    · exact (congrFun (congrFun hc (base (t i))) (base (t j))).trans
        (congrFun (congrFun (hfixed i) (t i)) (base (t j)))

end EZ595
