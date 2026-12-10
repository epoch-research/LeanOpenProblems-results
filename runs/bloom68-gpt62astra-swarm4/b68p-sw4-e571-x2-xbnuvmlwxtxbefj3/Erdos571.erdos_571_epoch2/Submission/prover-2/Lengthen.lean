import Submission.PathWords

/-! # Lengthening routes by switching and cloning

Each pair of predecessor steps provides two new edges. The two vertices to be
prepended are reserved before recursion, so the resulting word stays injective.
-/

namespace Erdos571.Routing

open Finset

variable {V : Type*}

/-- Prepending a new vertex adjacent to the start preserves word validity. -/
theorem Word.Valid.cons {G : SimpleGraph V} {l : ℕ} {p : Word V l} (hp : Word.Valid G p)
    {a : V} (ha : a ∉ Set.range p) (hadj : G.Adj a (p 0)) :
    Word.Valid G (Fin.cons a p : Word V (l + 1)) := by
  refine ⟨Fin.cons_injective_of_injective ha hp.1, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hadj
  | succ t => exact hp.2 t

/-- Add `a` at the front. The old interior avoids `a`, and `a` differs from
both old endpoints (from `x` by adjacency). The old start `x`, now a possible
interior vertex, must avoid `W`; the new start `a` need not avoid `W`. -/
theorem Fresh.prepend [DecidableEq V] {G : SimpleGraph V} {l : ℕ} {a x y : V}
    {W : Finset V} (hr : Fresh G l x y (insert a W)) (hadj : G.Adj a x)
    (hay : a ≠ y) (hxW : x ∉ W) : Fresh G (l + 1) a y W := by
  obtain ⟨p, hp, he, hf⟩ := hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have ha : a ∉ Set.range p := by
    rintro ⟨i, hi⟩
    by_cases h₀ : i = 0
    · exact hadj.ne (hi.symm.trans (congrArg p h₀))
    by_cases h₁ : i = Fin.last l
    · exact hay (hi.symm.trans (congrArg p h₁))
    exact hf a (mem_insert_self ..)
      ⟨i, Fin.pos_iff_ne_zero.mpr h₀, Fin.val_lt_last h₁, hi⟩
  refine ⟨Fin.cons a p, hp.cons ha hadj, ?_, ?_⟩
  · simp [Word.ends]
  · rintro z hz ⟨i, hi₀, hil, heq⟩
    cases i using Fin.cases with
    | zero => exact (Nat.lt_irrefl 0 hi₀)
    | succ i =>
      change p i = z at heq
      by_cases hi : i = 0
      · subst i
        exact hxW (heq.symm ▸ hz)
      · exact hf z (mem_insert_of_mem hz)
          ⟨i, Fin.pos_iff_ne_zero.mpr hi, Nat.lt_of_succ_lt_succ hil, heq⟩

/-- A word surviving `2*h + 1` levels can have its route length increased by
`2*h`, keeping its endpoints and avoiding `W` in the interior. The predecessor
capabilities suffice; no separate nesting hypothesis on `L` is used. -/
theorem fresh_lengthen (G : SimpleGraph V) {j : ℕ} (hj : 2 ≤ j)
    (L : ℕ → Finset (Word V j)) (B : ℕ)
    (hvalid : ∀ i, ∀ p ∈ L i, Word.Valid G p)
    (hswitch : ∀ i, ∀ p ∈ L (i + 1), ∀ W : Finset V, #W ≤ B →
      ∃ q ∈ L i, Word.ends q = Word.ends p ∧ ∀ z ∈ W, ¬ Word.Through q z)
    (hclone : ∀ i, ∀ p ∈ L (i + 1), ∀ W : Finset V, #W ≤ B →
      ∃ q ∈ L i, (∀ t : Fin j, q t.succ = p t.succ) ∧ q 0 ∉ W)
    (h : ℕ) (p : Word V j) (hp : p ∈ L (2 * h + 1))
    (W : Finset V) (hB : #W + 2 * h + 2 ≤ B) :
    Fresh G (j + 2 * h) (p 0) (p (Fin.last j)) W := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  induction h generalizing p W with
  | zero =>
    obtain ⟨q, hq, he, hav⟩ := hswitch 0 p hp W (by omega)
    exact ⟨q, hvalid 0 q hq, he, hav⟩
  | succ h ih =>
    -- Switch so that the first interior vertex `w` is available for the prefix.
    obtain ⟨s, hs, hes, hav⟩ := hswitch (2 * h + 2) p
      (by simpa only [Nat.mul_succ] using hp) W (by omega)
    let x := s 0
    let w := s (0 : Fin (k + 1)).succ
    let y := s (Fin.last (k + 1))
    have hsV := hvalid _ s hs
    have hxw : G.Adj x w := hsV.2 0
    have hxy : x ≠ y := hsV.1.ne (ne_of_lt (by change 0 < k + 1; omega))
    have hwy : w ≠ y := hsV.1.ne (ne_of_lt (by change 1 < k + 1; omega))
    have hwW : w ∉ W := fun hw ↦ hav w hw
      ⟨(0 : Fin (k + 1)).succ, Nat.zero_lt_one, by change 1 < k + 1; omega, rfl⟩
    -- Reserve both prefix vertices while cloning and recursively lengthening.
    let W' := insert w (insert x W)
    have hcard : #W' ≤ #W + 2 :=
      (card_insert_le w (insert x W)).trans (Nat.succ_le_succ (card_insert_le x W))
    have hB' : #W' + 2 * h + 2 ≤ B := by omega
    obtain ⟨q, hq, htail, hqW⟩ := hclone (2 * h + 1) s hs W' (by omega)
    have hqy : q (Fin.last (k + 1)) = y := htail (Fin.last k)
    have hwq : G.Adj w (q 0) := by
      have hadj := ((hvalid _ q hq).2 (0 : Fin (k + 1))).symm
      rw [htail 0] at hadj
      exact hadj
    have hr := ih (p := q) (W := W') (hp := hq) (hB := hB')
    rw [hqy] at hr
    have hrw := hr.prepend hwq hwy (fun hz ↦ hqW (mem_insert_of_mem hz))
    have hrx := hrw.prepend hxw hxy hwW
    have hx : x = p 0 := congrArg Prod.fst hes
    have hy : y = p (Fin.last (k + 1)) := congrArg Prod.snd hes
    simpa only [hx, hy, Nat.mul_succ, Nat.add_assoc] using hrx

end Erdos571.Routing
