import Submission.TidyPath

/-! Upper bounds for anchored walks and for completions of a specified interval. -/

namespace E571.TidyProof
open Finset

variable {V : Type} (G : SimpleGraph V) [Fintype V]

open scoped Classical in
noncomputable def fromSet (n : ℕ) (x : V) : Finset (Word V n) :=
  univ.filter fun p ↦ Chain G p ∧ atPos p 0 (by omega) = x

@[simp] theorem mem_fromSet {n : ℕ} {x : V} {p : Word V n} :
    p ∈ fromSet G n x ↔ Chain G p ∧ atPos p 0 (Nat.zero_le _) = x := by
  classical
  simp [fromSet]

variable [DecidableRel G.Adj]

theorem from_bound {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (n : ℕ) (x : V) :
    (fromSet G n x).card ≤ D^n := by
  classical
  induction n generalizing x with
  | zero =>
    rw [pow_zero, card_le_one_iff]
    intro p q hp hq
    funext i
    have he : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    subst i
    exact ((mem_fromSet G).mp hp).2.trans ((mem_fromSet G).mp hq).2.symm
  | succ n ih =>
    let S := fromSet G (n+1) x
    let nx (p : Word V (n+1)) := atPos p 1 (by omega)
    have hmap (p) (hp : p ∈ S) : nx p ∈ G.neighborFinset x := by
      obtain ⟨hc,hx⟩ := (mem_fromSet G).mp hp
      exact (G.mem_neighborFinset x _).mpr (hx ▸ hc 0 (by omega))
    have hcard (y : V) (_ : y ∈ G.neighborFinset x) : (S.filter fun p ↦ nx p = y).card ≤ D^n := by
      apply le_trans _ (ih y)
      apply card_le_card_of_injOn (fun p ↦ piece p 1 n (by omega))
      · intro p hp
        obtain ⟨hp,hy⟩ := mem_filter.mp hp
        exact (mem_fromSet G).mpr ⟨((mem_fromSet G).mp hp).1.piece 1 n (by omega),hy⟩
      · intro p hp q hq he
        funext i
        by_cases h : i.val = 0
        · obtain rfl : i = 0 := Fin.ext h
          exact ((mem_fromSet G).mp (mem_filter.mp hp).1).2.trans
            ((mem_fromSet G).mp (mem_filter.mp hq).1).2.symm
        · exact eq_at_of_piece _ he i (by omega) (by have := i.isLt; omega)
    calc
      S.card ≤ D^n*(G.neighborFinset x).card := card_le_mul_card_image_of_maps_to hmap _ hcard
      _ ≤ D^n*D := Nat.mul_le_mul_left _ ((G.card_neighborFinset_eq_degree x).le.trans (hD x))
      _ = _ := (pow_succ ..).symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem reverse_chain {n : ℕ} {p : Word V n} (hp : Chain G p) : Chain G (p ∘ Fin.rev) := by
  intro i hi
  have he := (hp (n-(i+1)) (by omega)).symm
  simp only [Function.comp_apply, atPos, Fin.rev] at he ⊢
  convert he using 2 <;> (apply Fin.ext; simp)
  all_goals omega

/-- Fixing the middle interval leaves just an anchored walk backwards from its
first vertex and an anchored walk forwards from its last vertex. -/
theorem extensions {D n : ℕ} (hD : ∀ x, G.degree x ≤ D) (a j : ℕ) (h : a+j ≤ n)
    (q : Word V j) (S : Finset (Word V n)) (hS : ∀ p ∈ S, Chain G p ∧ piece p a j h = q) :
    S.card ≤ D^(n-j) := by
  classical
  let l (p : Word V n) := piece p 0 a (by omega) ∘ Fin.rev
  let r (p : Word V n) := piece p (a+j) (n-(a+j)) (by omega)
  let U := fromSet G a (atPos q 0 (by omega))
  let W := fromSet G (n-(a+j)) (atPos q j le_rfl)
  have hc : S.card ≤ (U ×ˢ W).card := by
    apply card_le_card_of_injOn (fun p ↦ (l p,r p))
    · intro p hp
      obtain ⟨hc,he⟩ := hS p hp
      apply mem_product.mpr
      dsimp only [U,W]
      rw [← he]
      constructor <;> apply (mem_fromSet G).mpr
      · refine ⟨reverse_chain G (hc.piece 0 a (by omega)),?_⟩
        simp [l,piece,atPos,Fin.rev]
      · exact ⟨hc.piece (a+j) (n-(a+j)) (by omega),rfl⟩
    · intro p hp p' hp' he
      have hl : piece p 0 a (by omega) = piece p' 0 a (by omega) := by
        funext i
        simpa [l] using congrFun (congrArg Prod.fst he) i.rev
      have hm := (hS p hp).2.trans (hS p' hp').2.symm
      funext i
      by_cases h₁ : i.val ≤ a
      · exact eq_at_of_piece _ hl i (by omega) (by omega)
      by_cases h₂ : i.val ≤ a+j
      · exact eq_at_of_piece _ hm i (by omega) h₂
      · exact eq_at_of_piece (a := a+j) (j := n-(a+j)) (by omega) (congrArg Prod.snd he) i (by omega) (by have := i.isLt; omega)
  calc
    S.card ≤ _ := hc
    _ = U.card*W.card := card_product ..
    _ ≤ D^a*D^(n-(a+j)) := Nat.mul_le_mul (from_bound G hD ..) (from_bound G hD ..)
    _ = D^(n-j) := by rw [← pow_add, show a+(n-(a+j)) = n-j by omega]

end E571.TidyProof
