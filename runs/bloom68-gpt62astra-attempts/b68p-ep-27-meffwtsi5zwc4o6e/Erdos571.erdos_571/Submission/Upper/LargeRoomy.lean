import Submission.Upper.LargeCounting

/-! How the density of clean walk pairs controls the weighted number of
non-roomy endpoints. -/
namespace TuranLift.LargeProof
open Finset Function

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k m : ℕ} {x y : V}

theorem walk_spec {p : Fin (k+1) → V} (hp : p ∈ walks G k x y) :
    WalkOK G p ∧ p 0 = x ∧ p (Fin.last k) = y := by
  classical exact (mem_filter.mp hp).2

theorem roomy_flip (hr : Roomy G k x y m) : Roomy G k y x m := by
  classical
  intro S hS
  obtain ⟨p, hp, hi, ha⟩ := hr S hS
  obtain ⟨hw, h0, hlast⟩ := walk_spec hp
  refine ⟨p ∘ Fin.rev, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, hi.comp Fin.rev_injective, ?_⟩
  · intro i
    simpa only [comp_apply, Fin.rev_castSucc, Fin.rev_succ] using (hw i.rev).symm
  · simpa only [comp_apply, Fin.rev_zero] using hlast
  · simpa only [comp_apply, Fin.rev_last] using h0
  · intro i hi0 hiL
    exact ha i.rev (Fin.rev_ne_iff.mpr (by simpa only [Fin.rev_zero] using hiL))
      (Fin.rev_ne_iff.mpr (by simpa only [Fin.rev_last] using hi0))

/-- Disjoint interiors mean that a set of size at most `m` cannot block all
`m+2` options. Each bridge is simple because it forms a clean pair with another. -/
theorem roomy_of_clean (u : Fin (m+2) → walks G k x y)
    (hu : ∀ i j, i ≠ j → Clean (u i).val (u j).val) : Roomy G k x y m := by
  classical
  have simple (i : Fin (m+2)) : Injective (u i).val := by
    obtain ⟨j, hji⟩ := exists_ne i
    exact (hu i j hji.symm).1
  intro S hS
  by_contra none
  have blocked (i : Fin (m+2)) : ∃ l, l ≠ 0 ∧ l ≠ Fin.last k ∧ (u i).val l ∈ S := by
    by_contra! free
    exact none ⟨(u i).val, (u i).property, simple i, free⟩
  choose l l0 lL hl using blocked
  let hit (i : Fin (m+2)) : S := ⟨(u i).val (l i), hl i⟩
  have hi : Injective hit := by
    intro i j e
    by_contra hne
    exact ((hu i j hne).2.2 (l i) (l j) (congrArg Subtype.val e)).2.elim (l0 i) (lL i)
  have hc : m+2 ≤ S.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective hit hi
  omega

noncomputable abbrev badAt (G : SimpleGraph V) (k : ℕ) (x y : V) : ℕ :=
  (pairs (walks G k x y) fun p q => ¬Clean p q).card

theorem bad_eq_sum (G : SimpleGraph V) (k : ℕ) : bad G k = ∑ x, ∑ y, badAt G k x y := by
  classical
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply congrArg Finset.card
  ext pq
  simp only [pairs, mem_filter]

private theorem roomy_of_sparse (h : (m+2)^2 * badAt G k x y < (walks G k x y).card^2) :
    Roomy G k x y m := by
  classical
  obtain ⟨u, hu, _⟩ := avoid_pairs_edges (I := Fin (m+2)) (T := Empty) (walks G k x y)
    Empty.elim Empty.elim (fun e => e.elim) (fun p q => ¬Clean p q) (fun _ _ => False)
    (by simpa only [Fintype.card_fin, Fintype.card_empty, zero_mul, add_zero] using h)
  exact roomy_of_clean u fun i j hij => not_not.mp (hu i j hij)

noncomputable abbrev statAt (G : SimpleGraph V) (k : ℕ) (i j : Fin (k+1))
    (P : V → V → Prop) (x y : V) : ℕ :=
  (pairs (walks G k x y) fun p q => P (p i) (q j)).card

theorem stat_eq_sum (G : SimpleGraph V) (k : ℕ) (i j : Fin (k+1)) (P : V → V → Prop) :
    stat G k i j P = ∑ x, ∑ y, statAt G k i j P x y := rfl

/-- At non-roomy endpoints the whole fiber has size at most `(m+2)^2` times
its bad count. Summing this statement uses precisely the moment weights. -/
theorem stat_ends_le (G : SimpleGraph V) (k m : ℕ) :
    stat G k 0 (Fin.last k) (fun x y => ¬Roomy G k x y m) ≤ (m+2)^2 * bad G k := by
  classical
  let Q := fun x y => ¬Roomy G k x y m
  change stat G k 0 (Fin.last k) Q ≤ _
  rw [stat_eq_sum, bad_eq_sum]
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  by_cases hr : Roomy G k x y m
  · have hempty : pairs (walks G k x y) (fun p q => Q (p 0) (q (Fin.last k))) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro pq hmem
      obtain ⟨hp, hq, hn⟩ := mem_pairs.mp hmem
      apply hn
      simpa only [(walk_spec hp).2.1, (walk_spec hq).2.2] using hr
    change (pairs _ _).card ≤ _
    rw [hempty, card_empty]
    exact Nat.zero_le _
  · calc
      _ ≤ (walks G k x y).card^2 := card_pairs_le _ _
      _ ≤ _ := le_of_not_gt fun h => hr (roomy_of_sparse h)

end TuranLift.LargeProof
