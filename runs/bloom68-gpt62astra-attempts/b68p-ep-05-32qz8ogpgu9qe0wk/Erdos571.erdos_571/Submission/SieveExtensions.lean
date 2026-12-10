import Submission.PathBase

/-! Bounding all extensions of a set of segments at a fixed position: deleting either
outside vertex costs at most the maximum degree. -/
namespace Ex571.Sieve
open Finset

variable {V : Type} [Fintype V] [Inhabited V] {G : SimpleGraph V} {Δ : ℕ}

open Classical in
private theorem peel_left (deg : ∀ x, G.degree x ≤ Δ) {A : Finset (List V)} {t : ℕ}
    (hp : Paths G (t+1) A) : A.card ≤ Δ * (A.image List.tail).card := by
  classical
  apply card_le_mul_card_image
  intro q _
  let N := G.neighborFinset (q.headD default)
  calc
    _ ≤ (N.image (· :: q)).card := by
      apply card_le_card
      intro p h
      obtain ⟨ha, eq⟩ := mem_filter.mp h
      obtain ⟨hl, _, hc⟩ := hp p ha
      subst q
      cases p with
      | nil => simp at hl
      | cons x l =>
        cases l with
        | nil => simp at hl
        | cons y l =>
          exact mem_image.mpr ⟨x, (G.mem_neighborFinset y x).mpr (List.isChain_cons_cons.mp hc).1.symm, rfl⟩
    _ ≤ N.card := card_image_le
    _ ≤ Δ := deg _

open Classical in
private theorem peel_right (deg : ∀ x, G.degree x ≤ Δ) {A : Finset (List V)} {t : ℕ}
    (hp : Paths G (t+1) A) : A.card ≤ Δ * (A.image List.dropLast).card := by
  classical
  apply card_le_mul_card_image
  intro q _
  let N := G.neighborFinset (q.getLastD default)
  calc
    _ ≤ (N.image (fun x => q ++ [x])).card := by
      apply card_le_card
      intro p h
      obtain ⟨ha, eq⟩ := mem_filter.mp h
      obtain ⟨hl, _, hc⟩ := hp p ha
      have hn : p ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hpre : p.dropLast ≠ [] := by simp [List.eq_nil_iff_length_eq_zero, hl]
      subst q
      apply mem_image.mpr
      refine ⟨p.getLast hn, (G.mem_neighborFinset _ _).mpr ?_, List.dropLast_concat_getLast hn⟩
      simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hpre, Option.getD_some]
        using hc.rel_getLast_dropLast hpre
    _ ≤ N.card := card_image_le
    _ ≤ Δ := deg _

open Classical in
/-- If deleting `r` outside vertices, `i` on the left and `r-i` on the right,
sends every member of `A` into `T`, there are at most `Δ^r * T.card` members of `A`. -/
theorem extensions_bound (deg : ∀ x, G.degree x ≤ Δ) (j r i : ℕ) (hi : i ≤ r)
    {A T : Finset (List V)} (paths : Paths G (j+r) A) (cover : ∀ p ∈ A, Seg i j p ∈ T) :
    A.card ≤ Δ^r * T.card := by
  classical
  induction r generalizing i A with
  | zero =>
    have he : i = 0 := by omega
    simp only [pow_zero, one_mul]
    apply card_le_card
    intro p hp
    have hl := (paths p hp).1
    simpa [Seg, he, List.take_of_length_le (show p.length ≤ j+1 by omega)] using cover p hp
  | succ r ih =>
    have hpaths : Paths G ((j+r)+1) A := paths
    suffices A.card ≤ Δ * (Δ^r * T.card) by simpa only [pow_succ', mul_assoc] using this
    cases i with
    | zero =>
      apply (peel_right deg hpaths).trans (Nat.mul_le_mul_left Δ ?_)
      apply ih 0 (Nat.zero_le _)
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨hl, hn, hc⟩ := hpaths p hp
        exact ⟨by simp [hl], p.dropLast_sublist.nodup hn, hc.dropLast⟩
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        have hl := (hpaths p hp).1
        simpa [Seg, List.dropLast_eq_take, List.take_take, hl] using cover p hp
    | succ i =>
      apply (peel_left deg hpaths).trans (Nat.mul_le_mul_left Δ ?_)
      apply ih i (by omega)
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨hl, hn, hc⟩ := hpaths p hp
        exact ⟨by simp [hl], p.tail_sublist.nodup hn, hc.tail⟩
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        simpa only [Seg, List.drop_tail] using cover p hp

end Ex571.Sieve
