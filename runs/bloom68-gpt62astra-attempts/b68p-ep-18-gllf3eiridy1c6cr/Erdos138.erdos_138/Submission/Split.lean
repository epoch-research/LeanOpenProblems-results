import Submission.Interfaces
import Submission.SplitTests

/-! # Splitting every row with three successive tables -/

namespace VDW

open Finset SplitProof
open scoped Classical

private def mix {ι : Type} (a b : ι → Bool) (j : ι) : Bool := Bool.xor (a j) (b j)

private lemma card_cover3 {ι : Type} {S A B D : Finset ι}
    (h : ∀ j ∈ S, j ∈ A ∨ j ∈ B ∨ j ∈ D) : S.card ≤ A.card + (B.card + D.card) := calc
  _ ≤ (A ∪ (B ∪ D)).card := card_le_card fun j hj ↦ by simpa only [mem_union] using h j hj
  _ ≤ A.card + (B ∪ D).card := card_union_le _ _
  _ ≤ _ := Nat.add_le_add_left (card_union_le _ _) _

/-- If a bit were missing after the last xor, all its middle-stage occurrences would
have to be fine flips. The low tests on long fibers rule those fibers out immediately;
on all other rows the change budgets contradict one of the first two low tests. -/
private lemma row_has_bit {k cut long s t : ℕ} {Z : Type} [Fintype Z]
    (w : Fin k → Z) (good : Z → Prop) (co mid fine : Fin k → Bool)
    (hk : 0 < k) (hs : 1 ≤ s) (hl : 0 < long)
    (hbad : 64 * (univ.filter fun j ↦ ¬good (w j) ∧ (fiber w (w j)).card < long).card ≤ k)
    (hco : k ≤ 2 * (shortPos cut w).card → ∀ c,
      (shortPos cut w).card ≤ 8 * freq (shortPos cut w) co c)
    (hmid : ∀ z, good z → cut ≤ (fiber w z).card → ∀ c,
      (fiber w z).card ≤ 4 * s * freq (fiber w z) (mix co mid) c)
    (hfin : ∀ z, long ≤ (fiber w z).card → ∀ c,
      (fiber w z).card ≤ 4 * t * freq (fiber w z) (mix (mix co mid) fine) c)
    (hM : freq (onWord w good) mid true ≤ k / 64)
    (hF : freq univ fine true ≤ k / (64 * s)) (c : Bool) : ∃ j, mix (mix co mid) fine j = c := by
  by_contra hnone
  have hmiss (j) : mix (mix co mid) fine j ≠ c := fun he ↦ hnone ⟨j, he⟩
  have hsmall (z : Z) : (fiber w z).card < long := by
    by_contra! hlen
    have hz := hfin z hlen c
    have hzero : freq (fiber w z) (mix (mix co mid) fine) c = 0 := by simp [freq, hmiss]
    rw [hzero, Nat.mul_zero] at hz
    omega
  let bad := univ.filter fun j ↦ ¬good (w j) ∧ (fiber w (w j)).card < long
  let changeM := (onWord w good).filter fun j ↦ mid j = true
  let changeF := univ.filter fun j ↦ fine j = true
  have hb : 64 * bad.card ≤ k := hbad
  have hm : changeM.card ≤ k / 64 := hM
  have hf : changeF.card ≤ k / (64 * s) := hF
  have hchange (j) (hj : mix co mid j = c) : j ∈ changeF := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    cases he : fine j with
    | false => exact False.elim (hmiss j (by simpa only [mix, he, Bool.xor_false] using hj))
    | true => rfl
  by_cases hshort : k ≤ 2 * (shortPos cut w).card
  · -- At least half the row is short. A coarse hit is bad, a good middle flip, or a fine flip.
    let P := (shortPos cut w).filter fun j ↦ co j = c
    have hbal : (shortPos cut w).card ≤ 8 * P.card := hco hshort c
    have hcov : P.card ≤ bad.card + (changeM.card + changeF.card) := by
      apply card_cover3
      intro j hj
      by_cases hg : good (w j)
      · right
        cases he : mid j with
        | true => exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hg⟩, he⟩)
        | false =>
          apply Or.inr (hchange j ?_)
          simpa only [mix, he, Bool.xor_false] using (mem_filter.mp hj).2
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hg, hsmall _⟩)
    have hf' : changeF.card ≤ k / 64 := hf.trans (Nat.div_le_div_left (by omega) (by decide))
    omega
  · -- Otherwise sum the middle low tests on the non-short good fibers, without double counting.
    let keys := univ.filter fun z ↦ good z ∧ cut ≤ (fiber w z).card
    let bulk := univ.filter fun j ↦ w j ∈ keys
    have hcov : k ≤ (shortPos cut w).card + (bad.card + bulk.card) := calc
      k = (univ : Finset (Fin k)).card := by simp
      _ ≤ _ := card_cover3 (by
        intro j _
        by_cases hlen : (fiber w (w j)).card < cut
        · exact Or.inl (by simpa [shortPos, onWord] using hlen)
        · by_cases hg : good (w j)
          · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
              ⟨mem_univ _, hg, Nat.le_of_not_gt hlen⟩⟩))
          · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, hg, hsmall _⟩)))
    have hkey (z : Z) (hz : z ∈ keys) : (fiber w z).card ≤ 4 * s * freq changeF w z := by
      obtain ⟨hg, hlen⟩ := (mem_filter.mp hz).2
      refine (hmid z hg hlen c).trans (Nat.mul_le_mul_left _ ?_)
      unfold freq
      apply card_le_card
      intro j hj
      obtain ⟨hjz, hc⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hchange j hc, (mem_filter.mp hjz).2⟩
    have hbound : bulk.card ≤ 4 * s * changeF.card := calc
      _ = ∑ z ∈ keys, (fiber w z).card := (sum_card_fiberwise_eq_card_filter univ keys w).symm
      _ ≤ ∑ z ∈ keys, 4 * s * freq changeF w z := sum_le_sum hkey
      _ = 4 * s * ∑ z ∈ keys, freq changeF w z := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _
        ((sum_card_fiberwise_eq_card_filter changeF keys w).le.trans (card_filter_le _ _))
    have hscale : 16 * (4 * s * changeF.card) ≤ k := calc
      _ = changeF.card * (64 * s) := by ring
      _ ≤ k := (Nat.le_div_iff_mul_le (by omega)).mp hf
    have hbulk := (Nat.mul_le_mul_left 16 hbound).trans hscale
    omega

/-- Select the coarse, middle and fine tables in order, using the coloring already
selected as the offset for each new lower test. Their xor splits every actual row. -/
theorem three_tables : SplitGoal := by
  intro C n s t can V X Z E F _ _ _ _ pt f fe ez good hV pal
  obtain ⟨hs, -, hn, tabG, tabM, tabF⟩ := can
  let fine (v : V) (j : Fin (K n)) := f (pt v j)
  let med (v : V) (j : Fin (K n)) := fe (fine v j)
  let w (v : V) (j : Fin (K n)) := ez (med v j)
  obtain ⟨G, hG⟩ := coarse_table tabG w pal.wcount
  obtain ⟨M, hM, deltaM⟩ := fiber_table tabM med ez good (fun e ↦ G (ez e))
    pal.ecount hV pal.emult
  let midCol (e : E) := Bool.xor (G (ez e)) (M e)
  obtain ⟨D, hD, deltaD⟩ := fiber_table tabF fine (fun y ↦ ez (fe y)) (fun _ _ ↦ True)
    (fun y ↦ midCol (fe y)) pal.fcount hV (fun v y _ ↦ pal.fmult v y)
  let col (x : X) := Bool.xor (midCol (fe (f x))) (D (f x))
  refine ⟨col, fun v ↦ ?_⟩
  have hD' : freq univ (fun j ↦ D (fine v j)) true ≤ K n / (64 * s) := by
    simpa [onWord] using deltaD v
  have hpos : 0 < n := by omega
  have both (c : Bool) : ∃ j, col (pt v j) = c :=
    row_has_bit (cut := T n) (long := L n) (s := s) (t := t) (w v) (good v)
      (fun j ↦ G (w v j)) (fun j ↦ M (med v j)) (fun j ↦ D (fine v j))
      (pow_pos hpos 60) (by omega) (pow_pos hpos 45) (pal.bad v) (hG v) (hM v)
      (fun z hz ↦ hD v z trivial hz) (deltaM v) hD' c
  obtain ⟨i, hi⟩ := both false
  obtain ⟨j, hj⟩ := both true
  exact ⟨i, j, by simp [hi, hj]⟩

end VDW
