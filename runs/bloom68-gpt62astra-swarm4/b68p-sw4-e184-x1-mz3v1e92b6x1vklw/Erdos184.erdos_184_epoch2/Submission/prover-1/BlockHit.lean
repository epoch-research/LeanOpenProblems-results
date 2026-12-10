import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A small simultaneous multi-hit buffer

A round finds a short tuple that hits every target by counting the union of the
sets of bad tuples. Bernoulli's inequality gives a factor `L` for each batch
of coordinates. Taking the image of a good tuple discards repeated vertices.
We repeat on the residual targets and remove the forbidden set `W` at the end.
-/

namespace Erdos184.Blocks

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Count tuples missing at least one target. Targets are indexed, so in particular
replacing each set by its residual does not require them to stay distinct. -/
private lemma hit_of_tuple_count {ι : Type*} (S : Finset ι) (A : ι → Finset V) (s r : ℕ)
    (hs : ∀ i ∈ S, s ≤ (A i).card)
    (hc : S.card * (Fintype.card V - s) ^ r < (Fintype.card V) ^ r) :
    ∃ T : Finset V, T.card ≤ r ∧ ∀ i ∈ S, ∃ x ∈ A i, x ∈ T := by
  let bad (i : ι) : Finset (Fin r → V) := Fintype.piFinset fun _ ↦ (A i)ᶜ
  have hbad : (S.biUnion bad).card < (univ : Finset (Fin r → V)).card := calc
    _ ≤ ∑ i ∈ S, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ S, (Fintype.card V - s) ^ r := by
      apply sum_le_sum
      intro i hi
      dsimp only [bad]
      rw [Fintype.card_piFinset_const, card_compl]
      exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (hs i hi) _) _
    _ = S.card * (Fintype.card V - s) ^ r := by simp
    _ < (Fintype.card V) ^ r := hc
    _ = _ := by rw [card_univ, Fintype.card_pi_const]
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨univ.image f, by simpa using (card_image_le (s := univ) (f := f)), ?_⟩
  intro i hi
  have hnot : f ∉ bad i := fun h ↦ hf (mem_biUnion.mpr ⟨i, hi, h⟩)
  obtain ⟨j, hj⟩ : ∃ j, f j ∈ A i := by simpa [bad, Fintype.mem_piFinset] using hnot
  exact ⟨f j, hj, mem_image_of_mem f (mem_univ j)⟩

/-- Integral form of the miss bound for one batch of `m` coordinates. -/
private lemma batch_bound {q d s m : ℕ} (hm : 0 < m) (h : q * d ≤ m * s) :
    q * d ^ m ≤ (d + s) ^ m := by
  cases m with
  | zero => omega
  | succ k =>
    calc
      q * d ^ (k + 1) = (q * d) * d ^ k := by rw [pow_succ']; ac_rfl
      _ ≤ ((k + 1) * s) * d ^ k := Nat.mul_le_mul_right _ h
      _ = (k + 1) * d ^ k * s := by ac_rfl
      _ ≤ d ^ (k + 1) + (k + 1) * d ^ k * s := Nat.le_add_left _ _
      _ ≤ (d + s) ^ (k + 1) := by
        simpa using pow_add_mul_le_add_pow (Nat.zero_le d) (Nat.zero_le (2 * d + s)) (k + 1)

/-- One round: `30011` batches make the union of the bad-tuples families strictly
smaller than the universe of tuples, even when there are `L ^ 30010` targets. -/
private lemma hit_round {ι : Type*} (S : Finset ι) (A : ι → Finset V) {L : ℕ} (hL : 2 ≤ L)
    (hn : Fintype.card V ≤ L ^ 10001) (hS : S.card ≤ L ^ 30010)
    (hs : ∀ i ∈ S, L ^ 9888 ≤ (A i).card) :
    ∃ T : Finset V, T.card ≤ L ^ 129 ∧ ∀ i ∈ S, ∃ x ∈ A i, x ∈ T := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨∅, by simp, by simp⟩
  let n := Fintype.card V
  let s := L ^ 9888
  let d := n - s
  let m := L ^ 114
  let b := 30010 + 1
  let r := m * b
  have hpos : 0 < L := by omega
  have hsn : s ≤ n := (hs i hi).trans (card_le_univ _)
  have hsize : L * d ≤ m * s := calc
    L * d ≤ L * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ L * L ^ 10001 := Nat.mul_le_mul_left _ hn
    _ = m * s := by dsimp only [m, s]; rw [← pow_add, ← pow_succ']
  have hb : L * d ^ m ≤ n ^ m := by
    simpa only [show d + s = n from Nat.sub_add_cancel hsn] using
      batch_bound (Nat.pow_pos hpos) hsize
  have hr : L ^ b * d ^ r ≤ n ^ r := by
    simpa only [r, mul_pow, ← pow_mul] using Nat.pow_le_pow_left hb b
  have hcard : 2 * S.card ≤ L ^ b := by
    dsimp only [b]
    rw [pow_succ']; exact Nat.mul_le_mul hL hS
  have htwice : 2 * (S.card * d ^ r) ≤ n ^ r := calc
    _ = (2 * S.card) * d ^ r := (Nat.mul_assoc ..).symm
    _ ≤ L ^ b * d ^ r := Nat.mul_le_mul_right _ hcard
    _ ≤ n ^ r := hr
  have hnpos : 0 < n := (Nat.pow_pos hpos).trans_le hsn
  have hcount : S.card * d ^ r < n ^ r := by
    have : 0 < n ^ r := Nat.pow_pos hnpos
    omega
  obtain ⟨T, hT, hhit⟩ := hit_of_tuple_count S A s r hs hcount
  refine ⟨T, hT.trans ?_, hhit⟩
  calc
    r ≤ L ^ 114 * L ^ 15 := Nat.mul_le_mul_left _
      ((by decide : b ≤ 2 ^ 15).trans (Nat.pow_le_pow_left hL 15))
    _ = L ^ 129 := by rw [← pow_add]

/-- A buffer outside `W` that simultaneously contains at least `L ^ 9700` members
of every target. The explicit threshold `2 ≤ L` is uniform in the ground type.
The `DecidableEq` for intersections can be supplied by `classical`. -/
theorem exists_hit_buffer [DecidableEq V] (L : ℕ) (hL : 2 ≤ L) (hn : Fintype.card V ≤ L ^ 10001)
    (S : Finset (Finset V)) (hS : S.card ≤ L ^ 30010) (hsize : ∀ A ∈ S, L ^ 9889 ≤ A.card)
    (W : Finset V) (hW : ∀ A ∈ S, Disjoint W A) :
    ∃ R : Finset V, Disjoint R W ∧ R.card ≤ L ^ 9850 ∧
      ∀ A ∈ S, L ^ 9700 ≤ (A ∩ R).card := by
  have hpos : 0 < L := by omega
  have budget (j : ℕ) (hj : j ≤ L ^ 9700) : j * L ^ 129 ≤ L ^ 9850 := calc
    _ ≤ L ^ 9700 * L ^ 150 := Nat.mul_le_mul hj (Nat.pow_le_pow_right hpos (by decide : 129 ≤ 150))
    _ = L ^ 9850 := by rw [← pow_add]
  have slack (u v : ℕ) (huv : u ≤ v) : L ^ v + L ^ u ≤ L ^ (v + 1) := by
    rw [pow_succ]
    calc
      L ^ v + L ^ u ≤ L ^ v + L ^ v := Nat.add_le_add_left (Nat.pow_le_pow_right hpos huv) _
      _ = L ^ v * 2 := (Nat.mul_two _).symm
      _ ≤ L ^ v * L := Nat.mul_le_mul_left _ hL
  have hslack := slack 9850 9888 (by decide)
  rw [show (9888 + 1 : ℕ) = 9889 by decide] at hslack
  -- After `j` rounds even the *entire* partial buffer costs at most `L ^ 9850`.
  -- Thus each residual, not just each deficient residual, is large enough.
  have rounds (j : ℕ) (hj : j ≤ L ^ 9700) : ∃ R : Finset V,
      R.card ≤ j * L ^ 129 ∧ ∀ A ∈ S, j ≤ (A ∩ R).card := by
    induction j with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      obtain ⟨R, hR, hhits⟩ := ih hj'
      have hbound := hR.trans (budget j hj')
      have hres (A : Finset V) (ha : A ∈ S) : L ^ 9888 ≤ (A \ R).card := by
        apply le_trans (Nat.le_sub_of_add_le ?_) (le_card_sdiff R A)
        exact (Nat.add_le_add_left hbound _).trans (hslack.trans (hsize A ha))
      obtain ⟨T, hT, hhit⟩ := hit_round S (fun A ↦ A \ R) hL hn hS hres
      refine ⟨R ∪ T, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (card_union_le R T).trans (add_le_add hR hT)
      · intro A ha
        obtain ⟨x, hx, hxT⟩ := hhit A ha
        obtain ⟨hxA, hxR⟩ := mem_sdiff.mp hx
        have hstrict : A ∩ R ⊂ A ∩ (R ∪ T) :=
          (ssubset_iff_of_subset (inter_subset_inter_left subset_union_left)).mpr
            ⟨x, mem_inter.mpr ⟨hxA, mem_union_right R hxT⟩, fun h ↦ hxR (mem_inter.mp h).2⟩
        exact Nat.lt_of_le_of_lt (hhits A ha) (card_lt_card hstrict)
  obtain ⟨R, hR, hhit⟩ := rounds (L ^ 9700) le_rfl
  -- Deleting `W` cannot delete any of the hits.
  refine ⟨R \ W, sdiff_disjoint, (card_le_card sdiff_subset).trans (hR.trans (budget _ le_rfl)), ?_⟩
  intro A ha
  refine (hhit A ha).trans (card_le_card ?_)
  intro x hx
  obtain ⟨hxA, hxR⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨hxA, mem_sdiff.mpr ⟨hxR, disjoint_right.mp (hW A ha) hxA⟩⟩

end Erdos184.Blocks
