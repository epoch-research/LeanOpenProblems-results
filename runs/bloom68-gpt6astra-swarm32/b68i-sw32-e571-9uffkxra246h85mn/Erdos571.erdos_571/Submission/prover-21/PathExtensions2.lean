import Submission.PathCounting
import Submission.GoodPathSegments24

/-! Extension bounds for prescribed short path segments and bad-path contamination. -/

open Finset Fintype

namespace Erdos571.PathCounting

open GoodPaths24 PathPacking24

variable {V : Type*} (G : SimpleGraph V)

lemma isWalk_reverse {n : ℕ} {p : Fin (n + 1) → V} (hp : IsWalk G p) :
    IsWalk G (fun j => p j.rev) := by
  intro i
  simpa only [Fin.rev_castSucc, Fin.rev_succ] using (hp i.rev).symm

lemma isWalk_prefix {n : ℕ} {p : Fin (n + 1) → V} (hp : IsWalk G p)
    (a : ℕ) (ha : a ≤ n) : IsWalk G (seqPrefix p a ha) := by
  intro i
  exact hp ⟨i, by omega⟩

lemma isWalk_suffix {n : ℕ} {p : Fin (n + 1) → V} (hp : IsWalk G p)
    (a : ℕ) (ha : a ≤ n) : IsWalk G (seqSuffix p a ha) := by
  intro i
  exact hp ⟨a + i.val, by omega⟩

section Finite

variable [Fintype V]
open scoped Classical

/-- A fixed segment of length `k` has at most `D^(n-k)` extensions to length `n`. -/
lemma segment_fiber_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k + 1)) (q : Fin (k + 1) → V)
    (s : Finset (Fin (n + 1) → V))
    (hwalk : ∀ p ∈ s, IsWalk G p) (hsegment : ∀ p ∈ s, segment p hk i = q) :
    s.card ≤ D ^ (n - k) := by
  classical
  have hi : i.val ≤ n := by have := i.isLt; omega
  have hik : i.val + k ≤ n := by have := i.isLt; omega
  let f : s → From G i.val (q 0) × From G (n - (i.val + k)) (q (Fin.last k)) := fun p => by
    refine
      (⟨fun j => seqPrefix p.1 i.val hi j.rev, ?_,
        isWalk_reverse G (isWalk_prefix G (hwalk p.1 p.2) i.val hi)⟩,
       ⟨seqSuffix p.1 (i.val + k) hik, ?_, isWalk_suffix G (hwalk p.1 p.2) _ hik⟩)
    · have h := congrFun (hsegment p.1 p.2) 0
      simpa only [Fin.rev_zero, seqPrefix, Fin.val_last, segment_zero] using h
    · have h := congrFun (hsegment p.1 p.2) (Fin.last k)
      simpa only [seqSuffix, Fin.val_zero, Nat.add_zero, segment_last] using h
  have hf : Function.Injective f := by
    intro p r h
    apply Subtype.ext
    funext j
    by_cases hj : j.val ≤ i.val
    · have h' := congrFun (congrArg (fun z : From G i.val (q 0) ×
          From G (n - (i.val + k)) (q (Fin.last k)) => z.1.1) h)
          (⟨j.val, by omega⟩ : Fin (i.val + 1)).rev
      simpa only [f, Fin.rev_rev, seqPrefix] using h'
    · by_cases hjk : i.val + k ≤ j.val
      · have h' := congrFun (congrArg (fun z : From G i.val (q 0) ×
            From G (n - (i.val + k)) (q (Fin.last k)) => z.2.1) h)
            (⟨j.val - (i.val + k), by have := j.isLt; omega⟩ : Fin (n - (i.val + k) + 1))
        have he : i.val + k + (j.val - (i.val + k)) = j.val := by omega
        simpa only [f, seqSuffix, he] using h'
      · have h' := congrFun ((hsegment p.1 p.2).trans (hsegment r.1 r.2).symm)
            (⟨j.val - i.val, by omega⟩ : Fin (k + 1))
        have he : i.val + (j.val - i.val) = j.val := by omega
        simpa only [GoodPaths24.segment, he] using h'
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_prod] at hc
  apply hc.trans
  calc
    _ ≤ D ^ i.val * D ^ (n - (i.val + k)) :=
      Nat.mul_le_mul (from_card_le G D hD _ _) (from_card_le G D hD _ _)
    _ = D ^ (n - k) := by rw [← pow_add]; congr 1; omega

/-- Summing the fixed-segment bound over a finite set of permitted short segments. -/
lemma segment_carrier_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k + 1))
    (s : Finset (Fin (n + 1) → V)) (Q : Finset (Fin (k + 1) → V))
    (hwalk : ∀ p ∈ s, IsWalk G p) (hsegment : ∀ p ∈ s, segment p hk i ∈ Q) :
    s.card ≤ Q.card * D ^ (n - k) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise hsegment]
  calc
    _ ≤ ∑ _q ∈ Q, D ^ (n - k) := by
      apply Finset.sum_le_sum
      intro q _
      exact segment_fiber_card_le G D hD hk i q _
        (fun p hp => hwalk p (Finset.mem_filter.mp hp).1)
        (fun p hp => (Finset.mem_filter.mp hp).2)
    _ = Q.card * D ^ (n - k) := by simp

lemma badSegmentCarrier_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (f : ℕ → ℕ) (n : ℕ) (k : Fin (n + 1)) (i : Fin (n - k.val + 1)) :
    (badSegmentCarrier G f k i).card ≤
      (badAdmissibleSequences G f k.val).card * D ^ (n - k.val) := by
  classical
  apply segment_carrier_card_le G D hD (by omega) i
  · intro p hp
    exact (mem_badSegmentCarrier.mp hp).1.2
  · intro p hp
    exact (mem_badSegmentCarrier.mp hp).2

lemma card_not_locallyGood_le_sum_bad (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) (L n : ℕ) :
    (pathSequences G n \ locallyGoodSequences G f L n).card ≤
      ∑ k ∈ badLengths n L, (n - k.val + 1) *
        ((badAdmissibleSequences G f k.val).card * D ^ (n - k.val)) := by
  classical
  apply (card_not_locallyGood_le_sum_carriers G f hf0 hf1 L n).trans
  apply Finset.sum_le_sum
  intro k _
  calc
    _ ≤ ∑ _i : Fin (n - k.val + 1),
        (badAdmissibleSequences G f k.val).card * D ^ (n - k.val) :=
      Finset.sum_le_sum (fun i _ => badSegmentCarrier_card_le G D hD f n k i)
    _ = _ := by simp

lemma card_not_locallyGood_le_uniform_bad (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) (L n B : ℕ)
    (hB : ∀ k ∈ badLengths n L,
      (badAdmissibleSequences G f k.val).card * D ^ (n - k.val) ≤ B) :
    (pathSequences G n \ locallyGoodSequences G f L n).card ≤ (n + 1) ^ 2 * B := by
  classical
  apply card_not_locallyGood_le_uniform G f hf0 hf1 L n B
  intro k hk i
  exact (badSegmentCarrier_card_le G D hD f n k i).trans (hB k hk)


lemma pathSequences_eq_paths (n : ℕ) : pathSequences G n = paths G n := by
  classical
  ext p
  rw [mem_pathSequences, mem_paths]
  rfl

/-- The useful local-good-path lower bound, keeping the loss explicit. -/
lemma locallyGood_card_add_loss_lower (d D : ℕ) {n : ℕ}
    (hdeg : ∀ v, d + (n + 1) ≤ G.degree v) (hD : ∀ v, G.degree v ≤ D)
    (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) (L B : ℕ)
    (hB : ∀ k ∈ badLengths n L,
      (badAdmissibleSequences G f k.val).card * D ^ (n - k.val) ≤ B) :
    Fintype.card V * d ^ n ≤ (locallyGoodSequences G f L n).card + (n + 1) ^ 2 * B := by
  classical
  have hAll : Fintype.card V * d ^ n ≤ (pathSequences G n).card := by
    rw [pathSequences_eq_paths]
    exact paths_card_lower G d n hdeg
  have hsub : locallyGoodSequences G f L n ⊆ pathSequences G n := by
    intro p hp
    exact mem_pathSequences.mpr (mem_locallyGoodSequences.mp hp).1
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hloss := card_not_locallyGood_le_uniform_bad G D hD f hf0 hf1 L n B hB
  omega

end Finite
end Erdos571.PathCounting
