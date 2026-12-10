import Submission.RowCount
import Submission.UpperInterface

/-! Counting long paths all of whose short intervals lie in the chosen light families. -/

namespace Erdos571.Lift.CloudCounting
open Finset

variable {V : Type} {n : ℕ}

/-- A row is clean if every interval of positive length at most `k` belongs to `g`. -/
def Clean (g : ∀ t, Finset (Row V t)) (k : ℕ) (p : Row V n) : Prop :=
  ∀ (a t : ℕ) (ha : a+t ≤ n), 1 ≤ t → t ≤ k → p.sub a t ha ∈ g t

/-- Reciprocal of the guaranteed clean fraction, measured against `|V| D^n`. -/
def loss (n : ℕ) := 2 * 2^n

/-- Pay for an interval choice, the clean fraction, and the almost-regular degree ratio. -/
def precision (n K : ℕ) := (((n+1)*(n+1))*loss n)*K^n

open Classical in
private theorem interval_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n K D a t T : ℕ) (hK : 0 < K) (hmax : ∀ v, G.degree v ≤ K*D)
    (ha : a+t ≤ n) (B : Finset (Row V t))
    (hB : (T*K^n)*B.card ≤ Fintype.card V * D^t) :
    T*((Row.paths G n).filter (fun p => p.sub a t ha ∈ B)).card ≤ Fintype.card V * D^n := by
  calc
    _ ≤ T*(B.card*(K*D)^(n-t)) := Nat.mul_le_mul_left _ (Row.extend_sub_le G (K*D) n t a hmax ha B)
    _ = ((T*K^(n-t))*B.card)*D^(n-t) := by rw [mul_pow]; ac_rfl
    _ ≤ ((T*K^n)*B.card)*D^(n-t) := by
      gcongr
      exact Nat.sub_le ..
    _ ≤ (Fintype.card V * D^t)*D^(n-t) := Nat.mul_le_mul_right _ hB
    _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (show t ≤ n by omega)]

open Classical in
/-- Remove the union of the bad-interval families. The estimate is multiplicative,
so no divisibility condition on `D` or on the precision is needed. -/
theorem many_clean [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k K D : ℕ) (hK : 0 < K) (hD : 2*n ≤ D)
    (hmin : ∀ v, D ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K*D)
    (g : ∀ t, Finset (Row V t))
    (hg : ∀ t, 1 ≤ t → t ≤ k → precision n K * ((Row.paths G t) \ g t).card ≤ Fintype.card V * D^t) :
    ∃ P : Finset (Row V n), (∀ p ∈ P, Row.isPath G p ∧ Clean g k p) ∧
      Fintype.card V * D^n ≤ loss n * P.card := by
  classical
  let A := (n+1)*(n+1)
  let T := A*loss n
  let U := Row.paths G n
  let P := U.filter (Clean g k)
  let I := Fin (n+1) × Fin (n+1)
  let bad (i : I) : Finset (Row V n) :=
    if h : 1 ≤ i.2.val ∧ i.2.val ≤ k ∧ i.1.val+i.2.val ≤ n then
      U.filter fun p => p.sub i.1.val i.2.val h.2.2 ∈ (Row.paths G i.2.val \ g i.2.val)
    else ∅
  have hbad (i : I) : T*(bad i).card ≤ Fintype.card V * D^n := by
    dsimp only [bad]
    split_ifs with h
    · exact interval_bound G n K D i.1.val i.2.val T hK hmax h.2.2 _ (hg _ h.1 h.2.1)
    · simp
  have hsub : U \ P ⊆ univ.biUnion bad := by
    intro p hp
    obtain ⟨hpU, hpN⟩ := mem_sdiff.mp hp
    by_contra hc
    apply hpN (mem_filter.mpr ⟨hpU, ?_⟩)
    intro a t ha ht hk
    by_contra h
    let i : I := (⟨a, by omega⟩, ⟨t, by omega⟩)
    apply hc (mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩)
    have H : 1 ≤ i.2.val ∧ i.2.val ≤ k ∧ i.1.val+i.2.val ≤ n := ⟨ht,hk,ha⟩
    rw [show bad i = _ from dif_pos H]
    exact mem_filter.mpr ⟨hpU, mem_sdiff.mpr ⟨Row.mem_paths.mpr (Row.sub_path (Row.mem_paths.mp hpU) ..), h⟩⟩
  have htotalBad : T*(U \ P).card ≤ A*(Fintype.card V * D^n) := calc
    _ ≤ T*∑ i, (bad i).card := Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ i, T*(bad i).card := mul_sum ..
    _ ≤ ∑ _i : I, Fintype.card V * D^n := sum_le_sum fun i _ => hbad i
    _ = _ := by simp [I,A]
  have he : loss n * (U \ P).card ≤ Fintype.card V * D^n := by
    apply Nat.le_of_mul_le_mul_left (c := A) _ (by dsimp [A]; positivity)
    simpa only [T, Nat.mul_assoc] using htotalBad
  have hlow : Fintype.card V * D^n ≤ 2^n * U.card := calc
    _ ≤ Fintype.card V * (2*(D-n))^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^n * (Fintype.card V * (D-n)^n) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Row.paths_lower G n D hmin)
  refine ⟨P, fun p hp => ⟨Row.mem_paths.mp (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩, ?_⟩
  have hcard : (U \ P).card + P.card = U.card := card_sdiff_add_card_eq_card (filter_subset ..)
  rw [← hcard, Nat.mul_add] at hlow
  simp only [loss, Nat.mul_assoc] at he ⊢
  omega

open Classical in
/-- Choose all the light families simultaneously, retaining their pointwise endpoint bounds. -/
theorem clean_families [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k K M D : ℕ) (hK : 0 < K) (hD : 2*n ≤ D)
    (hmin : ∀ v, D ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K*D)
    (hlight : ∀ t, 1 ≤ t → t ≤ k → LightAt G t M (precision n K) D) :
    ∃ (g : ∀ t, Finset (Row V t)) (P : Finset (Row V n)),
      (∀ t, 1 ≤ t → t ≤ k → ∀ x y,
        ((g t).filter fun p => p.first = x ∧ p.last = y).card ≤ M) ∧
      (∀ p ∈ P, Row.isPath G p ∧ Clean g k p) ∧ Fintype.card V * D^n ≤ loss n * P.card := by
  classical
  have hex (t : ℕ) : ∃ g : Finset (Row V t), 1 ≤ t → t ≤ k →
      precision n K * ((Row.paths G t) \ g).card ≤ Fintype.card V * D^t ∧
      ∀ x y, (g.filter fun p => p.first = x ∧ p.last = y).card ≤ M := by
    by_cases ht : 1 ≤ t ∧ t ≤ k
    · obtain ⟨g, _, hs, hf⟩ := hlight t ht.1 ht.2
      exact ⟨g, fun _ _ => ⟨hs,hf⟩⟩
    · exact ⟨∅, fun h₁ h₂ => (ht ⟨h₁,h₂⟩).elim⟩
  choose g hg using hex
  obtain ⟨P,hP,hc⟩ := many_clean G n k K D hK hD hmin hmax g (fun t ht hk => (hg t ht hk).1)
  exact ⟨g,P,fun t ht hk => (hg t ht hk).2,hP,hc⟩

end Erdos571.Lift.CloudCounting
