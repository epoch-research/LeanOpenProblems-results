import FormalConjecturesUtil
import Submission.LCProbCoarse
import Submission.LCProbRecolor

/-! # Finite random-table lemmas for LogCut

The probabilistic method here uses only rational arithmetic. This entry point
also gives natural-number budget tests for both coloring steps.
-/

namespace LogCut

open Finset

/-- Integer-only form of the coarse `.99^L` budget. -/
theorem exists_coarse_balance_nat {L : ℕ} {α : Type*} [DecidableEq α]
    (F : Finset (Fin L → α)) (h : F.card * 2 * 99^L < 100^L) :
    ∃ f : α → Bool, ∀ w ∈ F, Function.Injective w → ∀ c : Bool,
      L ≤ 4 * (univ.filter (fun j => f (w j) = c)).card := by
  apply exists_coarse_balance F
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
  exact_mod_cast h

/-- Exact natural-number test for the rational sparse budget at bias `a/q`.
One may fix `q` using the growth base before choosing any path length. -/
theorem sparse_budget_iff {n u k r s a q : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    ((n:ℚ) * 2^k * ((a:ℚ)/q)^r + (u:ℚ) * (1-(a:ℚ)/q)^s < 1) ↔
      n*2^k*a^r*q^s + u*(q-a)^s*q^r < q^(r+s) := by
  have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
  have hRatio : 1-(a:ℚ)/q = ((q-a:ℕ):ℚ)/q := by
    rw [Nat.cast_sub ha]; field_simp
  have heq : (n:ℚ) * 2^k * ((a:ℚ)/q)^r + (u:ℚ) * (1-(a:ℚ)/q)^s =
      ((n*2^k*a^r*q^s + u*(q-a)^s*q^r : ℕ):ℚ) / (q:ℚ)^(r+s) := by
    simp only [hRatio, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, div_pow]
    field_simp
  rw [heq, div_lt_one (by positivity)]
  norm_cast

/-- Apply the integer budget using any upper bounds on the sizes of the two
families (in particular `N^2` and `U`). -/
theorem sparse_budget_of_card_bounds {n u n' u' k r s a q : ℕ}
    (hn : n ≤ n') (hu : u ≤ u') (hq : 0 < q) (ha : a ≤ q)
    (hsmall : n'*2^k*a^r*q^s + u'*(q-a)^s*q^r < q^(r+s)) :
    (n:ℚ) * 2^k * ((a:ℚ)/q)^r + (u:ℚ) * (1-(a:ℚ)/q)^s < 1 := by
  apply (sparse_budget_iff hq ha).mpr
  apply lt_of_le_of_lt _ hsmall
  gcongr

/-- A directly applicable integer-budget version with at most `N²` paths
and `U` required hits. `a/q` need not be in reduced form. -/
theorem exists_sparse_marks_nat {ι κ α : Type*} [DecidableEq α] {k : ℕ}
    (P : Finset ι) (T : ι → Fin k → α) (W : Finset κ) (H : κ → Finset α)
    {r s a q N U : ℕ} (hq : 0 < q) (ha : a ≤ q)
    (hP : P.card ≤ N^2) (hW : W.card ≤ U)
    (hread : ∀ i ∈ P, ∀ x, (univ.filter (fun j => T i j = x)).card ≤ 2)
    (hmajor : ∀ i ∈ W, s ≤ (H i).card)
    (hsmall : N^2*2^k*a^r*q^s + U*(q-a)^s*q^r < q^(r+s)) :
    ∃ f : α → Bool, (∀ i ∈ P, (univ.filter (fun j => f (T i j) = true)).card < 2*r) ∧
      ∀ i ∈ W, ∃ x ∈ H i, f x = true := by
  apply exists_sparse_marks P T W H (p := (a:ℚ)/q) (by positivity)
    ((div_le_one (by exact_mod_cast hq)).mpr (by exact_mod_cast ha)) hread hmajor
  exact sparse_budget_of_card_bounds hP hW hq ha hsmall

/-- A fixed reciprocal bias for paths arising from an interval of size at most
`b^k`. The extra factor two in the exponent absorbs flooring of `k/512`. -/
def sparseDenom (b : ℕ) : ℕ := (4*b^2)^1024

private theorem fixed_base_cap {b k : ℕ} (hb : 0 < b) (hk : 512 ≤ k) :
    (b^k)^2 * 2^k * 2 ≤ (sparseDenom b)^(k/512) := by
  have h2 : (2:ℕ) ≤ 2^k := by
    simpa only [pow_one] using (Nat.pow_le_pow_right Nat.zero_lt_two (show 1 ≤ k by omega))
  calc
    _ ≤ (b^k)^2 * 2^k * 2^k := Nat.mul_le_mul_left _ h2
    _ = (4*b^2)^k := by
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul, ← mul_pow, ← mul_pow]
      congr 1; ring
    _ ≤ (4*b^2)^(1024*(k/512)) := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = _ := by rw [sparseDenom, pow_mul]

/-- At bias `1 / sparseDenom b`, the cap consumes at most half the budget as
soon as `k ≥ 512`. It suffices to check the displayed **hit-only** integer
inequality with the dictionary-size bound `U`. -/
theorem sparse_budget_fixed_base {b k n u U : ℕ} (hb : 0 < b) (hk : 512 ≤ k)
    (hn : n ≤ (b^k)^2) (hu : u ≤ U)
    (hmiss : 2*U*(sparseDenom b-1)^(k/4) < (sparseDenom b)^(k/4)) :
    (n:ℚ) * 2^k * (1/(sparseDenom b:ℚ))^(k/512) +
      (u:ℚ) * (1-1/(sparseDenom b:ℚ))^(k/4) < 1 := by
  have hq : 0 < sparseDenom b := by unfold sparseDenom; positivity
  apply sparse_budget_of_card_bounds hn hu hq (show 1 ≤ sparseDenom b from hq)
  simp only [one_pow, mul_one, pow_add]
  have hc := Nat.mul_le_mul_right ((sparseDenom b)^(k/4)) (fixed_base_cap hb hk)
  have hm := Nat.mul_lt_mul_of_pos_right hmiss (pow_pos hq (k/512))
  nlinarith only [hc, hm]

/-- Integer-only front end for the full sparse step: if the path count is at
most `N²`, `N ≤ b^k`, and the dictionary-size bound passes the hit-only test,
one global tag recoloring gives both bits on *every* path. -/
theorem exists_logcut_recolor_fixed_base {ι α : Type*} [DecidableEq α] {k : ℕ}
    (P : Finset ι) (base : ι → Fin k → Bool) (tag : ι → Fin k → α)
    (W : Finset (Fin k → Bool × α)) {b N U : ℕ} (hb : 0 < b) (hk : 512 ≤ k)
    (hN : N ≤ b^k) (hP : P.card ≤ N^2) (hW : W.card ≤ U)
    (hread : ∀ i ∈ P, ∀ a, (univ.filter (fun j => tag i j = a)).card ≤ 2)
    (hweak : ∀ i ∈ P, (∃ c : Bool, 128*(bitSites (base i) c).card < k) →
      (fun j => (base i j, tag i j)) ∈ W)
    (hmiss : 2*U*(sparseDenom b-1)^(k/4) < (sparseDenom b)^(k/4)) :
    ∃ f : α → Bool,
      (∀ i ∈ P, 256*(univ.filter (fun j => f (tag i j) = true)).card < k) ∧
      ∀ i ∈ P, ∀ c : Bool, ∃ j, (base i j ^^ f (tag i j)) = c := by
  have hq : 1 ≤ sparseDenom b := by change 0 < (4*b^2)^1024; positivity
  apply exists_logcut_recolor P base tag W (p := 1/(sparseDenom b:ℚ)) (by positivity)
    ((div_le_one (by exact_mod_cast hq : 0 < (sparseDenom b:ℚ))).mpr (by exact_mod_cast hq))
    hread hweak
  exact sparse_budget_fixed_base hb hk (hP.trans (Nat.pow_le_pow_left hN 2)) hW hmiss

end LogCut
