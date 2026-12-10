import FormalConjecturesUtil

/-! # Interpolation from subsequence interval colorings -/

open Filter

namespace Erdos138.LF

/-- A splitter on `[0,T)` for length `m` gives a coloring of `[1,N]` avoiding
monochromatic progressions of length `k` whenever `m ≤ k` and `N ≤ T`. -/
theorem avoid_of_interval_splitting {m k N T : ℕ} (hm : m ≤ k) (hN : N ≤ T)
    {c : ℕ → Bool} (hc : ∀ a d : ℕ, 0 < d →
      (∀ t : Fin m, a + t.val*d < T) → ∀ z : Bool, ∃ t : Fin m, c (a + t.val*d) = z) :
    ∃ χ : ℕ → Fin 2, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + (k-1)*d ≤ N →
      ¬ ∀ j < k, χ (a + j*d) = χ a := by
  refine ⟨fun x ↦ finTwoEquiv.symm (c (x-1)), ?_⟩
  intro a d ha hd hend hmono
  have inside (t : Fin m) : a-1 + t.val*d < T := by
    have hj := t.isLt.trans_le hm
    have hmul := Nat.mul_le_mul_right d (show t.val ≤ k-1 by omega)
    omega
  obtain ⟨t, ht⟩ := hc (a-1) d hd inside (!(c (a-1)))
  have he := finTwoEquiv.symm.injective (hmono t.val (t.isLt.trans_le hm))
  change c (a + t.val*d - 1) = c (a-1) at he
  rw [show a + t.val*d - 1 = a-1 + t.val*d by omega, ht] at he
  exact Bool.not_ne_self _ he

/-- Generic subsequence interpolation. Every sufficiently large `k` must dominate
some sufficiently late length `L n`, with bounded ratio `k / L n`. There is no
monotonicity hypothesis on `L` or compatibility requirement on the colorings. -/
theorem pow_avoid_of_subseq_splitting (L : ℕ → ℕ) (C : ℕ)
    (cover : ∀ N : ℕ, ∀ᶠ k : ℕ in atTop, ∃ n, N ≤ n ∧ L n ≤ k ∧ k ≤ C * L n)
    (H : ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∃ c : ℕ → Bool, ∀ a d : ℕ, 0 < d →
      (∀ t : Fin (L n), a + t.val*d < 2^(A * L n)) →
      ∀ z : Bool, ∃ t : Fin (L n), c (a + t.val*d) = z) :
    ∀ b : ℕ, ∀ᶠ k in atTop, ∃ χ : ℕ → Fin 2, ∀ a d : ℕ, 1 ≤ a → 0 < d →
      a + (k-1)*d ≤ b^k → ¬ ∀ j < k, χ (a + j*d) = χ a := by
  intro b
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H (b*C))
  filter_upwards [cover N] with k hk
  obtain ⟨n, hn, hlo, hhi⟩ := hk
  obtain ⟨c, hc⟩ := hN n hn
  apply avoid_of_interval_splitting hlo _ hc
  calc
    b^k ≤ (2^b)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(b*k) := (pow_mul ..).symm
    _ ≤ 2^((b*C) * L n) := Nat.pow_le_pow_right (by decide) (by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left b hhi)

/-- All positive integral powers give bounded-ratio subsequences: use
`n = Nat.nthRoot e k` and `k < (n+1)^e ≤ 2^e * n^e` for `1 ≤ n`. -/
theorem pow_avoid_of_pow_splitting {e : ℕ} (he : e ≠ 0)
    (H : ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∃ c : ℕ → Bool, ∀ a d : ℕ, 0 < d →
      (∀ t : Fin (n^e), a + t.val*d < 2^(A * n^e)) →
      ∀ z : Bool, ∃ t : Fin (n^e), c (a + t.val*d) = z) :
    ∀ b : ℕ, ∀ᶠ k in atTop, ∃ χ : ℕ → Fin 2, ∀ a d : ℕ, 1 ≤ a → 0 < d →
      a + (k-1)*d ≤ b^k → ¬ ∀ j < k, χ (a + j*d) = χ a := by
  apply pow_avoid_of_subseq_splitting (fun n ↦ n^e) (2^e) ?_ H
  intro N
  refine eventually_atTop.2 ⟨(N+1)^e, fun k hk ↦ ?_⟩
  let n := Nat.nthRoot e k
  have hn : N+1 ≤ n := (Nat.le_nthRoot_iff he).2 hk
  refine ⟨n, by omega, Nat.pow_nthRoot_le (.inl he), ?_⟩
  calc
    k ≤ (n+1)^e := (Nat.lt_pow_nthRoot_add_one he k).le
    _ ≤ (2*n)^e := Nat.pow_le_pow_left (by omega) _
    _ = 2^e * n^e := mul_pow ..

/-- Length-`n^16` API, directly producing the input of `tendsto_of_pow_avoid`. -/
theorem pow_avoid_of_pow16_splitting
    (H : ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∃ c : ℕ → Bool, ∀ a d : ℕ, 0 < d →
      (∀ t : Fin (n^16), a + t.val*d < 2^(A * n^16)) →
      ∀ z : Bool, ∃ t : Fin (n^16), c (a + t.val*d) = z) :
    ∀ b : ℕ, ∀ᶠ k in atTop, ∃ χ : ℕ → Fin 2, ∀ a d : ℕ, 1 ≤ a → 0 < d →
      a + (k-1)*d ≤ b^k → ¬ ∀ j < k, χ (a + j*d) = χ a :=
  pow_avoid_of_pow_splitting (e := 16) (by decide) H

end Erdos138.LF
