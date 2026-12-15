import FormalConjecturesUtil

/-!
# An elementary exponential lower bound for diagonal Ramsey numbers

We count all Boolean colorings of the finite set of potential edges.  For a fixed
vertex set `S` and a fixed color, forcing all edges inside `S` to have that color
fixes exactly `Nat.choose S.card 2` independent coordinates.  A finite union
bound then gives the usual criterion `2 * M.choose n < 2 ^ (n.choose 2)`.
-/

open Combinatorics
open scoped BigOperators

namespace ExponentialRamsey

section FiniteCounting

/-- A function forced to equal `b` on `A` is freely determined outside `A`. -/
private noncomputable def forcedEquiv {α : Type*} [DecidableEq α]
    (A : Finset α) (b : Bool) :
    {f : α → Bool // ∀ x ∈ A, f x = b} ≃ ({x : α // x ∉ A} → Bool) := by
  classical
  refine {
    toFun := fun f x => f.1 x.1
    invFun := fun g => ⟨fun x => if hx : x ∈ A then b else g ⟨x, hx⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro x hx
    simp [hx]
  · rintro ⟨f, hf⟩
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ A
    · simpa [hx] using (hf x hx).symm
    · simp [hx]
  · intro g
    funext x
    simp [x.2]

/-- Fixing `A.card` Boolean coordinates divides the number of functions by `2^A.card`.
The multiplicative form avoids division in the natural numbers. -/
private theorem card_forced_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (b : Bool) :
    Fintype.card {f : α → Bool // ∀ x ∈ A, f x = b} * 2 ^ A.card =
      Fintype.card (α → Bool) := by
  classical
  have h₁ := Fintype.card_congr (forcedEquiv A b)
  have h₂ := Fintype.card_congr
    (Equiv.piEquivPiSubtypeProd (fun x : α => x ∈ A) (fun _ => Bool))
  calc
    Fintype.card {f : α → Bool // ∀ x ∈ A, f x = b} * 2 ^ A.card =
        Fintype.card ({x : α // x ∉ A} → Bool) *
          Fintype.card ({x : α // x ∈ A} → Bool) := by
            simp only [h₁, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    _ = Fintype.card (({x : α // x ∈ A} → Bool) ×
          ({x : α // x ∉ A} → Bool)) := by
            rw [Fintype.card_prod, Nat.mul_comm]
    _ = Fintype.card (α → Bool) := h₂.symm

/-- Finite union bound for the events that a prescribed set of coordinates is
constant.  Every prescribed set has `k` coordinates. -/
theorem exists_avoiding_constant {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (A : ι → Finset α) (k : ℕ)
    (hcard : ∀ i, (A i).card = k)
    (hcount : Fintype.card ι * 2 < 2 ^ k) :
    ∃ f : α → Bool, ∀ i : ι, ∀ b : Bool, ∃ x ∈ A i, f x ≠ b := by
  classical
  by_contra hex
  have hall : ∀ f : α → Bool, ∃ i : ι, ∃ b : Bool, ∀ x ∈ A i, f x = b := by
    intro f
    by_contra hc
    apply hex
    refine ⟨f, ?_⟩
    intro i b
    by_contra h
    apply hc
    refine ⟨i, b, ?_⟩
    intro x hx
    by_contra hne
    exact h ⟨x, hx, hne⟩
  let I := ι × Bool
  let B (i : I) := {f : α → Bool // ∀ x ∈ A i.1, f x = i.2}
  have hsurj : Function.Surjective (fun p : (Σ i : I, B i) => p.2.1) := by
    intro f
    obtain ⟨i, b, hf⟩ := hall f
    exact ⟨⟨(i, b), ⟨f, hf⟩⟩, rfl⟩
  have hcover : Fintype.card (α → Bool) ≤ ∑ i : I, Fintype.card (B i) := by
    simpa only [Fintype.card_sigma] using Fintype.card_le_of_surjective _ hsurj
  have hfixed (i : I) : Fintype.card (B i) * 2 ^ k = Fintype.card (α → Bool) := by
    simpa only [B, hcard i.1] using card_forced_mul (A i.1) i.2
  have hsum : (∑ i : I, Fintype.card (B i)) * 2 ^ k =
      Fintype.card I * Fintype.card (α → Bool) := by
    rw [Finset.sum_mul]
    simp [hfixed]
  have hpositive : 0 < Fintype.card (α → Bool) := Fintype.card_pos
  have hstrict : Fintype.card I * Fintype.card (α → Bool) <
      2 ^ k * Fintype.card (α → Bool) := by
    apply Nat.mul_lt_mul_of_pos_right _ hpositive
    simpa [I] using hcount
  have hmul := Nat.mul_le_mul_right (2 ^ k) hcover
  rw [hsum] at hmul
  have hfalse := hmul.trans_lt hstrict
  rw [Nat.mul_comm (Fintype.card (α → Bool)) (2 ^ k)] at hfalse
  exact (Nat.lt_irrefl _) hfalse

end FiniteCounting

/-- The predicate occurring under the infimum in `hypergraphRamsey 2 n`. -/
def Good (n m : ℕ) : Prop :=
  ∀ c : Finset (Fin m) → Bool,
    ∃ S : Finset (Fin m), S.card = n ∧
      ∃ b : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 2 → c e = b

/-- The defining set is nonempty, by the elementary finite Ramsey theorem. -/
private theorem good_nonempty (n : ℕ) : {m | Good n m}.Nonempty := by
  let M := Nat.choose (n + n) n
  have hprop : Diagonal.HasRamseyProperty M n n := Diagonal.hasRamseyProperty_choose n n
  refine ⟨M, ?_⟩
  intro c
  have hM : M ≤ (Finset.univ : Finset (Fin M)).card := by simp
  rcases hprop c Finset.univ hM with ⟨S, _, hS, hmono⟩ | ⟨S, _, hS, hmono⟩
  · exact ⟨S, hS, false, hmono⟩
  · exact ⟨S, hS, true, hmono⟩

private theorem good_at_ramsey (n : ℕ) : Good n (hypergraphRamsey 2 n) := by
  change sInf {m | Good n m} ∈ {m | Good n m}
  exact Nat.sInf_mem (good_nonempty n)

/-- If the expected number of monochromatic `n`-sets is below one, there is a
coloring with none. -/
theorem exists_coloring_no_monochromatic (M n : ℕ)
    (hcount : 2 * Nat.choose M n < 2 ^ Nat.choose n 2) :
    ∃ c : Finset (Fin M) → Bool,
      ∀ S : Finset (Fin M), S.card = n → ∀ b : Bool,
        ∃ e : Finset (Fin M), e ⊆ S ∧ e.card = 2 ∧ c e ≠ b := by
  classical
  let I : Type := ↥((Finset.univ : Finset (Fin M)).powersetCard n)
  let A (S : I) : Finset (Finset (Fin M)) := S.1.powersetCard 2
  have hI : Fintype.card I = Nat.choose M n := by
    dsimp [I]
    rw [Fintype.card_coe, Finset.card_powersetCard]
    simp
  have hcard (S : I) : (A S).card = Nat.choose n 2 := by
    have hS : S.1.card = n := (Finset.mem_powersetCard.mp S.2).2
    simp [A, hS]
  have hc : Fintype.card I * 2 < 2 ^ Nat.choose n 2 := by
    simpa only [hI, Nat.mul_comm] using hcount
  obtain ⟨c, hgood⟩ := exists_avoiding_constant A (Nat.choose n 2) hcard hc
  refine ⟨c, ?_⟩
  intro S hS b
  have hmem : S ∈ (Finset.univ : Finset (Fin M)).powersetCard n :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
  obtain ⟨e, he, hne⟩ := hgood ⟨S, hmem⟩ b
  have he' : e ⊆ S ∧ e.card = 2 := Finset.mem_powersetCard.mp he
  exact ⟨e, he'.1, he'.2, hne⟩

/-- Erdős's elementary counting criterion, expressed for `hypergraphRamsey`. -/
theorem ramsey_gt_of_count (M n : ℕ)
    (hcount : 2 * Nat.choose M n < 2 ^ Nat.choose n 2) :
    M < hypergraphRamsey 2 n := by
  by_contra h
  have hr : hypergraphRamsey 2 n ≤ M := by omega
  have hchoose : Nat.choose (hypergraphRamsey 2 n) n ≤ Nat.choose M n :=
    Nat.choose_le_choose n hr
  have hc : 2 * Nat.choose (hypergraphRamsey 2 n) n < 2 ^ Nat.choose n 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 hchoose) hcount
  obtain ⟨c, hc⟩ := exists_coloring_no_monochromatic (hypergraphRamsey 2 n) n hc
  obtain ⟨S, hS, b, hmono⟩ := good_at_ramsey n c
  obtain ⟨e, he, hecard, hne⟩ := hc S hS b
  exact hne (hmono e he hecard)

/- From the counting criterion to an explicit exponential bound:

The rough bound `M.choose n ≤ M ^ n` gives an exponent of approximately
`n/2 - 1`. Keeping the `n!` in the standard binomial bound gives the stronger
`2 ^ (n / 2)` below. -/

/-- A deliberately simple factorial estimate, valid from the explicit base case 4. -/
private theorem two_pow_le_factorial (n : ℕ) (hn : 4 ≤ n) : 2 ^ n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc
      2 ^ n * 2 ≤ n.factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ n.factorial * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 1) * n.factorial := by ring

private theorem factorial_dominates (n : ℕ) (hn : 4 ≤ n) :
    2 ^ (n / 2 + 2) ≤ n.factorial := by
  have hexp : n / 2 + 2 ≤ n := by omega
  exact (Nat.pow_le_pow_right (by decide) hexp).trans (two_pow_le_factorial n hn)

/-- The required comparison of exponents, uniformly for even and odd `n`. -/
private theorem choose_exp_gap (n : ℕ) (hn : 1 ≤ n) :
    (n / 2) * n < Nat.choose n 2 + (n / 2 + 1) := by
  have hd : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have hd' : (2 : ℝ) * (n / 2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hd
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul := mul_nonneg (sub_nonneg.mpr hd') (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)
  have hreal : (((n / 2) * n : ℕ) : ℝ) <
      ((Nat.choose n 2 + (n / 2 + 1) : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_choose_two]
    nlinarith
  exact_mod_cast hreal

/-- The union-bound criterion holds at `M = 2 ^ (n / 2)` when `n ≥ 4`. -/
private theorem count_at_half (n : ℕ) (hn : 4 ≤ n) :
    2 * Nat.choose (2 ^ (n / 2)) n < 2 ^ Nat.choose n 2 := by
  let M := 2 ^ (n / 2)
  have hfact : 2 ^ (n / 2 + 2) ≤ n.factorial := factorial_dominates n hn
  have hch : Nat.choose M n * n.factorial ≤ M ^ n := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm] using
      Nat.descFactorial_le_pow M n
  have hgap : (n / 2) * n < Nat.choose n 2 + (n / 2 + 1) :=
    choose_exp_gap n (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (n / 2 + 1))
  calc
    (2 * Nat.choose M n) * 2 ^ (n / 2 + 1) =
        Nat.choose M n * 2 ^ (n / 2 + 2) := by
          have hp : 2 ^ (n / 2 + 2) = 2 ^ (n / 2 + 1) * 2 := by
            rw [show n / 2 + 2 = (n / 2 + 1) + 1 by omega, pow_succ]
          rw [hp]
          ac_rfl
    _ ≤ Nat.choose M n * n.factorial := Nat.mul_le_mul_left _ hfact
    _ ≤ M ^ n := hch
    _ = 2 ^ ((n / 2) * n) := by simp only [M, pow_mul]
    _ < 2 ^ (Nat.choose n 2 + (n / 2 + 1)) := Nat.pow_lt_pow_right (by decide) hgap
    _ = 2 ^ Nat.choose n 2 * 2 ^ (n / 2 + 1) := by rw [pow_add]

/-- For every `n ≥ 3`, the rank-two diagonal Ramsey number strictly exceeds
`2 ^ ⌊n / 2⌋`. -/
theorem two_pow_half_lt_ramsey (n : ℕ) (hn : 3 ≤ n) :
    2 ^ (n / 2) < hypergraphRamsey 2 n := by
  by_cases h4 : 4 ≤ n
  · exact ramsey_gt_of_count (2 ^ (n / 2)) n (count_at_half n h4)
  · have hn3 : n = 3 := by omega
    subst n
    have hR : 3 ≤ hypergraphRamsey 2 3 := le_hypergraphRamsey 2 3 (good_nonempty 3)
    norm_num
    omega

/-- Explicit exponential lower bound with threshold `n₀ = 1`; division is
natural-number division, so the exponent is `⌊n / 2⌋`. -/
theorem two_pow_half_le_ramsey (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (n / 2) ≤ hypergraphRamsey 2 n := by
  by_cases h3 : 3 ≤ n
  · exact (two_pow_half_lt_ramsey n h3).le
  · have hsmall : 2 ^ (n / 2) ≤ n := by
      interval_cases n <;> norm_num
    exact hsmall.trans (le_hypergraphRamsey 2 n (good_nonempty n))

end ExponentialRamsey

#print axioms ExponentialRamsey.exists_avoiding_constant
#print axioms ExponentialRamsey.exists_coloring_no_monochromatic
#print axioms ExponentialRamsey.ramsey_gt_of_count
#print axioms ExponentialRamsey.two_pow_half_lt_ramsey
#print axioms ExponentialRamsey.two_pow_half_le_ramsey
