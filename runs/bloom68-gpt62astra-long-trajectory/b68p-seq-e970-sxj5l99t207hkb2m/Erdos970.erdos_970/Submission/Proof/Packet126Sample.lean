import Submission.Proof.Packet126Egypt

/-! # Separated empirical product samples with fixed symbols

Use one uniform cyclic shift per slot. Each of the `k` names in a slot is
distinct, and every fixed Cartesian tuple is exactly uniform. Between two
different slots the shifts are independent, even for identical numerical
boxes. No independence between different Cartesian tuples is used. This
also works with prime-only populations, in arbitrary enumeration order.
-/
namespace Erdos970.Research.Packet126
open Finset LinePack125
open scoped BigOperators
noncomputable section

/-- An arbitrary (injectively enumerated) population at each axis. Numerals
in different populations need not be disjoint. -/
structure Slots (r : ℕ) where
  len : Fin r → ℕ
  pos : ∀ i, 0 < len i
  name : (i : Fin r) → Fin (len i) ↪ ℕ

abbrev Slots.Seed {r : ℕ} (A : Slots r) := (i : Fin r) → Fin (A.len i)

instance {r : ℕ} (A : Slots r) (i : Fin r) : NeZero (A.len i) := ⟨(A.pos i).ne'⟩

/-- The selected *population indices*, without replacement within each slot. -/
def Slots.shift {r k : ℕ} (A : Slots r) (cap : ∀ i, k ≤ A.len i)
    (x : A.Seed) (t : Pick r k) : A.Seed := fun i => x i + (t i).castLE (cap i)

def Slots.draw {r k : ℕ} (A : Slots r) (cap : ∀ i, k ≤ A.len i) (x : A.Seed) : Names r k :=
  fun z => A.name z.1 (x z.1 + z.2.castLE (cap z.1))

def Slots.empirical {r k : ℕ} (A : Slots r) (cap : ∀ i, k ≤ A.len i)
    (f : A.Seed → ℂ) (x : A.Seed) : ℂ := 𝔼 t : Pick r k, f (A.shift cap x t)

/-- Exact equality before absolute values. `f` can depend on every slot
and on arbitrary *fixed* phase tables. -/
theorem Slots.unbiased {r k : ℕ} (A : Slots r) (cap : ∀ i, k ≤ A.len i) (hk : 0 < k)
    (f : A.Seed → ℂ) : 𝔼 x, A.empirical cap f x = 𝔼 y, f y := by
  let : NeZero k := ⟨hk.ne'⟩
  unfold empirical
  rw [expect_comm]
  have e (t : Pick r k) : 𝔼 x, f (A.shift cap x t) = 𝔼 y, f y :=
    Fintype.expect_equiv (Equiv.piCongrRight fun i => Equiv.addRight ((t i).castLE (cap i))) _ _ fun _ => rfl
  simp_rw [e]; exact Fintype.expect_const _

/-- Averaging price of one cross-slot coincidence; condition on *all*
other slot shifts, and use injectivity of the still-free name. -/
private theorem Slots.pair_risk {r k d : ℕ} (A : Slots r) (cap : ∀ i, k ≤ A.len i)
    (hd : 0 < d) (lo : ∀ i, d ≤ A.len i) (a b : Fin r × Fin k) (hne : a ≠ b) :
    𝔼 x : A.Seed, (if A.draw cap x a = A.draw cap x b then (1 : ℝ) else 0) ≤ 1 / (d : ℝ) := by
  classical
  rcases a with ⟨i,u⟩; rcases b with ⟨l,v⟩
  by_cases hi : i = l
  · subst l
    have ne (x : A.Seed) : A.draw cap x (i,u) ≠ A.draw cap x (i,v) := by
      intro e
      have e' := (Fin.castLE_injective (cap i)) (add_left_cancel ((A.name i).injective e))
      exact hne (congrArg (Prod.mk i) e')
    simp only [ne, if_false, expect_const_zero]; positivity
  · let Z := (m : {m : Fin r // m ≠ i}) → Fin (A.len m)
    let flag (z : Fin (A.len i) × Z) : ℝ :=
      if A.name i (z.1 + u.castLE (cap i)) = A.name l (z.2 ⟨l,Ne.symm hi⟩ + v.castLE (cap l)) then 1 else 0
    have eqv := Fintype.expect_equiv (Equiv.piSplitAt i (fun m => Fin (A.len m)))
      (fun x => if A.draw cap x (i,u) = A.draw cap x (l,v) then (1 : ℝ) else 0) flag (fun _ => rfl)
    rw [eqv]
    change 𝔼 z ∈ (univ : Finset (Fin (A.len i))) ×ˢ (univ : Finset Z), flag z ≤ _
    rw [expect_product, expect_comm]
    apply expect_le univ_nonempty
    intro rest _
    let P (z : Fin (A.len i)) := A.name i (z + u.castLE (cap i)) = A.name l (rest ⟨l,Ne.symm hi⟩ + v.castLE (cap l))
    have uniq (z z') (h1 : P z) (h2 : P z') : z = z' := add_right_cancel ((A.name i).injective (h1.trans h2.symm))
    change 𝔼 z, (if P z then (1 : ℝ) else 0) ≤ _
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_ite_zero _ _ (fun a _ b _ => uniq a b)]
    split_ifs
    · simpa using one_div_le_one_div_of_le (show (0 : ℝ) < d by exact_mod_cast hd)
          (show (d : ℝ) ≤ A.len i by exact_mod_cast lo i)
    · simp

/-- A union bound on *lists of names*, including across coincident dyads. -/
theorem Slots.collision {r k d : ℕ} (A : Slots r) (cap : ∀ i, k ≤ A.len i)
    (hd : 0 < d) (lo : ∀ i, d ≤ A.len i) :
    𝔼 x : A.Seed, (if Function.Injective (A.draw cap x) then (0 : ℝ) else 1) ≤ (r*k : ℝ)^2/d := by
  classical
  let I := Fin r × Fin k
  let flag (x : A.Seed) (z : I × I) : ℝ :=
    if z.1 ≠ z.2 ∧ A.draw cap x z.1 = A.draw cap x z.2 then 1 else 0
  have nn (x z) : 0 ≤ flag x z := by dsimp [flag]; split_ifs <;> norm_num
  calc
    _ ≤ 𝔼 x, ∑ z : I × I, flag x z := by
      apply expect_le_expect; intro x _
      split_ifs with h
      · exact sum_nonneg fun z _ => nn x z
      · simp only [Function.Injective, not_forall] at h
        obtain ⟨a,b,e,ne⟩ := h
        simpa [flag, ne, e] using single_le_sum (f := flag x) (fun z _ => nn x z) (mem_univ (a,b))
    _ = _ := expect_sum_comm ..
    _ ≤ ∑ _ : I × I, 1 / (d : ℝ) := by
      apply sum_le_sum; rintro ⟨a,b⟩ _
      by_cases ne : a = b
      · simp [flag, ne]
      · simpa [flag, ne] using A.pair_risk cap hd lo a b ne
    _ = _ := by simp [I, nsmul_eq_mul, div_eq_mul_inv, sq, mul_assoc]

/-- One separated packet for this row; `f q` is evaluated on the very same
fixed population, not new phases sampled at a repeated prime. -/
theorem Slots.select {r k d : ℕ} (A : Slots r) (cap : ∀ i, k ≤ A.len i) (hk : 0 < k)
    (hd : 0 < d) (lo : ∀ i, d ≤ A.len i) (B : Bank) (f : ℕ → A.Seed → ℂ)
    (hf : ∀ q ∈ B.Q, ∀ x, ‖f q x‖ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ)
    (high : ρ + (r*k : ℝ)^2/d ≤ ∑ q ∈ B.Q, (B.weight q : ℝ) * ‖𝔼 x, f q x‖) :
    ∃ x : A.Seed, Function.Injective (A.draw cap x) ∧
      ρ ≤ ∑ q ∈ B.Q, (B.weight q : ℝ) * ‖A.empirical cap (f q) x‖ := by
  classical
  let : NeZero k := ⟨hk.ne'⟩
  let V (x : A.Seed) := ∑ q ∈ B.Q, (B.weight q : ℝ) * ‖A.empirical cap (f q) x‖
  let good (x : A.Seed) := if Function.Injective (A.draw cap x) then V x else 0
  let bad (x : A.Seed) : ℝ := if Function.Injective (A.draw cap x) then 0 else 1
  have nn (q) (hq : q ∈ B.Q) : 0 ≤ (B.weight q : ℝ) := by exact_mod_cast B.nonneg q hq
  have up (x : A.Seed) : V x ≤ 1 := calc
    _ ≤ ∑ q ∈ B.Q, (B.weight q : ℝ) * 1 := by
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ((RCLike.norm_expect_le (K := ℝ)).trans
        (expect_le univ_nonempty fun t _ => hf q hq (A.shift cap x t))) (nn q hq)
    _ = _ := by simp only [mul_one]; exact_mod_cast B.total
  have h1 : ρ + (r*k : ℝ)^2/d ≤ 𝔼 x, V x := high.trans (calc
    _ ≤ ∑ q ∈ B.Q, (B.weight q : ℝ) * (𝔼 x, ‖A.empirical cap (f q) x‖) := by
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (nn q hq)
      rw [← A.unbiased cap hk (f q)]; exact RCLike.norm_expect_le (K := ℝ)
    _ = _ := by unfold V; rw [expect_sum_comm]; simp_rw [mul_expect])
  have h2 : (𝔼 x, V x) ≤ (𝔼 x, good x) + 𝔼 x, bad x := by
    rw [← expect_add_distrib]; apply expect_le_expect; intro x _
    dsimp only [good,bad]; split_ifs <;> simp [up]
  have h3 := A.collision cap hd lo
  change (𝔼 x, bad x) ≤ _ at h3
  obtain ⟨x,_,hx⟩ := exists_le_of_le_expect (f := good) univ_nonempty (show ρ ≤ 𝔼 x, good x by linarith)
  dsimp only [good] at hx; split_ifs at hx with h
  · exact ⟨x,h,hx⟩
  · linarith

end
end Erdos970.Research.Packet126
