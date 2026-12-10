import Mathlib

/-!
# Repairing a premask on a finite type

Give each bit of the premask an independent probability `p` of being flipped.
We write the masses as finite sums, so no measurable-space structure is needed.
-/

namespace E138

open Finset

/-- Assignments agreeing with `v` on `s`, with no restrictions off `s`. -/
private def repairBox {X : Type*} [DecidableEq X] [Fintype X] (s : Finset X)
    (v : X → Bool) : Finset (X → Bool) :=
  Fintype.piFinset fun x => if x ∈ s then {v x} else univ

private theorem mem_repairBox {X : Type*} [DecidableEq X] [Fintype X] {s : Finset X}
    {v t : X → Bool} : t ∈ repairBox s v ↔ ∀ x ∈ s, t x = v x := by
  rw [repairBox, Fintype.mem_piFinset]
  constructor
  · intro h x hx; simpa [hx] using h x
  · intro h x; split_ifs with hx
    · simpa using h x hx
    · exact mem_univ _

/-- The mass of a prescribed pattern is the product of its one-bit masses. -/
private theorem mass_repairBox {X : Type*} [DecidableEq X] [Fintype X]
    (w : X → Bool → ℝ) (hw : ∀ x, ∑ b, w x b = 1) (s : Finset X) (v : X → Bool) :
    ∑ t ∈ repairBox s v, ∏ x, w x (t x) = ∏ x ∈ s, w x (v x) := by
  rw [repairBox, ← prod_univ_sum, ← Fintype.prod_ite_mem s (fun x => w x (v x))]
  apply prod_congr rfl
  intro x _
  by_cases hx : x ∈ s
  · simp [hx]
  · simpa only [if_neg hx] using hw x

private theorem weight_union_le {Y : Type*} [DecidableEq Y] (w : Y → ℝ)
    (hw : ∀ y, 0 ≤ w y) (S T : Finset Y) :
    ∑ y ∈ S ∪ T, w y ≤ (∑ y ∈ S, w y) + ∑ y ∈ T, w y := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun y _ => hw y)

private theorem weight_biUnion_le {I Y : Type*} [DecidableEq Y] (w : Y → ℝ)
    (hw : ∀ y, 0 ≤ w y) (s : Finset I) (v : I → Finset Y) :
    ∑ y ∈ s.biUnion v, w y ≤ ∑ i ∈ s, ∑ y ∈ v i, w y := by
  rw [← sup_eq_biUnion]
  exact apply_sup_le_sum (f := fun T : Finset Y => ∑ y ∈ T, w y) (by simp)
    (fun {_ _} => weight_union_le w hw _ _) s

/-- Finite repair criterion. The first sum counts all-flipped tests, the
second sum bounds the mass of the tests missing a prescribed bit (two bits
per test). No size parameter for the ambient type occurs in the criterion. -/
theorem exists_repair_of_sum_lt_one {X : Type*} [Finite X] (c : X → Bool)
    (D H : Finset (Finset X)) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hfail : (∑ d ∈ D, p ^ d.card) + 2 * (∑ h ∈ H, (1 - p) ^ h.card) < 1) :
    ∃ c' : X → Bool, (∀ d ∈ D, ∃ x ∈ d, c' x = c x) ∧
      ∀ h ∈ H, ∀ j : Bool, ∃ x ∈ h, c' x = j := by
  classical
  let := Fintype.ofFinite X
  let w (x : X) (b : Bool) : ℝ := if b = c x then 1 - p else p
  have hw (x : X) : ∑ b, w x b = 1 := by
    rw [Fintype.sum_bool]; cases h : c x <;> simp [w, h]
  have hw₀ (x : X) (b : Bool) : 0 ≤ w x b := by dsimp [w]; split_ifs <;> linarith
  have hw₁ (x : X) (b : Bool) : w x b ≤ 1 - p := by dsimp [w]; split_ifs <;> linarith
  let W (t : X → Bool) := ∏ x, w x (t x)
  let M (S : Finset (X → Bool)) := ∑ t ∈ S, W t
  have hW (t : X → Bool) : 0 ≤ W t := prod_nonneg fun x _ => hw₀ x _
  have htotal : M univ = 1 := by
    dsimp only [M, W]; rw [← Fintype.prod_sum]; exact Fintype.prod_eq_one _ hw
  let lost (d : Finset X) := repairBox d (fun x => !(c x))
  let miss (h : Finset X) (j : Bool) := repairBox h (fun _ => !j)
  have hlost (d : Finset X) : M (lost d) = p ^ d.card := by
    dsimp only [M, W, lost]; rw [mass_repairBox w hw]; simp [w]
  have hmiss (h : Finset X) (j : Bool) : M (miss h j) ≤ (1 - p) ^ h.card := calc
    _ = ∏ x ∈ h, w x (!j) := mass_repairBox w hw _ _
    _ ≤ ∏ _x ∈ h, (1 - p) := prod_le_prod (fun x _ => hw₀ x _) (fun x _ => hw₁ x _)
    _ = _ := prod_const _
  let BD := D.biUnion lost
  let BH := H.biUnion fun h => univ.biUnion (miss h)
  have hBD : M BD ≤ ∑ d ∈ D, p ^ d.card :=
    (weight_biUnion_le W hW D lost).trans_eq (sum_congr rfl fun d _ => hlost d)
  have hBH : M BH ≤ 2 * ∑ h ∈ H, (1 - p) ^ h.card := calc
    _ ≤ ∑ h ∈ H, M (univ.biUnion (miss h)) := weight_biUnion_le W hW _ _
    _ ≤ ∑ h ∈ H, ∑ _j : Bool, (1 - p) ^ h.card := sum_le_sum fun h _ =>
      (weight_biUnion_le W hW univ (miss h)).trans (sum_le_sum fun j _ => hmiss h j)
    _ = _ := by simp [mul_sum]
  have hbad : M (BD ∪ BH) < 1 :=
    (weight_union_le W hW BD BH).trans_lt ((add_le_add hBD hBH).trans_lt hfail)
  obtain ⟨t, ht⟩ : ∃ t, t ∉ BD ∪ BH := by
    by_contra! hall
    rw [eq_univ_iff_forall.mpr hall, htotal] at hbad
    exact (lt_irrefl _ hbad)
  refine ⟨t, ?_, ?_⟩
  · intro d hd
    by_contra! h
    exact ht (mem_union_left BH (mem_biUnion.mpr ⟨d, hd,
      mem_repairBox.mpr fun x hx => Bool.eq_not_of_ne (h x hx)⟩))
  · intro h hh j
    by_contra! he
    exact ht (mem_union_right BD (mem_biUnion.mpr ⟨h, hh, mem_biUnion.mpr ⟨j, mem_univ _,
      mem_repairBox.mpr fun x hx => Bool.eq_not_of_ne (he x hx)⟩⟩))

/-- Paying for at most `2^r` tests, with two spare bits in the exponent. -/
private theorem repair_sum_le_quarter {I : Type*} {s : Finset I} {r : ℕ} {f : I → ℝ}
    (hs : s.card ≤ 2 ^ r) (hf : ∀ i ∈ s, f i ≤ (1 / 2 : ℝ) ^ (r + 2)) :
    ∑ i ∈ s, f i ≤ 1 / 4 := calc
  _ ≤ ∑ _i ∈ s, (1 / 2 : ℝ) ^ (r + 2) := sum_le_sum hf
  _ = (s.card : ℝ) * (1 / 2 : ℝ) ^ (r + 2) := by simp
  _ ≤ (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (r + 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

/-- In a block of `U` coordinates, the probability of avoiding a bit of
probability at least `1/U` is at most `exp(-1) ≤ 1/2`. -/
private theorem repair_block_le_half {U : ℕ} (hU : 1 ≤ U) :
    (1 - 1 / (U : ℝ)) ^ U ≤ 1 / 2 := calc
  _ ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hU)
  _ ≤ _ := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

/-- Numeric form for arbitrary sizes `k,T` and log-cardinality bound `r` on
`H`. Use flip denominator `U = 2^((A+2)*B)`: the `D` tests cost at most
`1/4` in total, and each of the two missing-bit tests for `H` costs at most
`1/4` in total. -/
theorem exists_repair_of_le {A B k T r : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k)
    (hbudget : 2 * 2 ^ ((A + 2) * B) * (r + 2) ≤ T)
    {X : Type*} [Finite X] (c : X → Bool) (D H : Finset (Finset X))
    (hD : D.card ≤ 2 ^ (A * k)) (hdlen : ∀ d ∈ D, k ≤ B * d.card)
    (hH : H.card ≤ 2 ^ r) (hhlen : ∀ h ∈ H, T ≤ 2 * h.card) :
    ∃ c' : X → Bool, (∀ d ∈ D, ∃ x ∈ d, c' x = c x) ∧
      ∀ h ∈ H, ∀ j : Bool, ∃ x ∈ h, c' x = j := by
  let q := (A + 2) * B
  let U : ℕ := 2 ^ q
  let p : ℝ := (1 / 2) ^ q
  have hq : 1 ≤ q := Nat.mul_pos (by omega) hB
  have hU : 1 ≤ U := Nat.one_le_pow _ _ (by decide)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hp' : p ≤ 1 / 2 := calc
    _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
    _ = _ := pow_one _
  have hblock : (1 - p) ^ U ≤ 1 / 2 := by
    have he : p = 1 / (U : ℝ) := by simp [p, U, div_pow]
    rw [he]; exact repair_block_le_half hU
  apply exists_repair_of_sum_lt_one c D H hp hp'
  have hds : ∑ d ∈ D, p ^ d.card ≤ 1 / 4 := by
    apply repair_sum_le_quarter hD
    intro d hd
    have hlen : A * k + 2 ≤ q * d.card := calc
      _ ≤ (A + 2) * k := by rw [add_mul]; omega
      _ ≤ (A + 2) * (B * d.card) := Nat.mul_le_mul_left _ (hdlen d hd)
      _ = _ := (Nat.mul_assoc ..).symm
    dsimp only [p]; rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
  have hhs : ∑ h ∈ H, (1 - p) ^ h.card ≤ 1 / 4 := by
    apply repair_sum_le_quarter hH
    intro h hh
    have hlen : U * (r + 2) ≤ h.card := by
      have h₂ : 2 * U * (r + 2) ≤ 2 * h.card := hbudget.trans (hhlen h hh)
      rw [Nat.mul_assoc] at h₂
      exact Nat.le_of_mul_le_mul_left h₂ (by decide)
    calc
      _ ≤ (1 - p) ^ (U * (r + 2)) := pow_le_pow_of_le_one (by linarith) (by linarith) hlen
      _ = ((1 - p) ^ U) ^ (r + 2) := pow_mul ..
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (by linarith) _) hblock _
  linarith only [hds, hhs]

/-- An explicit cutoff for the repair budget when `r = 3*n^11` and `T = n^12`. -/
theorem repair_budget_of_ge {U n : ℕ} (hn : 1 ≤ n) (hnU : 10 * U ≤ n) :
    2 * U * (3 * n ^ 11 + 2) ≤ n ^ 12 := by
  have hpow : 1 ≤ n ^ 11 := Nat.one_le_pow _ _ hn
  calc
    _ ≤ 2 * U * (5 * n ^ 11) := Nat.mul_le_mul_left _ (by omega)
    _ = (10 * U) * n ^ 11 := by ring
    _ ≤ n * n ^ 11 := Nat.mul_le_mul_right _ hnU
    _ = _ := by ring

universe u

/-- For fixed `A,B`, one may take `n ≥ 10 * 2^((A+2)*B)`, independently
of the finite type, premask, and test families. -/
theorem eventually_exists_repair (A B : ℕ) (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (X : Type u) [Finite X] (c : X → Bool) (D H : Finset (Finset X)),
        D.card ≤ 2 ^ (A * n ^ 20) → (∀ d ∈ D, n ^ 20 ≤ B * d.card) →
        H.card ≤ 2 ^ (3 * n ^ 11) → (∀ h ∈ H, n ^ 12 ≤ 2 * h.card) →
        ∃ c' : X → Bool, (∀ d ∈ D, ∃ x ∈ d, c' x = c x) ∧
          ∀ h ∈ H, ∀ j : Bool, ∃ x ∈ h, c' x = j := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
    Filter.eventually_ge_atTop (10 * 2 ^ ((A + 2) * B))] with n hn hnU
  intro X _ c D H hD hdlen hH hhlen
  exact exists_repair_of_le hB (Nat.one_le_pow _ _ hn) (repair_budget_of_ge hn hnU)
    c D H hD hdlen hH hhlen

end E138
