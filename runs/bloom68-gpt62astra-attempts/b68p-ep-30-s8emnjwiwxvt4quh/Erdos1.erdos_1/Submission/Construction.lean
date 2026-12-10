import Submission.Gadget
import Submission.Lift
import Submission.Moduli
import Submission.Bridge

/-!
# Iteration of the block substitution

For each old weight, use a different coprime modulus. Multiplication by the
product of the other moduli permits reduction one block at a time. A block
has one more digit than the exponent in `q - 1 = 2^(2^t)`, and its largest
entry costs at most `5*q/6`. With the product of the small errors `q/(q-1)`
bounded by `16/15`, an iteration contracts the normalized maximum by `8/9`.
-/

namespace SplitDSS

/-- An upper bound on the normalized maximum realized by a nonempty indexed family. -/
private def Realizable (x : ℝ) : Prop :=
  ∃ (ι : Type) (f : Fintype ι), Nonempty ι ∧ ∃ a : ι → ℕ,
    @Independent ι f a ∧ (∀ i, 0 < a i) ∧
    ∀ i, (a i : ℝ) ≤ x * 2 ^ (@Fintype.card ι f)

private theorem contract {x : ℝ} (hx : 0 ≤ x) (H : Realizable x) :
    Realizable (x * (8 / 9)) := by
  classical
  obtain ⟨ι, f, hne, a, ha, hpos, hb⟩ := H
  let _ : Fintype ι := f
  obtain ⟨t, ht, hinj, hc, hcost⟩ := choose_moduli a hpos
  let r (i : ι) := bits (t i)
  let q (i : ι) := Nat.fermatNumber (t i)
  let B (i : ι) : Block (r i) (q i) := gadget (t i) (ht i)
  have hq (i : ι) : 0 < q i := (Nat.two_lt_fermatNumber _).trans' (by decide)
  have hrest (i : ι) : 0 < rest q i := Finset.prod_pos fun j _ => hq j
  have hp : Pairwise fun i j => Nat.Coprime (q i) (q j) :=
    fun _ _ h => Nat.coprime_fermatNumber_fermatNumber (hinj.ne h)
  let J := Σ i, Fin (r i)
  let w (z : J) := a z.1 * rest q z.1 * (B z.1).b z.2
  have hJ : Nonempty J := by
    obtain ⟨i⟩ := hne
    exact ⟨⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩⟩
  refine ⟨J, inferInstance, hJ, w, lift_independent a ha r q hq hp hc B,
    fun z => Nat.mul_pos (Nat.mul_pos (hpos _) (hrest _)) ((B _).pos z.2), ?_⟩
  let s := ∑ i, 2 ^ t i
  have hcard : Fintype.card J = Fintype.card ι + s := by
    simp [J, r, bits, Finset.sum_add_distrib, s, Nat.add_comm]
  have hprod : (∏ i, (q i : ℝ)) ≤ (16 / 15 : ℝ) * 2 ^ s := by
    change (∏ i, ((q i : ℝ) / (2 : ℝ) ^ (2 ^ t i : ℕ))) ≤ 16 / 15 at hcost
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum] at hcost
    exact (div_le_iff₀ (by positivity)).mp hcost
  rintro ⟨i, j⟩
  have hsize : ((B i).b j : ℝ) ≤ 5 / 6 * (q i : ℝ) := by
    have h : (6 : ℝ) * ((B i).b j : ℝ) ≤ 5 * (q i : ℝ) := by exact_mod_cast (B i).bound j
    linarith
  have hfull : (rest q i : ℝ) * (q i : ℝ) = ∏ j, (q j : ℝ) := by
    exact_mod_cast rest_mul q i
  change ((a i * rest q i * (B i).b j : ℕ) : ℝ) ≤ _
  rw [hcard, pow_add]
  push_cast
  calc
    _ ≤ (a i : ℝ) * (rest q i : ℝ) * (5 / 6 * (q i : ℝ)) := by gcongr
    _ = (5 / 6 : ℝ) * (a i : ℝ) * (∏ j, (q j : ℝ)) := by rw [← hfull]; ring
    _ ≤ 5 / 6 * (x * 2 ^ Fintype.card ι) * ((16 / 15 : ℝ) * 2 ^ s) := by gcongr; exact hb i
    _ = _ := by ring

private theorem iterated (k : ℕ) : Realizable ((8 / 9 : ℝ) ^ k) := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => 1, ?_, by simp, ?_⟩
    · intro c _ hs i
      simpa using hs
    · simp
  | succ k ih =>
    rw [pow_succ]
    exact contract (by positivity) ih

/-- Arbitrarily small normalized maximum, for positive integers with distinct subset sums. -/
theorem small_sets (C : ℝ) (hC : 0 < C) : ∃ (N : ℕ) (A : Finset ℕ),
    N ≠ 0 ∧ (N : ℝ) ≤ C * 2 ^ A.card ∧ A ⊆ Finset.Icc 1 N ∧
    (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (8 / 9 : ℝ) ^ k < C := exists_pow_lt_of_lt_one hC (by norm_num)
  obtain ⟨ι, f, hne, a, ha, hpos, hb⟩ := iterated k
  let _ : Fintype ι := f
  let _ : Nonempty ι := hne
  obtain ⟨N, A, hcard, hN, hW, hin, hi⟩ := to_finset a ha hpos _ hb
  exact ⟨N, A, hN, hW.trans (hcard ▸ mul_le_mul_of_nonneg_right hk.le (by positivity)), hin, hi⟩

end SplitDSS
