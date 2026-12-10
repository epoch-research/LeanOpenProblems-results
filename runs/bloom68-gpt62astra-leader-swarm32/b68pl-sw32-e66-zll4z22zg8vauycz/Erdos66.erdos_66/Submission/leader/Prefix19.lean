import FormalConjecturesUtil

/-! Rounding in the slope layer carried by the lower, unrestricted prefix. -/

namespace Erdos66.CRV
open Finset

/-- Multiplicities of the residue classes when a prefix of length `n` is read modulo `k`. -/
theorem sum_range_mod_expand (k n : ℕ) (hk : 0 < k) (f : ℕ → ℝ) :
    (∑ x ∈ range n, f (x % k)) =
      ∑ r ∈ range k, ((n / k : ℕ) + (if r < n % k then (1 : ℝ) else 0)) * f r := by
  rw [← sum_fiberwise_of_maps_to (g := (· % k)) (t:=range k)
    (s := range n) (fun i _ => mem_range.mpr (Nat.mod_lt i hk)) (fun x => f (x % k))]
  apply sum_congr rfl
  intro r hr
  have hrk := mem_range.mp hr
  let S := (range n).filter (fun x => x % k = r)
  change ∑ x ∈ S, f (x % k) = _
  rw [sum_congr rfl (g:=fun _ => f r) (fun x hx => congrArg f (mem_filter.mp hx).2),
    sum_const, nsmul_eq_mul]
  have hs : S = (range n).filter (fun x => x ≡ r [MOD k]) := by
    ext x; simp [S, Nat.ModEq, Nat.mod_eq_of_lt hrk]
  have hc := Nat.count_modEq_card n hk r
  rw [Nat.count_eq_card_filter_range, ← hs, Nat.mod_eq_of_lt hrk] at hc
  rw [hc]
  split_ifs <;> simp

/-- Prefix residue counts have discrepancy at most the number of residue classes times a
uniform bound on individual entries. -/
theorem abs_sum_range_mod_sub_mean {k n : ℕ} (hk : 0 < k) (f : ℕ → ℝ) {B : ℝ}
    (hb : ∀ r < k, |f r| ≤ B) :
    |(∑ x ∈ range n, f (x % k)) - (n : ℝ) / k * (∑ r ∈ range k, f r)| ≤ (k:ℝ)*B := by
  rw [sum_range_mod_expand _ _ hk, mul_sum, ←sum_sub_distrib]
  have h01 : 0 ≤ (n % k : ℕ) / (k : ℝ) ∧ (n % k : ℕ) / (k : ℝ) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one (by exact_mod_cast hk)]
      exact_mod_cast (Nat.mod_lt n hk).le
  have hqn : (n:ℝ) / k = (n/k:ℕ) + (n%k:ℕ) / (k:ℝ) := by
    have h : (n%k:ℕ) + (k:ℝ)*(n/k:ℕ) = n := by exact_mod_cast Nat.mod_add_div n k
    field_simp
    linarith
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _r ∈ range k, B := by
      apply sum_le_sum
      intro r hr
      rw [← sub_mul, abs_mul]
      have h1 : |((n / k : ℕ) + (if r < n%k then (1 : ℝ) else 0)) - (n:ℝ)/k| ≤ 1 := by
        rw [hqn, abs_le]
        split_ifs <;> constructor <;> linarith
      grw [h1]
      simpa using hb r (mem_range.mp hr)
    _ = _ := by simp

/-- Whole periods have *no* rounding loss. -/
theorem sum_range_mod_of_dvd {k n : ℕ} (hk : 0 < k) (hn : k ∣ n) (f : ℕ → ℝ) :
    (∑ x ∈ range n, f (x % k)) = (n : ℝ) / k * (∑ r ∈ range k, f r) := by
  rw [sum_range_mod_expand _ _ hk, mul_sum]
  simp only [Nat.mod_eq_zero_of_dvd hn, not_lt_zero, if_false, add_zero,
    Nat.cast_div hn (by exact_mod_cast hk.ne' : (k:ℝ)≠0)]

/-- An arbitrary interval loses at most two partial periods. -/
theorem abs_sum_Ico_mod_sub_mean {k a b : ℕ} (hk : 0 < k) (hab : a ≤ b) (f : ℕ → ℝ) {M : ℝ}
    (hm : ∀ r < k, |f r| ≤ M) :
    |(∑ x ∈ Ico a b, f (x % k)) - ((b : ℝ) - a) / k * (∑ r ∈ range k, f r)| ≤ 2 * k * M := by
  rw [sum_Ico_eq_sub _ hab]
  have h1 := abs_le.mp (abs_sum_range_mod_sub_mean (n := a) hk f hm)
  have h2 := abs_le.mp (abs_sum_range_mod_sub_mean (n := b) hk f hm)
  rw [sub_div, sub_mul, abs_le]
  constructor <;> linarith

/-- Opposite endpoint's low-prefix slope label, in terms of the lower endpoint's residue at
an arbitrary common period `q` divisible by `k`. Works on both sides of the carry split. -/
theorem complementary_residue_label {k q L s x : ℕ} (_hk : 0 < k) (hkq : k ∣ q) (hqL : q ∣ L)
    (hx : x < L) :
    (s + L - x) % L % k = (s % q + q - x % q) % k := by
  have hq : 0 < q := by
    by_contra! h; have hz : q = 0 := by omega
    have hL : L=0 := by simpa [hz] using hqL
    omega
  rw [Nat.mod_mod_of_dvd _ (dvd_trans hkq hqL)]
  have h1 : s + L ≡ s % q + q [MOD q] := by
    simp only [Nat.ModEq, Nat.add_mod_right, Nat.mod_mod]
    rw [Nat.add_mod]
    simp [Nat.mod_eq_zero_of_dvd hqL]
  exact (Nat.ModEq.sub (by omega) (by have hm := Nat.mod_lt x hq; omega) h1
    (show x ≡ x % q [MOD q] by simp [Nat.ModEq])).of_dvd hkq

/-- Terminal carry split of the bottom inactive block. Both endpoint periods divide `q` and
`q` divides `L`; `0≤s<L` is the low block of the fixed sum. Each carry has its own complete
period average; the only loss is rounding of a partial period at the carry boundary.
Here `false` denotes the no-carry block, `true` the carry block. -/
theorem prefix_carry_layer_mean {k₁ k₂ q L s : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk₁q : k₁ ∣ q) (hk₂q : k₂ ∣ q) (hqL : q ∣ L) (hs : s < L)
    (F : Bool → ℕ → ℕ → ℝ) {M : ℝ} (hM : ∀ c i j, i<k₁ → j<k₂ → |F c i j| ≤ M) :
    let G := fun c r => F c (r%k₁) ((s%q+q-r)%k₂)
    |(∑ x ∈ range L, F (decide (s<x)) (x%k₁) ((s+L-x)%L%k₂)) -
        (((s+1:ℕ):ℝ)/q * ∑ r∈range q, G false r) -
        (((L:ℝ) - (s+1:ℕ))/q * ∑ r∈range q, G true r)| ≤ 2 * q * M := by
  dsimp only
  let G := fun c r => F c (r%k₁) ((s%q+q-r)%k₂)
  have Hq : 0 < q := by
    by_contra! h; have hz : q = 0 := by omega
    have hL : L=0 := by simpa [hz] using hqL
    omega
  have H (c : Bool) : ∀ r < q, |G c r| ≤ M := fun r _ => hM c _ _ (Nat.mod_lt _ hk₁) (Nat.mod_lt _ hk₂)
  have hsL : s+1 ≤ L := hs
  have heq : (∑ x ∈ range L, F (decide (s<x)) (x%k₁) ((s+L-x)%L%k₂)) =
      (∑ x ∈ range (s+1), G false (x%q)) + (∑ x ∈ Ico (s+1) L, G true (x%q)) := by
    rw [← sum_range_add_sum_Ico _ hsL]
    congr 1
    · apply sum_congr rfl; intro i hi
      have h1 := mem_range.mp hi
      simp only [show ¬ (s < i) by omega, decide_false, complementary_residue_label hk₂ hk₂q hqL (by omega : i<L),
        G, Nat.mod_mod_of_dvd i hk₁q]
    · apply sum_congr rfl; intro i hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      simp only [show s < i by omega, decide_true, complementary_residue_label hk₂ hk₂q hqL h2,
        G, Nat.mod_mod_of_dvd i hk₁q]
  rw [heq, sum_Ico_eq_sub _ hsL, sum_range_mod_of_dvd Hq hqL (G true)]
  change |(∑ x ∈ range (s+1), G false (x%q)) + (_ - _) -
    ↑(s+1) / (q:ℝ) * (∑ r∈range q, G false r) - ((L:ℝ) - ↑(s+1))/(q:ℝ) * (∑ r∈range q, G true r)| ≤ _
  rw [sub_div, sub_mul, abs_le]
  have h₁ := abs_le.mp (abs_sum_range_mod_sub_mean (n:=s+1) Hq (G false) (H false))
  have h₂ := abs_le.mp (abs_sum_range_mod_sub_mean (n:=s+1) Hq (G true) (H true))
  constructor <;> linarith

/-- Complement modulo `q` is an involution on ordinary representatives. -/
theorem comp_residue_involutive {q : ℕ} (hq : 0 < q) (s : ℕ) {r : ℕ} (hr : r < q) :
    (s%q + q - (s%q + q-r)%q) % q = r := by
  let A := s%q + q
  have h1 : A ≥ r := by dsimp [A]; omega
  have h2 : A ≥ (A-r)%q := by
    have hA : q ≤ A := Nat.le_add_left q (s%q)
    exact (Nat.mod_lt (A-r) hq).le.trans hA
  have hc : r ≡ A - (A-r)%q [MOD q] := by
    calc r ≡ A - (A-r) [MOD q] := by rw [Nat.sub_sub_self h1]
         _ ≡ A - (A-r)%q [MOD q] := Nat.ModEq.sub (Nat.sub_le _ _) h2 .rfl
           (by simp [Nat.ModEq])
  simpa only [A, Nat.ModEq, Nat.mod_eq_of_lt hr] using hc.symm

/-- If the two slope periods are `k ∣ q ≤ 2*k`, the possible *integer* label sums in the
full layer average lie on at most three exact antidiagonals. The index map into ordered
pairs is injective by `comp_residue_involutive`. -/
theorem sum_labels_in_three_layers {k q s r : ℕ} (hk : 0 < k) (hkq : k ∣ q) (hqk : q ≤ 2*k)
    (hr : r < q) :
    ∃ t < 3, r%k + (s%q+q-r)%q = s%k + t*k := by
  have hq : 0 < q := by omega
  let A := r%k + (s%q+q-r)%q
  have hc : A % k = s%k := by
    dsimp [A]
    rw [Nat.mod_add_mod, Nat.add_mod r, Nat.mod_mod_of_dvd _ hkq, ←Nat.add_mod,
        Nat.add_sub_of_le (show r ≤ s%q+q by omega)]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hkq, Nat.mod_eq_zero_of_dvd hkq]
    simp
  refine ⟨A/k, (Nat.div_lt_iff_lt_mul hk).mpr ?_, ?_⟩
  · have h1 := Nat.mod_lt r hk
    have h2 := Nat.mod_lt (s%q+q-r) hq
    dsimp [A]; omega
  · rw [←hc, Nat.mul_comm, Nat.mod_add_div]

end Erdos66.CRV
#print axioms Erdos66.CRV.prefix_carry_layer_mean
#print axioms Erdos66.CRV.sum_labels_in_three_layers
