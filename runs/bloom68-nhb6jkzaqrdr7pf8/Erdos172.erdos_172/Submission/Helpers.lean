import FormalConjecturesUtil

set_option linter.style.moduleDocstring false

namespace Erdos172

lemma extract_two {n : ℕ} {color : ℕ → Fin n} {A : Finset ℕ} (hcard : A.card ≥ 2)
    {c : Fin n} (hmono : ∀ (S : Finset A), S.Nonempty → color (∑ x ∈ S, (x : ℕ)) = c ∧ color (∏ x ∈ S, (x : ℕ)) = c) :
    ∃ x y : ℕ, x ∈ A ∧ y ∈ A ∧ x < y ∧
      color x = c ∧ color y = c ∧ color (x + y) = c ∧ color (x * y) = c := by
  have h1 : 1 < A.card := by omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp h1
  have col_single : ∀ z (hz : z ∈ A), color z = c := by
    intro z hz
    have hS : ({⟨z, hz⟩} : Finset A).Nonempty := Finset.singleton_nonempty _
    have := (hmono {⟨z, hz⟩} hS).1
    simpa using this
  have col_pair : ∀ z w (hz : z ∈ A) (hw : w ∈ A), z ≠ w → color (z + w) = c ∧ color (z * w) = c := by
    intro z w hz hw hne
    let z' : A := ⟨z, hz⟩
    let w' : A := ⟨w, hw⟩
    have hne' : z' ≠ w' := by intro h; apply hne; exact congrArg Subtype.val h
    have hS : ({z', w'} : Finset A).Nonempty := Finset.insert_nonempty _ _
    have h := hmono {z', w'} hS
    rw [Finset.sum_pair hne', Finset.prod_pair hne'] at h
    exact h
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨hsum, hprod⟩ := col_pair a b ha hb hab
    exact ⟨a, b, ha, hb, hlt, col_single a ha, col_single b hb, hsum, hprod⟩
  · obtain ⟨hsum, hprod⟩ := col_pair b a hb ha (Ne.symm hab)
    exact ⟨b, a, hb, ha, hgt, col_single b hb, col_single a ha, hsum, hprod⟩

def V (z : ℕ) : ℕ := padicValNat 2 z
def L (z : ℕ) : ℕ := Nat.log2 z
def B_V (z : ℕ) : ℕ := Nat.log2 (V z)
def B_L (z : ℕ) : ℕ := Nat.log2 (L z)

lemma pow_log2_le {n : ℕ} (hn : n ≠ 0) : 2 ^ Nat.log2 n ≤ n :=
  Nat.log2_self_le hn

lemma lt_pow_log2_succ {n : ℕ} : n < 2 ^ (Nat.log2 n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (Nat.log2_lt hn).mp (lt_add_one _)

lemma log2_eq_of_bounds {n k : ℕ} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) :
    Nat.log2 n = k := by
  have hn : n ≠ 0 := by
    have : 0 < 2 ^ k := by positivity
    omega
  have hle : k ≤ Nat.log2 n := (Nat.le_log2 hn).mpr h1
  have hlt : Nat.log2 n < k + 1 := (Nat.log2_lt hn).mpr h2
  omega

lemma log2_add_eq {a b : ℕ} (hb : b ≠ 0) (hab : Nat.log2 a ≤ Nat.log2 b)
    (hmod : Nat.log2 (a + b) % 4 = Nat.log2 b % 4) :
    Nat.log2 (a + b) = Nat.log2 b := by
  set k := Nat.log2 b
  have h1 : 2 ^ k ≤ a + b := le_trans (pow_log2_le hb) (Nat.le_add_left b a)
  have ha2 : a < 2 ^ (k + 1) := lt_of_lt_of_le lt_pow_log2_succ (Nat.pow_le_pow_right (by omega) (by omega))
  have hb2 : b < 2 ^ (k + 1) := lt_pow_log2_succ
  have h2 : a + b < 2 ^ (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ]
    omega
  have hab_ne : a + b ≠ 0 := by omega
  have hge : k ≤ Nat.log2 (a + b) := (Nat.le_log2 hab_ne).mpr h1
  have hlt : Nat.log2 (a + b) < k + 2 := (Nat.log2_lt hab_ne).mpr h2
  omega

lemma pow_pow_B_L_le {z : ℕ} (hz : z ≥ 2) : 2 ^ (2 ^ B_L z) ≤ z := by
  have hL : L z ≠ 0 := by
    unfold L
    have : 1 ≤ Nat.log2 z := (Nat.le_log2 (by omega)).mpr (by omega)
    omega
  have h1 : 2 ^ B_L z ≤ L z := pow_log2_le hL
  exact le_trans (Nat.pow_le_pow_right (by omega) h1) (pow_log2_le (by omega))

lemma lt_pow_pow_B_L_succ (z : ℕ) : z < 2 ^ (2 ^ (B_L z + 1)) := by
  have h1 : L z + 1 ≤ 2 ^ (B_L z + 1) := lt_pow_log2_succ
  exact lt_of_lt_of_le lt_pow_log2_succ (Nat.pow_le_pow_right (by omega) h1)

lemma B_L_eq_of_bounds {z k : ℕ} (h1 : 2 ^ (2 ^ k) ≤ z) (h2 : z < 2 ^ (2 ^ (k + 1))) :
    B_L z = k := by
  have hz : z ≠ 0 := by
    have : 0 < 2 ^ (2 ^ k) := by positivity
    omega
  have hL1 : 2 ^ k ≤ L z := (Nat.le_log2 hz).mpr h1
  have hL2 : L z < 2 ^ (k + 1) := (Nat.log2_lt hz).mpr h2
  exact log2_eq_of_bounds hL1 hL2

lemma div_add_mod_five_ne {a d k : ℕ} (hd1 : 2 ^ k ≤ d) (hd2 : d < 4 * 2 ^ k) :
    ((a + d) / 2 ^ k) % 5 ≠ (a / 2 ^ k) % 5 := by
  have hpos : 0 < 2 ^ k := by positivity
  have hdiv1 : a / 2 ^ k + 1 ≤ (a + d) / 2 ^ k := by
    have : a + 2 ^ k ≤ a + d := by omega
    calc a / 2 ^ k + 1 = (a + 2 ^ k) / 2 ^ k := (Nat.add_div_right a hpos).symm
      _ ≤ (a + d) / 2 ^ k := Nat.div_le_div_right this
  have hdiv2 : (a + d) / 2 ^ k ≤ a / 2 ^ k + 4 := by
    have hlt : a + d < a + 4 * 2 ^ k := by omega
    have hle : (a + d) / 2 ^ k ≤ (a + 4 * 2 ^ k) / 2 ^ k := Nat.div_le_div_right (le_of_lt hlt)
    rw [Nat.add_mul_div_right _ _ hpos] at hle
    omega
  omega

end Erdos172
