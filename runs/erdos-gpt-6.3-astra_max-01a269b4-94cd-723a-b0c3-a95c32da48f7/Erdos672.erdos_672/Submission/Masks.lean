import Submission.Labels

/-!
Encode the indices of odd valuation at each prime in a natural number. Columns
can be xor'ed to obtain additional conditions from quadratic characters.
-/

namespace Erdos672.Masks

variable {k i j p v w n d q : ℕ}

def bits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => bits k f ||| ((f k).toNat <<< k)

theorem bit_bits (k : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (bits k f).testBit i = (decide (i < k) && f i) := by
  induction k with
  | zero => simp [bits]
  | succ k ih =>
    rw [bits, Nat.testBit_or, ih, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat]
    rcases lt_trichotomy i k with h | h | h
    · simp [h, Nat.lt_succ_of_lt h, show ¬i ≥ k by omega]
    · subst i; simp
    · simp [show ¬i < k by omega, show ¬i < k+1 by omega, show i-k ≠ 0 by omega]

/-- Parity of the first k bits. -/
def par : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, v => par k v ^^ v.testBit k

theorem par_xor (k v w : ℕ) : par k (v ^^^ w) = (par k v ^^ par k w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [par, par, par, ih, Nat.testBit_xor]
    cases par k v <;> cases par k w <;> cases v.testBit k <;> cases w.testBit k <;> rfl

@[simp] theorem par_zero (k : ℕ) : par k 0 = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [par, ih]

theorem par_pow (hi : i < k) : par k (2 ^ i) = true := by
  suffices ∀ t, par t (2 ^ i) = decide (i < t) by simp [this, hi]
  intro t
  induction t with
  | zero => simp [par]
  | succ t ih =>
    rw [par, ih, Nat.testBit_two_pow]
    rcases lt_trichotomy i t with h | h | h
    · simp [h, h.ne, Nat.lt_succ_of_lt h]
    · subst t; simp
    · simp [show ¬i < t by omega, show ¬i < t+1 by omega, h.ne']

def Short (k v : ℕ) : Prop := ∀ i, k ≤ i → v.testBit i = false

theorem short_bits (k : ℕ) (f : ℕ → Bool) : Short k (bits k f) := by
  intro i hi
  simp [bit_bits, not_lt.mpr hi]

theorem Short.xor (hv : Short k v) (hw : Short k w) : Short k (v ^^^ w) := by
  intro i hi
  simp [hv i hi, hw i hi]

/-- Correct one missing bit of an even-parity column, when possible. -/
def fill (k z v : ℕ) := if par k v then v ^^^ z else v

theorem fill_ok {z : ℕ} (hv : Short k v) (hw : Short k w)
    (hs : ∀ i j, z.testBit i → z.testBit j → i = j)
    (hp : par k v = false)
    (h : ∀ i < k, z.testBit i = false → w.testBit i = v.testBit i) :
    fill k z w = v ∧ par k (fill k z w) = false := by
  suffices fill k z w = v by rw [this]; exact ⟨rfl, hp⟩
  unfold fill
  by_cases he : w = v
  · rw [he, hp]; rfl
  obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne he
  have hik : i < k := by
    by_contra! hi'
    simp [hw _ hi', hv _ hi'] at hi
  have hzi : z.testBit i = true := by
    cases hbi : z.testBit i
    · exact (hi (h i hik hbi)).elim
    · rfl
  have hz' : z = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow, Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨hs i j hzi, fun e => e ▸ hzi⟩
  have hzv : w ^^^ z = v := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor]
    by_cases hij : i = j
    · subst j
      rw [hzi]
      cases h1 : w.testBit i <;> cases h2 : v.testBit i <;> simp [h1, h2] at hi ⊢
    · have hbj : z.testBit j = false := by
        rw [hz', Nat.testBit_two_pow]
        simp [hij]
      rw [hbj, Bool.xor_false]
      rcases lt_or_ge j k with hj | hj
      · exact h j hj hbj
      · rw [hw _ hj, hv _ hj]
  have hpe := congrArg (par k) hzv
  rw [par_xor, hp, hz', par_pow hik] at hpe
  cases hpw : par k w
  · simp [hpw] at hpe
  · exact hzv

open Finset

private theorem par_sum (k v : ℕ) :
    (par k v).toNat = (∑ i ∈ range k, (v.testBit i).toNat) % 2 := by
  induction k with
  | zero => simp [par]
  | succ k ih =>
    rw [par, sum_range_succ, Nat.add_mod, ← ih]
    cases par k v <;> cases v.testBit k <;> rfl

noncomputable def col (n d k p : ℕ) : ℕ :=
  bits k (fun i => (n + i * d).factorization p % 2 == 1)

theorem short_col (n d k p : ℕ) : Short k (col n d k p) := short_bits _ _

theorem col_bit (n d p : ℕ) (hi : i < k) :
    (col n d k p).testBit i = ((n + i * d).factorization p % 2 == 1) := by
  simp [col, bit_bits, hi]

theorem col_val (n d p : ℕ) (hi : i < k) :
    ((col n d k p).testBit i).toNat = (n + i * d).factorization p % 2 := by
  rw [col_bit _ _ _ hi]
  rcases Nat.mod_two_eq_zero_or_one ((n + i * d).factorization p) with he | he <;> rw [he] <;> rfl

theorem par_col (p : ℕ) (hn : 0 < n) (he : apProd n d k = q ^ 2) :
    par k (col n d k p) = false := by
  have h : (par k (col n d k p)).toNat = 0 := by
    rw [par_sum]
    have hsum : (∑ i ∈ range k, ((col n d k p).testBit i).toNat) =
        ∑ i ∈ range k, (n + i * d).factorization p % 2 := by
      exact sum_congr rfl fun i hi => col_val _ _ _ (mem_range.mp hi)
    rw [hsum, ← sum_nat_mod]
    have hx := congrArg (fun a => a.factorization p) he
    simp only [apProd, Nat.factorization_prod_apply (g := fun i => n + i * d)
      (fun i _ => (Nat.add_pos_left hn _).ne'), Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul] at hx
    rw [hx, Nat.mul_mod_right]
  cases hv : par k (col n d k p) <;> simp_all

def coeff (p : ℕ) (b : Bool) := if b then p else 1

theorem as_prod {S : Finset ℕ} (hs : ∀ p : ℕ, p.Prime → p < k → p ∈ S)
    (hn : 0 < n) (hc : n.Coprime d) (he : apProd n d k = q ^ 2) (hi : i < k) :
    label 2 (n + i * d) = ∏ p ∈ S, coeff p ((col n d k p).testBit i) := by
  let a := label 2 (n + i * d)
  have hpos : 0 < a := label_pos _ _
  have hsub : a.factorization.support ⊆ S := by
    intro p hp
    obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hs p hpr (label_ap_bound hn hc he hi hpr hpd)
  have hf (p : ℕ) : p ^ a.factorization p = coeff p ((col n d k p).testBit i) := by
    have ht : a.factorization p = ((col n d k p).testBit i).toNat := by
      rw [col_val _ _ _ hi]; exact label_val ..
    rw [ht]
    cases (col n d k p).testBit i <;> simp [coeff]
  calc
    _ = a.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hpos.ne').symm
    _ = ∏ p ∈ S, p ^ a.factorization p := by
      rw [Finsupp.prod]
      exact prod_subset hsub (fun p _ h => by rw [Finsupp.notMem_support_iff.mp h, pow_zero])
    _ = _ := prod_congr rfl fun p _ => hf _

/-- All nonzero bits must lie in one residue class. -/
def valid (k p v : ℕ) : Bool := (List.range p).any fun j =>
  v &&& (bits k fun i => i % p == j) == v

private theorem col_class (hp : p.Prime) (hc : n.Coprime d) :
    ∃ h < p, ∀ i < k, (col n d k p).testBit i → i % p = h := by
  have hd (i : ℕ) (hi : i < k) (ht : (col n d k p).testBit i) : p ∣ n + i*d := by
    rw [col_bit _ _ _ hi, beq_iff_eq] at ht
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at ht
    omega
  by_cases ex : ∃ i < k, (col n d k p).testBit i
  · obtain ⟨j, hj, ht⟩ := ex
    refine ⟨j % p, Nat.mod_lt _ hp.pos, ?_⟩
    intro i hi hs
    change i ≡ j [MOD p]
    rcases lt_trichotomy i j with hl | hl | hl
    · exact (Nat.modEq_iff_dvd' hl.le).mpr
        (progression_prime_dvd hc (hd i hi hs) (hd j hj ht) hl)
    · rw [hl]
    · exact ((Nat.modEq_iff_dvd' hl.le).mpr
        (progression_prime_dvd hc (hd j hj ht) (hd i hi hs) hl)).symm
  · exact ⟨0, hp.pos, fun i hi hs => (ex ⟨i, hi, hs⟩).elim⟩

theorem valid_col (k : ℕ) (hp : p.Prime) (hc : n.Coprime d) :
    valid k p (col n d k p) := by
  obtain ⟨h, hh, hr⟩ := col_class (k := k) hp hc
  refine List.any_eq_true.mpr ⟨h, List.mem_range.mpr hh, beq_iff_eq.mpr ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, bit_bits]
  rcases lt_or_ge i k with hi | hi
  · cases ht : (col n d k p).testBit i
    · rfl
    · simp [hi, hr _ hi ht]
  · simp [short_col n d k p i hi]

private def part (p h : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 =>
    let r := part p h k
    if k % p == h then r ++ r.map (fun x => x ||| (1 <<< k)) else r

private theorem part_complete {h : ℕ} {f : ℕ → Bool}
    (hr : ∀ i < k, f i → i % p = h) : bits k f ∈ part p h k := by
  induction k with
  | zero => simp [bits, part]
  | succ k ih =>
    have ih' := ih fun i hi => hr i (Nat.lt_succ_of_lt hi)
    rw [part, bits]
    cases he : f k
    · simp; split <;> simp [ih']
    · rw [if_pos (beq_iff_eq.mpr (hr k (by omega) he))]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih', rfl⟩)

/-- The even subsets of one residue class, with the empty set listed once. -/
def rows (k p : ℕ) : List ℕ :=
  0 :: ((List.range p).flatMap fun j => part p j k).filter (fun x => x != 0 && !par k x)

theorem col_mem (hp : p.Prime) (hn : 0 < n) (hc : n.Coprime d) (he : apProd n d k = q ^ 2) :
    col n d k p ∈ rows k p := by
  obtain ⟨h, hh, hr⟩ := col_class (k := k) hp hc
  rw [rows, List.mem_cons]
  by_cases hz : col n d k p = 0
  · exact .inl hz
  right
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh, ?_⟩,
    by simp [hz, par_col p hn he]⟩
  apply part_complete
  intro i hi ht
  exact hr i hi (by simp [col_bit _ _ _ hi, ht])

end Erdos672.Masks
