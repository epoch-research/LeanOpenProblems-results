import Submission.WalkBase

/-!
# From a charge certificate to distinct subset sums

The two blocks are indexed separately until signed relations on their sum type
have been ruled out. This gives distinctness of the entries as well as of
subset sums when passing to a finset of natural numbers.
-/

namespace SumDistinctWalk

private def binaryCharge {r : ℕ} (d : Fin r → ℤ) : ℤ :=
  ∑ j, 2 ^ j.val * d j

/-- A multiple of `q` cannot cancel a term of absolute value less than `q`
unless both vanish. -/
private theorem small_multiple {u q a : ℤ} (hb : |u| < q) (hz : u + q * a = 0) :
    u = 0 ∧ a = 0 := by
  have hu : u = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-a, by rw [mul_neg]; omega⟩ hb
  have hq : q ≠ 0 := ((abs_nonneg u).trans_lt hb).ne'
  have hqa : q * a = 0 := by simpa [hu] using hz
  exact ⟨hu, (mul_eq_zero.mp hqa).resolve_left hq⟩

/-- A signed binary block is strictly smaller than the next power of two;
if its value is zero, even its highest bit must vanish. -/
private theorem binaryCharge_spec {r : ℕ} (d : Fin r → ℤ)
    (hd : ∀ j, -1 ≤ d j ∧ d j ≤ 1) :
    |binaryCharge d| < 2 ^ r ∧ (binaryCharge d = 0 → ∀ j, d j = 0) := by
  induction r with
  | zero => simp [binaryCharge]
  | succ r ih =>
    obtain ⟨hb, hz⟩ := ih (fun j => d j.castSucc) (fun j => hd j.castSucc)
    have hsplit : binaryCharge d = binaryCharge (fun j : Fin r => d j.castSucc) +
        2 ^ r * d (Fin.last r) := Fin.sum_univ_castSucc _
    have hlast : |(2 : ℤ) ^ r * d (Fin.last r)| ≤ 2 ^ r := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℤ) ^ r)]
      simpa using mul_le_mul_of_nonneg_left (abs_le.mpr (hd (Fin.last r)))
        (by positivity : 0 ≤ (2 : ℤ) ^ r)
    rw [hsplit]
    constructor
    · calc
        |_ + _| ≤ _ := abs_add_le _ _
        _ < 2 ^ r + 2 ^ r := add_lt_add_of_lt_of_le hb hlast
        _ = _ := by rw [pow_succ]; ring
    · intro h
      obtain ⟨hu, ha⟩ := small_multiple hb h
      exact Fin.forall_fin_succ'.2 ⟨hz hu, ha⟩

private def taggedWeight {m : ℕ} (w : Fin m → ℕ) (G r : ℕ) : Fin m ⊕ Fin r → ℕ :=
  Sum.elim (fun i => w i + (2 ^ r - 1) * G) (fun j => 2 ^ j.val * G)

/-- Every signed zero relation on the shifted block and the tags is trivial. -/
private theorem taggedWeight_relation {m G r : ℕ} (w : Fin m → ℕ) (hc : Charge G w)
    (c : Fin m ⊕ Fin r → ℤ) (hc₁ : ∀ i, -1 ≤ c i ∧ c i ≤ 1)
    (hrel : (∑ i, (taggedWeight w G r i : ℤ) * c i) = 0) : ∀ i, c i = 0 := by
  let e (i : Fin m) := c (.inl i)
  let d (j : Fin r) := c (.inr j)
  let q := (2 : ℤ) ^ r
  let u := binaryCharge d
  let a := -((q - 1) * (∑ i, e i) + u)
  have hsplit : (∑ i, (w i : ℤ) * e i) + (q - 1) * G * (∑ i, e i) + G * u = 0 := calc
    _ = (∑ i, ((w i : ℤ) + (q - 1) * G) * e i) + ∑ j, (2 ^ j.val * (G : ℤ)) * d j := by
      simp only [add_mul, Finset.sum_add_distrib, u, binaryCharge, Finset.mul_sum, mul_assoc,
        mul_comm]
    _ = 0 := by
      rw [Fintype.sum_sum_type] at hrel
      simpa only [taggedWeight, Sum.elim_inl, Sum.elim_inr, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, q, e, d]
        using hrel
  have hclose : (∑ i, (w i : ℤ) * e i) = (G : ℤ) * a := by
    dsimp only [a]
    linear_combination hsplit
  obtain ⟨hs, he⟩ := hc e a (fun i => hc₁ (.inl i)) hclose
  have ha : a = -((q - 1) * a + u) := calc
    a = -((q - 1) * (∑ i, e i) + u) := rfl
    _ = _ := by rw [hs]
  have hqu : u + q * a = 0 := by linear_combination ha
  obtain ⟨hb, hd⟩ := binaryCharge_spec d (fun j => hc₁ (.inr j))
  obtain ⟨hu, ha₀⟩ := small_multiple hb hqu
  rintro (i | j)
  · exact he ha₀ i
  · exact hd hu j

/-- Turn equality of indexed subset sums into a ternary word by subtracting
membership indicators. -/
private theorem indexedSums_injective {ι : Type*} [Fintype ι] (v : ι → ℕ)
    (hv : ∀ c : ι → ℤ, (∀ i, -1 ≤ c i ∧ c i ≤ 1) →
      (∑ i, (v i : ℤ) * c i) = 0 → ∀ i, c i = 0) :
    (fun s : Finset ι => s.sum v).Injective := by
  classical
  intro s t h
  change s.sum v = t.sum v at h
  have hst : (∑ i ∈ s, (v i : ℤ)) = ∑ i ∈ t, (v i : ℤ) := by exact_mod_cast h
  let c (i : ι) : ℤ := (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)
  have hz := hv c (by intro i; dsimp only [c]; split_ifs <;> norm_num) (by
    simpa only [c, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Fintype.sum_ite_mem, sub_eq_zero] using hst)
  ext i
  have hi := hz i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [c, hs, ht] at hi ⊢

private theorem taggedWeight_mem {m G r : ℕ} (w : Fin m → ℕ) (hG : 0 < G)
    (hw : ∀ i, w i ≤ 2 ^ m) (hr : 0 < r) (x : Fin m ⊕ Fin r) :
    taggedWeight w G r x ∈ Finset.Icc 1 (2 ^ r * G + 2 ^ m) := by
  apply Finset.mem_Icc.mpr
  rcases x with i | j
  · dsimp [taggedWeight]
    have hq : 1 < 2 ^ r := Nat.one_lt_pow hr.ne' (by decide)
    have hp := Nat.mul_pos (Nat.sub_pos_of_lt hq) hG
    have hle := Nat.mul_le_mul_right G (Nat.sub_le (2 ^ r) 1)
    have hwi := hw i
    omega
  · dsimp [taggedWeight]
    have hp : 0 < 2 ^ j.val * G := by positivity
    have hle : 2 ^ j.val ≤ 2 ^ r := pow_le_pow_right₀ (by decide) j.isLt.le
    exact ⟨hp, (Nat.mul_le_mul_right G hle).trans (Nat.le_add_right _ _)⟩

/-- A charge certificate yields ordinary positive integers with all subset
sums distinct, by a common shift and the addition of scaled binary tags. -/
theorem exists_dissociated {m G : ℕ} (w : Fin m → ℕ) (hG : 0 < G)
    (hw : ∀ i, w i ≤ 2^m) (hc : Charge G w) (r : ℕ) (hr : 0 < r) :
    ∃ A : Finset ℕ, A.card = m + r ∧ A ⊆ Finset.Icc 1 ((2^r)*G + 2^m) ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let v := taggedWeight w G r
  have hsum := indexedSums_injective v (taggedWeight_relation w hc)
  let f : (Fin m ⊕ Fin r) ↪ ℕ := ⟨v, by
    intro i j hij
    apply Finset.singleton_inj.mp
    apply hsum
    simpa only [Finset.sum_singleton] using hij⟩
  refine ⟨Finset.univ.map f, by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact taggedWeight_mem w hG hw hr i
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
    obtain ⟨s', _, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hs)
    obtain ⟨t', _, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp ht)
    change (s'.map f).sum id = (t'.map f).sum id at hst
    rw [Finset.sum_map, Finset.sum_map] at hst
    have hst' : s'.sum v = t'.sum v := hst
    exact Subtype.ext (congrArg (Finset.map f) (hsum hst'))

end SumDistinctWalk
