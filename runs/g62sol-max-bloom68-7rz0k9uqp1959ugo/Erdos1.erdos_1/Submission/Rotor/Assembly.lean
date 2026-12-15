import Submission.Rotor.Core

/-!
# Assembling blocks into a sum-distinct set

At each extension, reduction modulo the new modulus isolates the new block's
fiber. Its charge changes by too much for the old row to cancel unless the
fiber parameter is zero.
-/

namespace ErdosRotor

private structure Row (m : ℕ) where
  n : ℕ
  Q : ℕ
  a : Fin n → ℤ
  positive : 0 < Q
  odd : Odd Q
  bounds : ∀ i, 0 < a i ∧ a i < 2 * (Q : ℤ)
  distinct : Function.Injective (bits a)
  compression : 4 ^ m * Q ≤ 3 ^ m * 2 ^ n

private lemma bits_append {n k : ℕ} (a : Fin n → ℤ) (b : Fin k → ℤ)
    (x : Config (n + k)) :
    bits (Fin.append a b) x = bits a (fun i => x (Fin.castAdd k i)) +
      bits b (fun i => x (Fin.natAdd n i)) := by
  simp only [bits, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma bits_mul {n : ℕ} (a : Fin n → ℤ) (x : Config n) (d : ℤ) :
    bits (fun i => d * a i) x = d * bits a x := by
  simp only [bits, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp

private lemma bits_shift {n : ℕ} (a : Fin n → ℤ) (x : Config n) (d : ℤ) :
    bits (fun i => d + a i) x = d * charge x + bits a x := by
  simp only [charge, bits, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp

private lemma Row.bits_bounds {m : ℕ} (r : Row m) (x : Config r.n) :
    0 ≤ bits r.a x ∧ bits r.a x ≤ 2 * (r.Q : ℤ) * r.n := by
  unfold bits
  constructor
  · exact Finset.sum_nonneg fun i _ => by cases x i <;> simp [(r.bounds i).1.le]
  · calc
      _ ≤ ∑ _ : Fin r.n, (2 * (r.Q : ℤ)) := Finset.sum_le_sum fun i _ => by
        cases x i with
        | false => simp
        | true => simpa using (r.bounds i).2.le
      _ = _ := by simp [Finset.sum_const, mul_comm]

private lemma Row.abs_bits_sub_le {m : ℕ} (r : Row m) (x y : Config r.n) :
    |bits r.a x - bits r.a y| ≤ 2 * (r.Q : ℤ) * r.n := by
  obtain ⟨hx₀, hx₁⟩ := r.bits_bounds x
  obtain ⟨hy₀, hy₁⟩ := r.bits_bounds y
  exact abs_le.mpr ⟨by omega, by omega⟩

private def Row.extend {m g : ℕ} (r : Row m) (B : Block g) (hg : 2 * r.n < g)
    (hcop : Nat.Coprime B.q r.Q) : Row (m + 1) := by
  let a := Fin.append (fun i => (B.q : ℤ) * r.a i)
    (fun i => (r.Q : ℤ) * ((B.q : ℤ) + B.a i))
  have hQ : 0 < (r.Q : ℤ) := by exact_mod_cast r.positive
  have hq : 0 < (B.q : ℤ) := by exact_mod_cast B.positive
  refine {
    n := r.n + B.k
    Q := r.Q * B.q
    a := a
    positive := Nat.mul_pos r.positive B.positive
    odd := r.odd.mul B.odd
    bounds := ?_
    distinct := ?_
    compression := ?_ }
  · intro i
    rw [Int.natCast_mul]
    refine Fin.addCases (motive := fun i => 0 < a i ∧ a i < 2 * ((r.Q : ℤ) * B.q)) ?_ ?_ i
    · intro j
      simp only [a, Fin.append_left]
      refine ⟨mul_pos hq (r.bounds j).1, ?_⟩
      calc
        _ < (B.q : ℤ) * (2 * (r.Q : ℤ)) := mul_lt_mul_of_pos_left (r.bounds j).2 hq
        _ = _ := by ring
    · intro j
      simp only [a, Fin.append_right]
      obtain ⟨hl, hu⟩ := abs_lt.mp (B.coefficient_bound j)
      refine ⟨mul_pos hQ (by linarith only [hl]), ?_⟩
      calc
        _ < (r.Q : ℤ) * (2 * (B.q : ℤ)) :=
          mul_lt_mul_of_pos_left (by linarith only [hu]) hQ
        _ = _ := by ring
  · intro x y hxy
    let old (z : Config (r.n + B.k)) : Config r.n := fun i => z (Fin.castAdd B.k i)
    let fresh (z : Config (r.n + B.k)) : Config B.k := fun i => z (Fin.natAdd r.n i)
    have hsplit (z : Config (r.n + B.k)) :
        bits a z = (B.q : ℤ) * bits r.a (old z) +
          (r.Q : ℤ) * ((B.q : ℤ) * charge (fresh z) + bits B.a (fresh z)) := by
      simp only [a, bits_append, bits_mul, bits_shift, old, fresh]
    let oldDiff := bits r.a (old x) - bits r.a (old y)
    let rawDiff := bits B.a (fresh x) - bits B.a (fresh y)
    let chargeDiff := charge (fresh x) - charge (fresh y)
    have hbalance : (B.q : ℤ) * (oldDiff + (r.Q : ℤ) * chargeDiff) +
        (r.Q : ℤ) * rawDiff = 0 := by
      dsimp only [oldDiff, rawDiff, chargeDiff]
      rw [hsplit, hsplit] at hxy
      linear_combination hxy
    -- Only the raw block sum survives reduction modulo q.
    have hraw : (B.q : ℤ) ∣ rawDiff := by
      apply hcop.isCoprime.dvd_of_dvd_mul_left
      refine ⟨-(oldDiff + (r.Q : ℤ) * chargeDiff), ?_⟩
      linear_combination hbalance
    obtain ⟨t, htval, htcharge, htinj⟩ := B.fiber (fresh x) (fresh y) hraw
    have htval' : rawDiff = t * (B.q : ℤ) := htval
    have htcharge' : chargeDiff = t * (g : ℤ) := htcharge
    let gap := (r.Q : ℤ) * (1 + (g : ℤ))
    have hzero : (B.q : ℤ) * (oldDiff + gap * t) = 0 := by
      rw [htval', htcharge'] at hbalance
      dsimp only [gap]
      linear_combination hbalance
    have hsum₀ : oldDiff + gap * t = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hq)
    have ht : t = 0 := by
      by_contra hne
      have hdiff : oldDiff = -(gap * t) := by omega
      have hgap : 0 ≤ gap := by dsimp only [gap]; positivity
      have hlarge : gap ≤ |oldDiff| := calc
        gap ≤ gap * |t| := le_mul_of_one_le_right hgap (Int.one_le_abs hne)
        _ = |oldDiff| := by rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hgap]
      have hsep : 2 * (r.Q : ℤ) * r.n < gap := calc
        _ = (r.Q : ℤ) * (2 * (r.n : ℤ)) := by ring
        _ < gap := mul_lt_mul_of_pos_left (by
          have : (2 : ℤ) * r.n < g := by exact_mod_cast hg
          omega) hQ
      exact (not_lt_of_ge (hlarge.trans (r.abs_bits_sub_le (old x) (old y)))) hsep
    have hold : old x = old y := by
      apply r.distinct
      apply sub_eq_zero.mp
      simpa only [ht, mul_zero, add_zero] using hsum₀
    have hfresh : fresh x = fresh y := htinj ht
    funext i
    exact Fin.addCases (motive := fun j => x j = y j) (congrFun hold) (congrFun hfresh) i
  · simp only [pow_succ, pow_add]
    calc
      _ = (4 ^ m * r.Q) * (4 * B.q) := by ac_rfl
      _ ≤ (3 ^ m * 2 ^ r.n) * (3 * 2 ^ B.k) := Nat.mul_le_mul r.compression B.compression
      _ = _ := by ac_rfl

private theorem rows
    (hblocks : ∀ (L M : ℕ), Odd M → ∃ g > L, ∃ B : Block g, Nat.Coprime B.q M)
    (m : ℕ) : Nonempty (Row m) := by
  induction m with
  | zero =>
    refine ⟨{
      n := 0
      Q := 1
      a := Fin.elim0
      positive := by decide
      odd := odd_one
      bounds := fun i => Fin.elim0 i
      distinct := ?_
      compression := by decide }⟩
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨r⟩ := ih
    obtain ⟨g, hg, B, hcop⟩ := hblocks (2 * r.n) r.Q r.odd
    exact ⟨r.extend B hg hcop⟩

private lemma Row.weights_injective {m : ℕ} (r : Row m) : Function.Injective r.a := by
  intro i j hij
  let single (s : Fin r.n) : Config r.n := fun k => decide (k = s)
  have hsingle (s : Fin r.n) : bits r.a (single s) = r.a s := by
    simp [bits, single]
  have h := r.distinct ((hsingle i).trans (hij.trans (hsingle j).symm))
  have hi : single j i = true := by rw [← h]; simp [single]
  simpa [single] using hi

private lemma Row.toFinset {m : ℕ} (r : Row m) :
    ∃ A : Finset ℕ, A.card = r.n ∧ A ⊆ Finset.Icc 1 (2 * r.Q) ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  have hnat (i : Fin r.n) : ((r.a i).toNat : ℤ) = r.a i :=
    Int.toNat_of_nonneg (r.bounds i).1.le
  let e : Fin r.n ↪ ℕ := ⟨fun i => (r.a i).toNat, fun i j h => r.weights_injective (by
    simpa only [hnat] using congrArg (fun n : ℕ => (n : ℤ)) h)⟩
  have he (i : Fin r.n) : (e i : ℤ) = r.a i := hnat i
  let A : Finset ℕ := Finset.univ.map e
  refine ⟨A, by simp [A], ?_, ?_⟩
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
    rw [Finset.mem_Icc]
    have hp := (r.bounds i).1
    have hlt := (r.bounds i).2
    rw [← he i] at hp hlt
    omega
  · let config (S : Finset ℕ) : Config r.n := fun i => decide (e i ∈ S)
    have hmap (S : Finset ℕ) (hS : S ⊆ A) :
        (Finset.univ.filter (fun i => e i ∈ S)).map e = S := by
      ext a
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro ha
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (hS ha)
        exact ⟨i, ha, rfl⟩
    have hsum (S : Finset ℕ) (hS : S ⊆ A) : ((S.sum id : ℕ) : ℤ) = bits r.a (config S) := by
      conv_lhs => rw [← hmap S hS]
      simp [bits, config, Nat.cast_sum, Finset.sum_filter, he]
    intro S T hST
    change S.val.sum id = T.val.sum id at hST
    have hS : S.val ⊆ A := Finset.mem_powerset.mp S.property
    have hT : T.val ⊆ A := Finset.mem_powerset.mp T.property
    have hcfg : config S.val = config T.val := r.distinct (by
      rw [← hsum S.val hS, ← hsum T.val hT, hST])
    apply Subtype.ext
    refine (hmap S.val hS).symm.trans (Eq.trans ?_ (hmap T.val hT))
    congr 1
    apply Finset.filter_congr
    intro i _
    exact decide_eq_decide.mp (congrFun hcfg i)

/-- Arbitrarily many coprime blocks give sum-distinct sets with arbitrarily small
`N / 2 ^ A.card`. -/
theorem exists_small
    (hblocks : ∀ (L M : ℕ), Odd M → ∃ g > L, ∃ B : Block g, Nat.Coprime B.q M)
    {C : ℝ} (hC : 0 < C) :
    ∃ (N : ℕ) (A : Finset ℕ), 0 < N ∧ (N : ℝ) ≤ C * 2 ^ A.card ∧
      A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hC (show (0 : ℝ) < 2 by norm_num))
    (show (3 / 4 : ℝ) < 1 by norm_num)
  have hm' : 2 * (3 / 4 : ℝ) ^ m ≤ C := by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hm).le
  obtain ⟨r⟩ := rows hblocks m
  obtain ⟨A, hcard, hsub, hinj⟩ := r.toFinset
  refine ⟨2 * r.Q, A, Nat.mul_pos (by decide) r.positive, ?_, hsub, hinj⟩
  have hr : (4 : ℝ) ^ m * (r.Q : ℝ) ≤ 3 ^ m * 2 ^ r.n := by exact_mod_cast r.compression
  have hQ : (r.Q : ℝ) ≤ (3 / 4 : ℝ) ^ m * 2 ^ r.n := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (r.Q : ℝ)]
    exact hr
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ 2 * ((3 / 4 : ℝ) ^ m * 2 ^ r.n) := mul_le_mul_of_nonneg_left hQ (by norm_num)
    _ = (2 * (3 / 4 : ℝ) ^ m) * 2 ^ r.n := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hm' (by positivity)

end ErdosRotor
