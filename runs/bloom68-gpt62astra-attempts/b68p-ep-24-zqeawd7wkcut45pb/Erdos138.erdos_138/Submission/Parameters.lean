import Submission.Tag

/-!
# Simultaneous choice of parameters

Place `k` in a dyadic interval with endpoints `2^(n^4)` and `2^((n+1)^4)`
and take `t = n^2`. Thus the tag bound costs only `O(D * n^7)` bits out of
`n^8 / 128` available. The repair bound costs `6*m` bits plus a polynomial
in `n`, which is eventually at most `m = k / A` for any fixed `A > 0`.
-/

namespace E138

open Filter

private theorem eventually_interval (N : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∃ n : ℕ, N ≤ n ∧ 2 ^ (n ^ 4) ≤ k ∧ k < 2 ^ ((n + 1) ^ 4) := by
  filter_upwards [eventually_ge_atTop (2 ^ (N ^ 4))] with k hk
  let n := Nat.findGreatest (fun i ↦ 2 ^ (i ^ 4) ≤ k) k
  have small (i : ℕ) : i < 2 ^ (i ^ 4) :=
    (Nat.le_self_pow (by decide : 4 ≠ 0) i).trans_lt Nat.lt_two_pow_self
  have hNk := (small N).le.trans hk
  have hNn : N ≤ n := Nat.le_findGreatest (P := fun i ↦ 2 ^ (i ^ 4) ≤ k) hNk hk
  have hnk : 2 ^ (n ^ 4) ≤ k := Nat.findGreatest_spec (P := fun i ↦ 2 ^ (i ^ 4) ≤ k) hNk hk
  exact ⟨n, hNn, hnk, lt_of_not_ge (Nat.findGreatest_is_greatest
    (P := fun i ↦ 2 ^ (i ^ 4) ≤ k) (Nat.lt_succ_self n) ((small n).trans_le hnk))⟩

-- Rules for dyadic upper bounds. No logarithms or rounding are needed.
private def Bits (x e : ℕ) : Prop := x ≤ 2 ^ e

private theorem Bits.widen {x e f : ℕ} (h : Bits x e) (hef : e ≤ f) : Bits x f :=
  h.trans (Nat.pow_le_pow_right (by decide) hef)

private theorem Bits.mul {x y e f : ℕ} (hx : Bits x e) (hy : Bits y f) : Bits (x * y) (e + f) := by
  simpa only [Bits, pow_add] using Nat.mul_le_mul hx hy

private theorem Bits.pow {x e : ℕ} (hx : Bits x e) (j : ℕ) : Bits (x ^ j) (e * j) := by
  simpa only [Bits, pow_mul] using Nat.pow_le_pow_left hx j

private theorem Bits.succ {x e : ℕ} (hx : Bits x e) : Bits (x + 1) (e + 1) := by
  unfold Bits at *
  rw [pow_succ]
  have := Nat.two_pow_pos e
  omega

private theorem self_bits (n : ℕ) : Bits n n := Nat.lt_two_pow_self.le

private theorem scalar_bits {J l e f : ℕ} (hJ : Bits (J + 1) e) (hl : Bits (l + 1) f) :
    Bits (scalarBound J l) ((e + f * 2) * 2) :=
  (hJ.mul (hl.pow 2)).pow 2

private theorem tag_bits {G D H J l e f g : ℕ} (hH : Bits (H + 1) e) (hJ : Bits (J + 1) f)
    (hl : Bits (l + 1) g) :
    Bits (tagBound G D H J l) (((e + g * 2) * 2) * (G * D) + ((f + g * 2) * 2) * D) :=
  ((scalar_bits hH hl).pow (G * D)).mul ((scalar_bits hJ hl).pow D)

private abbrev scaleS (n : ℕ) := (n ^ 2) ^ 4
private abbrev scaleG (n : ℕ) := (n ^ 2) ^ 3 + 1
private abbrev scaleH (n : ℕ) := 16 * (scaleS n) ^ 3
private abbrev cutBudget (k m D : ℕ) := 100 * (k + 1) ^ 2 * (m * D + 1) ^ 2

private theorem bits_s (n : ℕ) : Bits (scaleS n) (8 * n) :=
  (((self_bits n).pow 2).pow 4).widen (by omega)

private theorem input_bits {n k m D : ℕ} (hn : 1 ≤ n) (hD : D ≤ n) (hm : m ≤ k)
    (hk : k < 2 ^ ((n + 1) ^ 4)) :
    Bits (scaleH n + 1) (30 * n) ∧ Bits (k + 1) (16 * n ^ 4) ∧
      Bits (cutBudget k m D + 1) (100 * n ^ 4) := by
  have hK : Bits (k + 1) (16 * n ^ 4) := by
    apply Bits.widen (e := (n + 1) ^ 4) hk
    calc
      (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16 * n ^ 4 := by ring
  have hm' : Bits m (16 * n ^ 4) := hm.trans ((Nat.le_succ k).trans hK)
  have hD' : Bits D n := hD.trans (self_bits n)
  have hL := (hm'.mul hD').succ
  have h16 : Bits 16 4 := by norm_num [Bits]
  have h100 : Bits 100 7 := by norm_num [Bits]
  refine ⟨((h16.mul ((bits_s n).pow 3)).succ).widen (by omega), hK, ?_⟩
  apply (((h100.mul (hK.pow 2)).mul (hL.pow 2)).succ).widen
  have := Nat.le_self_pow (by decide : 4 ≠ 0) n
  omega

/-- First use the short trace length `s`: the `G*D` factor multiplies `O(n)`,
not the `O(n^4)` needed for the nonuniform cut budget. -/
private theorem short_tag_bound {n k m D : ℕ} (hn : 1 ≤ n) (hD : D ≤ n)
    (hscale : 65536 * D ≤ n) (hm : m ≤ k) (hk : k < 2 ^ ((n + 1) ^ 4)) :
    tagBound (scaleG n) D (scaleH n) (cutBudget k m D) (scaleS n) ≤ 2 ^ (scaleS n / 128) := by
  obtain ⟨hH, -, hJ⟩ := input_bits hn hD hm hk
  apply (tag_bits (G := scaleG n) (D := D) hH hJ (bits_s n).succ).widen
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).2
  calc
    _ ≤ (65536 * D) * n ^ 7 := by
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hn
      dsimp only [scaleG]
      ring_nf
      omega
    _ ≤ n * n ^ 7 := Nat.mul_le_mul_right _ hscale
    _ = scaleS n := by unfold scaleS; ring

/-- For length `k` the trace exponents are polynomial in `n`; the only
exponent linear in `m` is the contribution of `(M^2)^3`. -/
private theorem long_repair_bits {n k m D : ℕ} (hn : 1024 ≤ n) (hD : D ≤ n) (hm : m ≤ k)
    (hk : k < 2 ^ ((n + 1) ^ 4)) :
    Bits (repairBound (2 ^ m) D (scaleG n) (scaleH n) (cutBudget k m D) k) (6 * m + n ^ 12) := by
  obtain ⟨hH, hK, hJ⟩ := input_bits (by omega : 1 ≤ n) hD hm hk
  have hk' : Bits k (16 * n ^ 4) := (Nat.le_succ k).trans hK
  have hM : Bits (2 ^ m) m := le_rfl
  have hD' : Bits D n := hD.trans (self_bits n)
  have h2 : Bits 2 1 := by norm_num [Bits]
  have h4 : Bits 4 2 := by norm_num [Bits]
  have h8 : Bits 8 3 := by norm_num [Bits]
  have htag := tag_bits (G := scaleG n) (D := D) hH hJ hK
  have hscalar := scalar_bits (h4.mul hk').succ hK
  have hbox := ((h2.mul (((h8.mul hD').mul (hM.pow 2)).succ)).mul (hK.pow 3)).pow 3
  apply ((htag.mul (hscalar.pow D)).mul hbox).widen
  dsimp only [scaleG]
  grw [hD]
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hn
  ring_nf
  omega

private theorem overhead_fits {n k A : ℕ} (hn : 1024 ≤ n) (hA : 0 < A) (hAn : A ≤ n)
    (hk : 2 ^ (n ^ 4) ≤ k) : n ^ 12 ≤ k / A := by
  apply (Nat.le_div_iff_mul_le hA).2
  calc
    n ^ 12 * A ≤ n ^ 12 * n := Nat.mul_le_mul_left _ hAn
    _ = n ^ 13 := by ring
    _ ≤ 2 ^ (n ^ 4) := by
      apply ((self_bits n).pow 13).widen
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hn
      ring_nf
      omega
    _ ≤ k := hk

private theorem block_allowance {s u : ℕ} (hs : 2 ≤ s) (hu : 1 ≤ u) :
    8 * (2 * s * (u + 1)) ≤ 16 * s ^ 3 * u := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hu
  ring_nf
  omega

private theorem scale_sizes {n k : ℕ} (hn : 1024 ≤ n) (hk : 2 ^ (n ^ 4) ≤ k) :
    128 ≤ scaleS n ∧ 4 * scaleS n ≤ k ∧ (scaleS n) ^ (n ^ 2) ≤ k / (2 * scaleS n) ∧
      8 * k ≤ scaleH n * (k / (2 * scaleS n)) := by
  have hs : 128 ≤ scaleS n := by
    exact (by decide : 128 ≤ scaleS 2).trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) 2) 4)
  have h2 : Bits 2 1 := by norm_num [Bits]
  have h4 : Bits 4 2 := by norm_num [Bits]
  have hcost : (8 * n) * n ^ 2 + (1 + 8 * n) ≤ n ^ 4 := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hn
    ring_nf
    omega
  have hsmall : 2 + 8 * n ≤ n ^ 4 := by
    have := Nat.mul_pos (by omega : 0 < 8 * n) (by positivity : 0 < n ^ 2)
    omega
  have hsk : 4 * scaleS n ≤ k := ((h4.mul (bits_s n)).widen hsmall).trans hk
  have hpos : 0 < 2 * scaleS n := by omega
  have hu : 1 ≤ k / (2 * scaleS n) := (Nat.le_div_iff_mul_le hpos).2 (by omega)
  refine ⟨hs, hsk, (Nat.le_div_iff_mul_le hpos).2 ?_, ?_⟩
  · exact ((((bits_s n).pow (n ^ 2)).mul (h2.mul (bits_s n))).widen hcost).trans hk
  · exact (Nat.mul_le_mul_left 8 (Nat.lt_mul_div_succ k hpos).le).trans
      (block_allowance (by omega) hu)

private theorem capacity {k A m : ℕ} (B : ℕ) (hm : 1 ≤ m) (hk : k < A * (m + 1)) :
    B ^ k ≤ (2 ^ m) ^ (2 * A * (B + 1)) - 1 := by
  have hkm : k < 2 * A * m := hk.trans_le <| calc
    A * (m + 1) ≤ A * (m + m) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * A * m := by ring
  apply Nat.le_sub_one_of_lt
  calc
    B ^ k ≤ (2 ^ (B + 1)) ^ k := Nat.pow_le_pow_left ((Nat.le_succ _).trans Nat.lt_two_pow_self.le) _
    _ = 2 ^ ((B + 1) * k) := (pow_mul ..).symm
    _ < 2 ^ (m * (2 * A * (B + 1))) := by
      apply Nat.pow_lt_pow_right (by decide)
      calc
        (B + 1) * k < (B + 1) * (2 * A * m) := Nat.mul_lt_mul_of_pos_left hkm (by positivity)
        _ = _ := by ring
    _ = (2 ^ m) ^ (2 * A * (B + 1)) := pow_mul ..

-- With A = 128*C, each of the two probability terms has at least three
-- spare bits of decay. C is chosen *before* A and D, depending only on q.
private theorem time_budgets {C m k : ℕ} (B : ℕ) (hC : 1 ≤ C) (hm : 1 ≤ m)
    (hk : 128 * C * m ≤ k) :
    2 * (m * (2 * (128 * C) * (B + 1))) + 3 ≤ 1024 * (B + 1) * (k / 128) ∧
      C * (7 * m + 3) ≤ k / 2 := by
  have hslots : C * m ≤ k / 128 := (Nat.le_div_iff_mul_le (by decide)).2 <| calc
    C * m * 128 = 128 * C * m := by ring
    _ ≤ k := hk
  constructor
  · calc
      _ ≤ 1024 * (B + 1) * (C * m) := by
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hC
        obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hm
        ring_nf
        omega
      _ ≤ _ := Nat.mul_le_mul_left _ hslots
  · apply (Nat.le_div_iff_mul_le (by decide)).2
    calc
      C * (7 * m + 3) * 2 ≤ C * (64 * m) * 2 := by gcongr; omega
      _ = 128 * C * m := by ring
      _ ≤ k := hk

private theorem error_quarter {a p : ℝ} {e : ℕ} (ha : a ≤ 2 ^ e) (hp₀ : 0 ≤ p)
    (hp : p ≤ (1 / 2 : ℝ) ^ (e + 3)) : 2 * a * p ≤ 1 / 4 := by
  calc
    2 * a * p ≤ 2 * (2 : ℝ) ^ e * ((1 / 2 : ℝ) ^ (e + 3)) := by gcongr
    _ = 1 / 4 := by rw [pow_add, one_div_pow]; field_simp; ring

private theorem first_error {m D r k : ℕ} (h : 2 * (m * D) + 3 ≤ r * (k / 128)) :
    2 * ((((2 ^ m) ^ D : ℕ) : ℝ) ^ 2) * (1 / ((2 ^ r : ℕ) : ℝ)) ^ (k / 128) ≤ 1 / 4 := by
  apply error_quarter (e := 2 * (m * D)) ?_ (by positivity) ?_
  · simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm 2 (m * D), le_refl]
  · calc
      (1 / ((2 ^ r : ℕ) : ℝ)) ^ (k / 128) = (1 / 2 : ℝ) ^ (r * (k / 128)) := by
        simp only [pow_mul, one_div_pow, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem repair_error {R C k e : ℕ} {p : ℝ} (hR : R ≤ 2 ^ e) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hC : p ^ C ≤ 1 / 2) (h : C * (e + 3) ≤ k / 2) :
    2 * (R : ℝ) * p ^ (k / 2) ≤ 1 / 4 := by
  apply error_quarter (e := e) (by exact_mod_cast hR) (pow_nonneg hp₀ _) ?_
  calc
    p ^ (k / 2) ≤ p ^ (C * (e + 3)) := pow_le_pow_of_le_one hp₀ hp₁ h
    _ = (p ^ C) ^ (e + 3) := pow_mul ..
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hp₀ _) hC _

/-- For every target base, all sufficiently large lengths admit parameters satisfying
both counting bounds, the capacity requirement and the strict probability bound. -/
theorem eventually_parameters (B : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∃ t m D q : ℕ,
      let s := t ^ 4
      let G := t ^ 3 + 1
      let H := 16 * s ^ 3
      let M : ℕ := 2 ^ m
      let L := m * D
      let J := 100 * (k + 1) ^ 2 * (L + 1) ^ 2
      let U := k / (2 * s)
      1 ≤ t ∧ 1 ≤ m ∧ 1 ≤ D ∧ 2 ≤ q ∧ 128 ≤ s ∧ 4 * s ≤ k ∧ s ^ t ≤ U ∧
        8 * k ≤ H * U ∧ B ^ k ≤ M ^ D - 1 ∧ tagBound G D H J s ≤ 2 ^ (s / 128) ∧
        2 * ((M ^ D : ℕ) : ℝ) ^ 2 * (1 / (q : ℝ)) ^ (k / 128) +
          2 * (repairBound M D G H J k : ℝ) * (1 - 1 / (q : ℝ)) ^ (k / 2) < 1 := by
  let r := 1024 * (B + 1)
  let q := 2 ^ r
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hq : 2 ≤ q := Nat.pow_le_pow_right (n := 2) (by decide) hr
  have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  let p := 1 - 1 / (q : ℝ)
  have hp₀ : 0 ≤ p := sub_nonneg.mpr (by simpa only [one_div] using inv_le_one_of_one_le₀ hqR)
  have hp₁ : p < 1 := sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans_le hqR))
  obtain ⟨C, hC⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hp₁
  have hCpos : 0 < C := by
    by_contra! h
    norm_num [show C = 0 by omega] at hC
  let A := 128 * C
  let D := 2 * A * (B + 1)
  have hA : 0 < A := Nat.mul_pos (by decide : 0 < 128) hCpos
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hA) (Nat.succ_pos B)
  filter_upwards [eventually_interval (1024 + 65536 * D + A)] with k hint
  obtain ⟨n, hN, hlo, hhi⟩ := hint
  let m := k / A
  have hn : 1024 ≤ n := by omega
  have hfit : n ^ 12 ≤ m := overhead_fits hn hA (by omega) hlo
  have hm : 1 ≤ m := (Nat.one_le_pow 12 n (by omega)).trans hfit
  have hmk : m ≤ k := Nat.div_le_self _ _
  have hDn : D ≤ n := by omega
  have hrepair := (long_repair_bits hn hDn hmk hhi).widen (show 6 * m + n ^ 12 ≤ 7 * m by omega)
  have ⟨hbudget₁, hbudget₂⟩ := time_budgets B hCpos hm (show 128 * C * m ≤ k from Nat.mul_div_le k A)
  obtain ⟨hs, hsk, hU, hHU⟩ := scale_sizes hn hlo
  refine ⟨n ^ 2, m, D, q, Nat.one_le_pow 2 n (by omega), hm, hD, hq, hs, hsk, hU, hHU,
    capacity B hm (Nat.lt_mul_div_succ k hA), short_tag_bound (by omega) hDn (by omega) hmk hhi, ?_⟩
  have h₁ := first_error (m := m) (D := D) (r := r) (k := k) hbudget₁
  have h₂ := repair_error hrepair hp₀ hp₁.le hC.le hbudget₂
  exact (add_le_add h₁ h₂).trans_lt (by norm_num)

end E138
