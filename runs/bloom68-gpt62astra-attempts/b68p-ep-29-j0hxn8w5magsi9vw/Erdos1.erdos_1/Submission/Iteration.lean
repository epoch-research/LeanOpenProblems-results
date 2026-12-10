import Submission.FlowModel

/-!
# Iteration of split-flow blocks

Keep a row indexed by a finite type, so that adjoining a block never implicitly
identifies two coordinates. Its entries are signed throughout the iteration.
A cap on their absolute values grows by at most `q` per step, whereas the
number of binary words grows by `2^k`.
-/

namespace SplitFlow

open Finset

/-- No nonzero vector of coefficients in `{-1, 0, 1}` annihilates the row. -/
private def TernaryFree {ι : Type} [Fintype ι] (w : ι → ℤ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ 1) → (∑ i, e i * w i) = 0 → ∀ i, e i = 0

private structure Row where
  Idx : Type
  [fin : Fintype Idx]
  w : Idx → ℤ
  cap : ℕ
  two_le : 2 ≤ cap
  bound : ∀ i, |w i| ≤ (cap : ℤ)
  free : TernaryFree w

attribute [local instance] Row.fin

private def emptyRow : Row where
  Idx := Fin 0
  w := Fin.elim0
  cap := 2
  two_le := le_rfl
  bound i := i.elim0
  free _ _ _ i := i.elim0

private theorem ternary_sum_bound {ι : Type} [Fintype ι] (w e : ι → ℤ)
    (he : ∀ i, |e i| ≤ 1) : |∑ i, e i * w i| ≤ ((∑ i, (w i).natAbs : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  calc
    |∑ i, e i * w i| ≤ ∑ i, |e i * w i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((w i).natAbs : ℤ) := sum_le_sum fun i _ => by
      rw [abs_mul, Int.natCast_natAbs]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (he i) (abs_nonneg (w i))

private theorem adjoin_free {ι : Type} [Fintype ι] {w : ι → ℤ} (hw : TernaryFree w)
    (B : Block (∑ i, (w i).natAbs)) :
    TernaryFree (Sum.elim (fun i => (B.q : ℤ) * w i) B.w) := by
  intro e he hs
  let u : ℤ := ∑ i, e (.inl i) * w i
  have hs' : (B.q : ℤ) * u + (∑ j, e (.inr j) * B.w j) = 0 := by
    simpa only [u, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
      using hs
  have hr : ∀ j, e (.inr j) = 0 := by
    apply B.gap _ (-u) (fun j => he (.inr j))
    · rw [mul_neg]
      linarith only [hs']
    · rw [abs_neg]
      exact ternary_sum_bound w _ (fun i => he (.inl i))
  have hqu : (B.q : ℤ) * u = 0 := by simpa only [hr, zero_mul, sum_const_zero, add_zero] using hs'
  have hu : u = 0 := (mul_eq_zero.mp hqu).resolve_left (by exact_mod_cast B.q_pos.ne')
  have hl := hw (fun i => e (.inl i)) (fun i => he (.inl i)) hu
  rintro (i | j)
  · exact hl i
  · exact hr j

private def Row.adjoin (r : Row) (B : Block (∑ i, (r.w i).natAbs)) : Row where
  Idx := r.Idx ⊕ Fin B.k
  w := Sum.elim (fun i => (B.q : ℤ) * r.w i) B.w
  cap := B.q * r.cap
  two_le := r.two_le.trans (Nat.le_mul_of_pos_left _ B.q_pos)
  bound := by
    rintro (i | j)
    · simp only [Sum.elim_inl, Nat.cast_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg B.q)]
      exact mul_le_mul_of_nonneg_left (r.bound i) (Int.natCast_nonneg _)
    · simp only [Sum.elim_inr, Nat.cast_mul]
      calc
        |B.w j| ≤ 2 * (B.q : ℤ) := B.bound j
        _ = (B.q : ℤ) * 2 := mul_comm ..
        _ ≤ (B.q : ℤ) * r.cap := mul_le_mul_of_nonneg_left (by exact_mod_cast r.two_le)
          (Int.natCast_nonneg _)
  free := adjoin_free r.free B

/-- The one-step ratio estimate, with denominators cleared. -/
private theorem adjoin_estimate (r : Row) (B : Block (∑ i, (r.w i).natAbs)) {D : ℝ}
    (hD : (r.cap : ℝ) ≤ D * 2 ^ Fintype.card r.Idx) :
    ((r.adjoin B).cap : ℝ) ≤ (7 / 8 * D) * 2 ^ Fintype.card (r.adjoin B).Idx := by
  have hs : 8 * (B.q : ℝ) ≤ 7 * (2 : ℝ) ^ B.k := by exact_mod_cast B.saving
  have hq : (B.q : ℝ) ≤ 7 / 8 * (2 : ℝ) ^ B.k := by linarith only [hs]
  change ((B.q * r.cap : ℕ) : ℝ) ≤ (7 / 8 * D) * 2 ^ Fintype.card (r.Idx ⊕ Fin B.k)
  rw [Nat.cast_mul, Fintype.card_sum, Fintype.card_fin, pow_add]
  calc
    (B.q : ℝ) * r.cap ≤ (7 / 8 * 2 ^ B.k) * (D * 2 ^ Fintype.card r.Idx) :=
      mul_le_mul hq hD (by positivity) (by positivity)
    _ = _ := by ring

private theorem rows (hb : ∀ b : ℕ, Nonempty (Block b)) (m : ℕ) :
    ∃ r : Row, (r.cap : ℝ) ≤ ((7 / 8 : ℝ) ^ m * 2) * 2 ^ Fintype.card r.Idx := by
  induction m with
  | zero =>
    refine ⟨emptyRow, ?_⟩
    change (2 : ℝ) ≤ _ * 2 ^ Fintype.card (Fin 0)
    norm_num
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨B⟩ := hb (∑ i, (r.w i).natAbs)
    refine ⟨r.adjoin B, ?_⟩
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using adjoin_estimate r B hr

/-- Reflect a coefficient whenever the sign of its weight changes. -/
private theorem free_abs {ι : Type} [Fintype ι] {w : ι → ℤ} (hw : TernaryFree w) :
    TernaryFree (fun i => |w i|) := by
  intro e he hz
  let f (i : ι) := if 0 ≤ w i then e i else -e i
  have hf (i) : |f i| ≤ 1 := by
    dsimp only [f]
    split <;> simpa only [abs_neg] using he i
  have hfeq (i) : f i * w i = e i * |w i| := by
    by_cases h : 0 ≤ w i
    · simp [f, h, abs_of_nonneg h]
    · simp [f, h, abs_of_neg (lt_of_not_ge h)]
  have hfzero := hw f hf (by simpa only [hfeq] using hz)
  intro i
  by_cases h : 0 ≤ w i <;> simpa [f, h] using hfzero i

/-- The difference of two subset indicators is a ternary coefficient vector. -/
private theorem subsum_inj {ι : Type} [Fintype ι] {w : ι → ℤ} (hw : TernaryFree w) :
    Function.Injective (fun s : Finset ι => ∑ i ∈ s, w i) := by
  classical
  let bit (s : Finset ι) (i : ι) : ℤ := if i ∈ s then 1 else 0
  have hsum (s : Finset ι) : (∑ i, bit s i * w i) = ∑ i ∈ s, w i := by
    simp only [bit, ite_mul, one_mul, zero_mul, sum_ite_mem_eq]
  intro S T h
  have hz := hw (fun i => bit S i - bit T i) (by
    intro i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> norm_num [bit, hs, ht]) (by
    simp only [sub_mul, sum_sub_distrib, hsum]
    exact sub_eq_zero.mpr h)
  ext i
  have hbits := sub_eq_zero.mp (hz i)
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [bit, hs, ht] at hbits ⊢

private theorem row_finset (r : Row) :
    ∃ A : Finset ℕ, A.card = Fintype.card r.Idx ∧
      A ⊆ Icc 1 r.cap ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let v (i : r.Idx) := (r.w i).natAbs
  have hv : TernaryFree (fun i => (v i : ℤ)) := by
    simpa only [v, Int.natCast_natAbs] using free_abs r.free
  have hi : Function.Injective (fun s : Finset r.Idx => ∑ i ∈ s, v i) := by
    intro s t h
    apply subsum_inj hv
    change (∑ i ∈ s, (v i : ℤ)) = ∑ i ∈ t, (v i : ℤ)
    exact_mod_cast h
  -- Comparing singleton sums with each other and with the empty sum gives
  -- distinctness and positivity without any separate assumptions on a block.
  have hinj : Function.Injective v := by
    intro i j hij
    have heq : ({i} : Finset r.Idx) = {j} := hi (by simpa using hij)
    exact singleton_inj.mp heq
  have hpos (i) : 1 ≤ v i := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    exact singleton_ne_empty i (hi (by simpa using hz))
  let emb : r.Idx ↪ ℕ := ⟨v, hinj⟩
  refine ⟨univ.map emb, card_map _, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, _, rfl⟩ := mem_map.mp hn
    refine mem_Icc.mpr ⟨hpos i, ?_⟩
    change (r.w i).natAbs ≤ r.cap
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact r.bound i
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ h
    obtain ⟨U, _, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hS)
    obtain ⟨V, _, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hT)
    apply Subtype.ext
    change U.map emb = V.map emb
    apply congrArg (map emb)
    apply hi
    change U.sum emb = V.sum emb
    simpa only [sum_map, id_eq] using h

/-- Iterating blocks gives sum-distinct sets with arbitrarily small cap
relative to the number of their subsets. -/
theorem small_sets (hb : ∀ b : ℕ, Nonempty (Block b)) (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) ∧
      N ≠ 0 ∧ (N : ℝ) ≤ C * 2 ^ A.card := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hC) (show (7 / 8 : ℝ) < 1 by norm_num)
  obtain ⟨r, hr⟩ := rows hb m
  obtain ⟨A, hcard, hA⟩ := row_finset r
  refine ⟨r.cap, A, hA, ?_, ?_⟩
  · have := r.two_le
    omega
  · rw [hcard]
    exact hr.trans (mul_le_mul_of_nonneg_right (by linarith only [hm]) (by positivity))

end SplitFlow
