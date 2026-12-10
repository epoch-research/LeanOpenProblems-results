import FormalConjecturesUtil

/-!
# Binary expansion of a separated integral row

If the only coefficients of absolute value less than `2^L` annihilating a row
`a` are all zero, the binary digits of each such coefficient provide a block
of `L` generators of a distinct-subset-sum set.
-/

open Finset
namespace CyclicPack

private def rowBits {d L : ℕ} (S : Finset (Fin d × Fin L)) (i : Fin d) : Finset (Fin L) :=
  univ.filter fun j => (i, j) ∈ S

private def digit {d L : ℕ} (S : Finset (Fin d × Fin L)) (i : Fin d) : ℕ :=
  ∑ k ∈ (rowBits S i).image Fin.val, 2 ^ k

private lemma digit_lt {d L : ℕ} (S : Finset (Fin d × Fin L)) (i : Fin d) :
    digit S i < 2 ^ L := by
  apply Nat.geomSum_lt (by decide : 2 ≤ 2)
  intro k hk
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
  exact j.isLt

private lemma eq_of_digits {d L : ℕ} {S T : Finset (Fin d × Fin L)}
    (h : ∀ i, digit S i = digit T i) : S = T := by
  ext ⟨i, j⟩
  have h' := Finset.geomSum_injective (by decide : 2 ≤ 2) (h i)
  have he := (Finset.image_injective Fin.val_injective) h'
  simpa [rowBits] using (Finset.ext_iff.mp he j)

private lemma sum_digits {d L : ℕ} (u : Fin d → ℕ) (S : Finset (Fin d × Fin L)) :
    (∑ p ∈ S, 2 ^ p.2.val * u p.1) = ∑ i, digit S i * u i := by
  rw [← Finset.sum_ite_mem_eq S, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [digit, Finset.sum_image Fin.val_injective.injOn, rowBits,
    Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]

private lemma row_digits_injective {d L : ℕ} (a : Fin d → ℤ)
    (hsep : ∀ c : Fin d → ℤ, (∀ i, |c i| < (2 : ℤ)^L) → (∑ i, c i * a i) = 0 → c = 0)
    (x y : Fin d → ℕ) (hx : ∀ i, x i < 2 ^ L) (hy : ∀ i, y i < 2 ^ L)
    (he : (∑ i, x i * (a i).natAbs) = ∑ i, y i * (a i).natAbs) : x = y := by
  let b : Fin d → ℤ := fun i => (x i : ℤ) - (y i : ℤ)
  have hb (i) : |b i| < (2 : ℤ)^L := by
    have h₁ : (x i : ℤ) < (2 : ℤ)^L := by exact_mod_cast hx i
    have h₂ : (y i : ℤ) < (2 : ℤ)^L := by exact_mod_cast hy i
    dsimp [b]
    rw [abs_lt]; omega
  let c : Fin d → ℤ := fun i => if 0 ≤ a i then b i else -(b i)
  have hc (i) : |c i| < (2 : ℤ)^L := by
    dsimp [c]; split_ifs <;> simpa using hb i
  have H (i) : c i * a i = b i * ((a i).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]; dsimp [c]; split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), neg_mul, mul_neg]
  have hz : (∑ i, c i * a i) = 0 := by
    simp_rw [H, b, sub_mul, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact_mod_cast he
  have hh := hsep c hc hz
  funext i
  have hi : c i = 0 := congrFun hh i
  dsimp [c, b] at hi
  split_ifs at hi <;> omega

/-- Convert a separated `d`-row to a distinct-subset-sum set with `d*L` elements. -/
theorem dyadicPack {d L : ℕ} (hd : 0 < d) (hL : 0 < L) {C : ℝ} (a : Fin d → ℤ)
    (hsize : ∀ i, |(a i : ℝ)| ≤ C * ((2 : ℝ)^L)^(d-1))
    (hsep : ∀ c : Fin d → ℤ, (∀ i, |c i| < (2 : ℤ)^L) → (∑ i, c i * a i) = 0 → c = 0) :
    ∃ N : ℕ, ∃ A : Finset ℕ, N ≠ 0 ∧
      (A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) ∧
      (N : ℝ) ≤ C * 2^A.card := by
  classical
  let w : Fin d × Fin L → ℕ := fun p => 2 ^ p.2.val * (a p.1).natAbs
  have hs : Function.Injective fun S : Finset (Fin d × Fin L) => S.sum w := by
    intro S T h
    apply eq_of_digits
    have he := (sum_digits (fun i => (a i).natAbs) S).symm.trans <|
      h.trans (sum_digits (fun i => (a i).natAbs) T)
    exact congrFun (row_digits_injective a hsep (digit S) (digit T) (digit_lt S) (digit_lt T) he)
  have hw : Function.Injective w := by
    intro p q hpq
    have h : ({p} : Finset _).sum w = ({q} : Finset _).sum w := by simpa using hpq
    simpa using hs h
  have hwpos (p) : 0 < w p := by
    by_contra! hn
    have hzero : w p = 0 := Nat.eq_zero_of_le_zero hn
    have h : ({p} : Finset _).sum w = (∅ : Finset _).sum w := by simpa using hzero
    simpa using hs h
  let A := Finset.univ.image w
  have hAnon : A.Nonempty := ⟨_, Finset.mem_image_of_mem w (Finset.mem_univ (⟨0,hd⟩, ⟨0,hL⟩))⟩
  let N := A.max' hAnon
  have hNmem : N ∈ A := Finset.max'_mem _ _
  have hbound (v : ℕ) (hv : v ∈ A) : 0 < v ∧ (v : ℝ) ≤ C * (2 : ℝ) ^ (d * L) := by
    obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨hwpos _, ?_⟩
    have habs : ((a i).natAbs : ℝ) = |(a i : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hpow : (2 : ℝ)^j.val ≤ 2^L := by
      exact pow_le_pow_right₀ (by norm_num) j.isLt.le
    dsimp [w]
    push_cast
    rw [habs]
    calc
      (2 : ℝ)^j.val * |(a i : ℝ)| ≤ 2^L * (C * ((2 : ℝ)^L)^(d-1)) :=
        mul_le_mul hpow (hsize i) (abs_nonneg _) (by positivity)
      _ = C * (2 : ℝ) ^ (d * L) := by
        rw [show d * L = L * ((d-1) + 1) by rw [Nat.sub_add_cancel hd, Nat.mul_comm],
          pow_mul, pow_succ]; ring
  refine ⟨N, A, (hbound _ hNmem).1.ne', ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    exact Finset.mem_Icc.mpr ⟨(hbound v hv).1, Finset.le_max' _ _ hv⟩
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ h
    change S.sum id = T.sum id at h
    change S ∈ (Finset.image w Finset.univ).powerset at hS
    change T ∈ (Finset.image w Finset.univ).powerset at hT
    rw [Finset.powerset_image] at hS hT
    obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.sum_image hw.injOn, Finset.sum_image hw.injOn] at h
    exact Subtype.ext (congrArg (Finset.image w) (hs h))
  · have hc : A.card = d * L := by
      simp [A, Finset.card_image_of_injective _ hw]
    rw [hc]; exact (hbound _ hNmem).2

end CyclicPack
