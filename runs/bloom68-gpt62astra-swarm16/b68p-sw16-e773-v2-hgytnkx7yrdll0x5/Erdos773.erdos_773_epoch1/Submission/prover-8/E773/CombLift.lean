import Mathlib

/-!
# Two bounded combs determine a common lift

The row sum is indexed by `j ∈ range P`, not by an independent triple of
frequencies. After retaining two sets of teeth, `j` maps injectively into
their product. The first (possibly heavy) table is never truncated.

* `card_joint_le_sq`: two combs of at most `K` teeth leave at most `K²`
  terms, even when the two register periods are not coprime.
* `exists_peak`: coefficient caps and an error from the twice-masked row.
  `exists_peak_energy`, `exists_peak_parseval` and `exists_peak_integral`
  also price the teeth by their mean-square energy.
* `exists_peak_small_tails`: start instead from the **unmasked** row and
  two physical tail norms. Triangle Cauchy--Schwarz supplies the error.
* `exists_original_peak`: for genuine integer class tables the output
  heights are on the original integer sums at `±(θ+j)/qᵢ`.
-/

noncomputable section
namespace E773.CombLift

open Finset

/-- Independent sign convention in one frequency register (`true` reverses it). -/
def orient (q : ℕ) (flip : Bool) : Equiv.Perm (ZMod q) :=
  if flip then Equiv.neg _ else Equiv.refl _

@[simp] theorem orient_false (q : ℕ) (r : ZMod q) : orient q false r = r := rfl
@[simp] theorem orient_true (q : ℕ) (r : ZMod q) : orient q true r = -r := rfl

section Counts
variable {P q₂ q₃ : ℕ}

/-- The actual common indices surviving on the last two registers. -/
def joint (P : ℕ) (e₂ : Equiv.Perm (ZMod q₂)) (e₃ : Equiv.Perm (ZMod q₃))
    (S : Finset (ZMod q₂)) (T : Finset (ZMod q₃)) : Finset ℕ :=
  (range P).filter fun j => e₂ j ∈ S ∧ e₃ j ∈ T

@[simp] theorem mem_joint {e₂ : Equiv.Perm (ZMod q₂)} {e₃ : Equiv.Perm (ZMod q₃)}
    {S : Finset (ZMod q₂)} {T : Finset (ZMod q₃)} {j : ℕ} :
    j ∈ joint P e₂ e₃ S T ↔ j < P ∧ e₂ j ∈ S ∧ e₃ j ∈ T := by
  simp [joint]

/-- No coprimality of the *frequency periods* is needed: they can share
factors. It is their lcm that must cover the common row modulus. -/
theorem eq_of_two_residues (hP : Nat.lcm q₂ q₃ = P)
    {e₂ : Equiv.Perm (ZMod q₂)} {e₃ : Equiv.Perm (ZMod q₃)}
    {i j : ℕ} (hi : i < P) (hj : j < P) (h₂ : e₂ i = e₂ j) (h₃ : e₃ i = e₃ j) : i = j := by
  have h := Nat.mod_lcm ((ZMod.natCast_eq_natCast_iff ..).mp (e₂.injective h₂))
    ((ZMod.natCast_eq_natCast_iff ..).mp (e₃.injective h₃))
  rwa [hP, Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

/-- Sharp product-cardinality bound, valid also for empty combs and at `P = 1`. -/
theorem card_joint_le (hP : Nat.lcm q₂ q₃ = P)
    (e₂ : Equiv.Perm (ZMod q₂)) (e₃ : Equiv.Perm (ZMod q₃))
    (S : Finset (ZMod q₂)) (T : Finset (ZMod q₃)) :
    (joint P e₂ e₃ S T).card ≤ S.card * T.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun j : ℕ => (e₂ j, e₃ j))
  · intro j hj
    exact mem_product.mpr (mem_joint.mp hj).2
  · intro i hi j hj hij
    exact eq_of_two_residues hP (mem_joint.mp hi).1 (mem_joint.mp hj).1
      (congrArg Prod.fst hij) (congrArg Prod.snd hij)

theorem card_joint_le_sq (hP : Nat.lcm q₂ q₃ = P)
    (e₂ : Equiv.Perm (ZMod q₂)) (e₃ : Equiv.Perm (ZMod q₃))
    {S : Finset (ZMod q₂)} {T : Finset (ZMod q₃)} {K : ℕ}
    (hS : S.card ≤ K) (hT : T.card ≤ K) : (joint P e₂ e₃ S T).card ≤ K ^ 2 :=
  (card_joint_le hP e₂ e₃ S T).trans (by simpa [sq] using Nat.mul_le_mul hS hT)

/-- With `P = b₁ b₂ b₃`, the needed lcm equality follows just from
coprimality of the *two omitted factors* `b₂,b₃`. Thus it applies to any
pair of registers when the `b`s are pairwise coprime. -/
theorem lcm_complements (b₁ : ℕ) {b₂ b₃ : ℕ} (h₂ : 0 < b₂) (h₃ : 0 < b₃)
    (h₂₃ : b₂.Coprime b₃) :
    Nat.lcm (b₁ * b₂ * b₃ / b₂) (b₁ * b₂ * b₃ / b₃) = b₁ * b₂ * b₃ := by
  rw [Nat.mul_div_cancel _ h₃, Nat.mul_right_comm b₁ b₂ b₃, Nat.mul_div_cancel _ h₂,
    Nat.lcm_mul_left, h₂₃.symm.lcm_eq_mul]
  ac_rfl

/-- In fact divisibility in an ambient modulus suffices; `P` need not be
specified syntactically as a three-factor product. -/
theorem lcm_div_coprime {P b c : ℕ} (hb : 0 < b) (hc : 0 < c) (h : b.Coprime c)
    (hbP : b ∣ P) (hcP : c ∣ P) : Nat.lcm (P/b) (P/c) = P := by
  obtain ⟨t, ht⟩ := h.mul_dvd_of_dvd_of_dvd hbP hcP
  have hP : P = t*b*c := by rw [ht]; ac_rfl
  rw [hP]
  exact lcm_complements t hb hc h

end Counts

section Energy

/-- Teeth of height at least `s`; ties are retained. -/
def teeth {ι : Type*} [Fintype ι] (s : ℝ) (A : ι → ℂ) : Finset ι :=
  univ.filter fun r => s ≤ ‖A r‖

@[simp] theorem mem_teeth {ι : Type*} [Fintype ι] {s : ℝ} {A : ι → ℂ} {r : ι} :
    r ∈ teeth s A ↔ s ≤ ‖A r‖ := by simp [teeth]

/-- The counting consequence of an ℓ² energy bound. No `ceil` or rounding loss. -/
theorem card_teeth_mul_sq_le {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 ≤ s) (A : ι → ℂ) :
    ((teeth s A).card : ℝ) * s^2 ≤ ∑ r, ‖A r‖^2 := calc
  _ = ∑ _r ∈ teeth s A, s^2 := by simp
  _ ≤ ∑ r ∈ teeth s A, ‖A r‖^2 := sum_le_sum fun r hr => by
    exact pow_le_pow_left₀ hs (mem_teeth.mp hr) 2
  _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem card_teeth_le {ι : Type*} [Fintype ι] {s E : ℝ} (hs : 0 < s) (A : ι → ℂ)
    (hE : ∑ r, ‖A r‖^2 ≤ E) : ((teeth s A).card : ℝ) ≤ E / s^2 :=
  (le_div_iff₀ (sq_pos_of_pos hs)).2 ((card_teeth_mul_sq_le hs.le A).trans hE)

/-- Positive-sign normalized character coefficients on a residue register. In
Mathlib's convention these are the inverse DFT of the class table. -/
abbrev coeff {q : ℕ} [NeZero q] (G : ZMod q → ℂ) : ZMod q → ℂ := ZMod.dft.symm G

theorem coeff_apply {q : ℕ} [NeZero q] (G : ZMod q → ℂ) (k : ZMod q) :
    coeff G k = (q : ℂ)⁻¹ * ∑ r, ZMod.stdAddChar (r * k) * G r :=
  ZMod.invDFT_apply G k

/-- A change of DFT sign amounts to reversing the modular frequency. -/
theorem coeff_eq_dft_neg {q : ℕ} [NeZero q] (G : ZMod q → ℂ) (k : ZMod q) :
    coeff G k = ZMod.dft G (-k) / q := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using ZMod.invDFT_apply' G k

open scoped ComplexConjugate in
private theorem adjoint_coeff {q : ℕ} [NeZero q] (G H : ZMod q → ℂ) :
    ∑ k, conj (coeff G k) * H k = (q : ℂ)⁻¹ * ∑ r, conj (G r) * ZMod.dft H r := by
  simp only [coeff_apply, map_mul, map_inv₀, map_natCast, map_sum, ← AddChar.inv_apply_eq_conj,
    ← AddChar.map_neg_eq_inv, ZMod.dft_apply, smul_eq_mul, mul_assoc, mul_sum, sum_mul]
  rw [sum_comm]
  congr 1 with r
  congr 1 with k
  rw [mul_comm k r]
  ring

/-- Parseval in the exact normalization used for retained teeth: the input
energy is a *probability mean*, the output energy is a *sum*. -/
theorem parseval_coeff {q : ℕ} [NeZero q] (G : ZMod q → ℂ) :
    (∑ k, ‖coeff G k‖^2) = (∑ r, ‖G r‖^2) / q := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.conj_mul', div_eq_inv_mul]
  simpa [coeff] using adjoint_coeff G (coeff G)

/-- Parseval directly from physical class energy. -/
theorem card_coeff_teeth_le {q : ℕ} [NeZero q] {s E : ℝ} (hs : 0 < s) (G : ZMod q → ℂ)
    (hE : (∑ r, ‖G r‖^2) / q ≤ E) : ((teeth s (coeff G)).card : ℝ) ≤ E / s^2 :=
  card_teeth_le hs _ ((parseval_coeff G).le.trans hE)

end Energy

section Rows
variable {P q₁ q₂ q₃ : ℕ}

/-- Hard truncation, without replacing a retained coefficient by its modulus. -/
def mask {ι : Type*} [DecidableEq ι] (S : Finset ι) (A : ι → ℂ) (k : ι) : ℂ :=
  if k ∈ S then A k else 0

/-- The common-index character sum. There is no factor `1/P` on the
Fourier side when the residue-kernel average and coefficients are normalized. -/
def row (P : ℕ) (e₁ : Equiv.Perm (ZMod q₁)) (e₂ : Equiv.Perm (ZMod q₂))
    (e₃ : Equiv.Perm (ZMod q₃)) (A : ZMod q₁ → ℂ) (B : ZMod q₂ → ℂ) (C : ZMod q₃ → ℂ) : ℂ :=
  ∑ j ∈ range P, A (e₁ j) * B (e₂ j) * C (e₃ j)

/-- Reindexing bridge for consumers whose common character row is already a sum
on `ZMod P`. The reductions here are the canonical ring homomorphisms. -/
theorem row_eq_zmod {P q₁ q₂ q₃ : ℕ} [NeZero P]
    (h₁ : q₁ ∣ P) (h₂ : q₂ ∣ P) (h₃ : q₃ ∣ P)
    (e₁ : Equiv.Perm (ZMod q₁)) (e₂ : Equiv.Perm (ZMod q₂)) (e₃ : Equiv.Perm (ZMod q₃))
    (A : ZMod q₁ → ℂ) (B : ZMod q₂ → ℂ) (C : ZMod q₃ → ℂ) :
    row P e₁ e₂ e₃ A B C = ∑ j : ZMod P, A (e₁ (ZMod.castHom h₁ (ZMod q₁) j)) *
      B (e₂ (ZMod.castHom h₂ (ZMod q₂) j)) * C (e₃ (ZMod.castHom h₃ (ZMod q₃) j)) := by
  unfold row
  apply sum_bij (fun (j : ℕ) _ => (j : ZMod P)) (fun _ _ => mem_univ _)
  · intro i hi j hj hij
    have h := congrArg ZMod.val hij
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] using h
  · exact fun j _ => ⟨j.val, mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩
  · intro j _
    simp only [map_natCast]

/-- Filtering the common indices gives a sum of *original* products. In
particular, no error from the first register is present in this identity. -/
theorem row_mask_eq_sum_joint (e₁ : Equiv.Perm (ZMod q₁)) (e₂ : Equiv.Perm (ZMod q₂))
    (e₃ : Equiv.Perm (ZMod q₃)) (A : ZMod q₁ → ℂ) (B : ZMod q₂ → ℂ) (C : ZMod q₃ → ℂ)
    (S : Finset (ZMod q₂)) (T : Finset (ZMod q₃)) :
    row P e₁ e₂ e₃ A (mask S B) (mask T C) =
      ∑ j ∈ joint P e₂ e₃ S T, A (e₁ j) * B (e₂ j) * C (e₃ j) := by
  simp only [row, joint, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h₂ : e₂ j ∈ S <;> by_cases h₃ : e₃ j ∈ T <;> simp [mask, h₂, h₃]

/-- Exact two-leg telescope. Individual bounds on the two tail rows from
triangle Cauchy--Schwarz may be added to provide `herr` in `exists_peak`. -/
theorem row_sub_mask (e₁ : Equiv.Perm (ZMod q₁)) (e₂ : Equiv.Perm (ZMod q₂))
    (e₃ : Equiv.Perm (ZMod q₃)) (A : ZMod q₁ → ℂ) (B : ZMod q₂ → ℂ) (C : ZMod q₃ → ℂ)
    (S : Finset (ZMod q₂)) (T : Finset (ZMod q₃)) :
    row P e₁ e₂ e₃ A B C - row P e₁ e₂ e₃ A (mask S B) (mask T C) =
      row P e₁ e₂ e₃ A (B - mask S B) C + row P e₁ e₂ e₃ A (mask S B) (C - mask T C) := by
  simp only [row, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring

/-- Finite complex pigeonhole: a large sum has an original summand of
magnitude at least the response divided by the number of available indices. -/
theorem exists_large_term {ι : Type*} (F : Finset ι) (Z : ι → ℂ) {D : ℝ}
    (hD : 0 < D) (hs : D ≤ ‖∑ j ∈ F, Z j‖) : ∃ j ∈ F, D ≤ (F.card : ℝ) * ‖Z j‖ := by
  have hne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hs
    simp at hs
    linarith
  obtain ⟨j, hj, hmax⟩ := F.exists_max_image (fun i => ‖Z i‖) hne
  refine ⟨j, hj, hs.trans ((norm_sum_le ..).trans ?_)⟩
  calc ∑ i ∈ F, ‖Z i‖ ≤ ∑ _i ∈ F, ‖Z j‖ := sum_le_sum hmax
       _ = _ := by simp

private theorem factor_peak {D J a b c B C : ℝ} (hJ : 0 < J) (ha : 0 ≤ a)
    (_hb : 0 ≤ b) (hc : 0 ≤ c) (hB : 0 < B) (hC : 0 < C) (hbB : b ≤ B) (hcC : c ≤ C)
    (hp : D ≤ J * (a*b*c)) : D / (J*B*C) ≤ a := by
  apply (div_le_iff₀ (by positivity)).2
  calc D ≤ J * (a*b*c) := hp
       _ ≤ J * (a*B*C) := by gcongr
       _ = _ := by ring

/-- Quantitative two-tail endpoint for any oriented finite row. `I` can be
an integral/table value known up to error `ε` from the twice-masked character
row. If `D > 0` remains, a *single* `j` witnesses all three displayed
lower bounds on the original (not masked) tables. The first table has **no
support-size or Parseval hypothesis**. Set `J = K²` for two size-`K` combs. -/
theorem exists_peak (hP : Nat.lcm q₂ q₃ = P)
    (e₁ : Equiv.Perm (ZMod q₁)) (e₂ : Equiv.Perm (ZMod q₂)) (e₃ : Equiv.Perm (ZMod q₃))
    (A : ZMod q₁ → ℂ) (B : ZMod q₂ → ℂ) (C : ZMod q₃ → ℂ)
    (S : Finset (ZMod q₂)) (T : Finset (ZMod q₃))
    {D ε J M₁ M₂ M₃ : ℝ} {I : ℂ} (hD : 0 < D)
    (hJ : (S.card : ℝ) * T.card ≤ J) (h₁ : 0 < M₁) (h₂ : 0 < M₂) (h₃ : 0 < M₃)
    (hA : ∀ r, ‖A r‖ ≤ M₁) (hB : ∀ r, ‖B r‖ ≤ M₂) (hC : ∀ r, ‖C r‖ ≤ M₃)
    (herr : ‖I - row P e₁ e₂ e₃ A (mask S B) (mask T C)‖ ≤ ε) (hI : D + ε ≤ ‖I‖) :
    ∃ j < P, e₂ j ∈ S ∧ e₃ j ∈ T ∧
      D / (J*M₂*M₃) ≤ ‖A (e₁ j)‖ ∧ D / (J*M₁*M₃) ≤ ‖B (e₂ j)‖ ∧
      D / (J*M₁*M₂) ≤ ‖C (e₃ j)‖ := by
  let F := joint P e₂ e₃ S T
  let Z := fun j : ℕ => A (e₁ j) * B (e₂ j) * C (e₃ j)
  have hrow : D ≤ ‖∑ j ∈ F, Z j‖ := by
    rw [row_mask_eq_sum_joint] at herr
    have := norm_sub_norm_le I (∑ j ∈ F, Z j)
    change ‖I - ∑ j ∈ F, Z j‖ ≤ ε at herr
    linarith
  obtain ⟨j, hj, hjZ⟩ := exists_large_term F Z hD hrow
  have hc : (F.card : ℝ) ≤ J := (by exact_mod_cast card_joint_le hP e₂ e₃ S T :
    (F.card : ℝ) ≤ (S.card : ℝ) * T.card).trans hJ
  have hJ' : 0 < J := lt_of_lt_of_le (by exact_mod_cast card_pos.mpr ⟨j, hj⟩ : 0 < (F.card : ℝ)) hc
  have hp := hjZ.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  simp only [Z, norm_mul] at hp
  obtain ⟨hjP, hj₂, hj₃⟩ := mem_joint.mp hj
  refine ⟨j, hjP, hj₂, hj₃, factor_peak hJ' (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      h₂ h₃ (hB _) (hC _) hp, ?_, ?_⟩
  · apply factor_peak hJ' (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h₁ h₃ (hA (e₁ j)) (hC (e₃ j))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hp
  · apply factor_peak hJ' (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h₁ h₂ (hA (e₁ j)) (hB (e₂ j))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hp

end Rows

section Endpoint
variable {P q₁ q₂ q₃ : ℕ} [NeZero q₂] [NeZero q₃]

/-- Sharp size budget for two combs, expressed directly in real energies. -/
theorem teeth_product_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → ℂ) (C : κ → ℂ) {s E₂ E₃ : ℝ} (hs : 0 < s)
    (h₂ : ∑ r, ‖B r‖^2 ≤ E₂) (h₃ : ∑ r, ‖C r‖^2 ≤ E₃) :
    ((teeth s B).card : ℝ) * (teeth s C).card ≤ E₂ * E₃ / s^4 := by
  have hb := card_teeth_le hs B h₂
  have hc := card_teeth_le hs C h₃
  calc _ ≤ (E₂ / s^2) * (E₃ / s^2) := mul_le_mul hb hc (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hb)
       _ = _ := by rw [div_mul_div_comm, ← pow_add]

theorem card_joint_teeth_le (hP : Nat.lcm q₂ q₃ = P)
    (e₂ : Equiv.Perm (ZMod q₂)) (e₃ : Equiv.Perm (ZMod q₃))
    (B : ZMod q₂ → ℂ) (C : ZMod q₃ → ℂ) {s E₂ E₃ : ℝ} (hs : 0 < s)
    (h₂ : ∑ r, ‖B r‖^2 ≤ E₂) (h₃ : ∑ r, ‖C r‖^2 ≤ E₃) :
    ((joint P e₂ e₃ (teeth s B) (teeth s C)).card : ℝ) ≤ E₂ * E₃ / s^4 :=
  (by exact_mod_cast card_joint_le hP e₂ e₃ (teeth s B) (teeth s C) :
    ((joint P e₂ e₃ (teeth s B) (teeth s C)).card : ℝ) ≤ ((teeth s B).card : ℝ) * (teeth s C).card).trans
    (teeth_product_le B C hs h₂ h₃)

/-- Energy form of the finite endpoint. With unit caps and unit bounded-leg
energies, a surviving row of size `D` gives height **`D * s^4`** on *all*
three original coefficients. In particular there is no small-tooth cutoff
on the designated first table, nor any cardinal cost from it. -/
theorem exists_peak_energy (hP : Nat.lcm q₂ q₃ = P)
    (e₁ : Equiv.Perm (ZMod q₁)) (e₂ : Equiv.Perm (ZMod q₂)) (e₃ : Equiv.Perm (ZMod q₃))
    (A : ZMod q₁ → ℂ) (B : ZMod q₂ → ℂ) (C : ZMod q₃ → ℂ)
    {s D ε E₂ E₃ M : ℝ} {I : ℂ} (hs : 0 < s) (hD : 0 < D) (hM : 0 < M)
    (h₂ : ∑ r, ‖B r‖^2 ≤ E₂) (h₃ : ∑ r, ‖C r‖^2 ≤ E₃)
    (hA : ∀ r, ‖A r‖ ≤ M) (hB : ∀ r, ‖B r‖ ≤ M) (hC : ∀ r, ‖C r‖ ≤ M)
    (herr : ‖I - row P e₁ e₂ e₃ A (mask (teeth s B) B) (mask (teeth s C) C)‖ ≤ ε)
    (hI : D + ε ≤ ‖I‖) :
    ∃ j < P, s ≤ ‖B (e₂ j)‖ ∧ s ≤ ‖C (e₃ j)‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖A (e₁ j)‖ ∧ D*s^4/(E₂*E₃*M^2) ≤ ‖B (e₂ j)‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖C (e₃ j)‖ := by
  have out := exists_peak hP e₁ e₂ e₃ A B C _ _ hD (teeth_product_le B C hs h₂ h₃)
    hM hM hM hA hB hC herr hI
  simpa only [mem_teeth, sq, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, mul_comm,
    mul_left_comm] using out

/-- The same endpoint with **physical** mean-square bounds on the two class
tables; no Fourier energy/cardinality bound has to be supplied separately. -/
theorem exists_peak_parseval (hP : Nat.lcm q₂ q₃ = P)
    (e₁ : Equiv.Perm (ZMod q₁)) (e₂ : Equiv.Perm (ZMod q₂)) (e₃ : Equiv.Perm (ZMod q₃))
    (A : ZMod q₁ → ℂ) (G₂ : ZMod q₂ → ℂ) (G₃ : ZMod q₃ → ℂ)
    {s D ε E₂ E₃ M : ℝ} {I : ℂ} (hs : 0 < s) (hD : 0 < D) (hM : 0 < M)
    (h₂ : (∑ r, ‖G₂ r‖^2) / q₂ ≤ E₂) (h₃ : (∑ r, ‖G₃ r‖^2) / q₃ ≤ E₃)
    (hA : ∀ r, ‖A r‖ ≤ M) (hB : ∀ r, ‖coeff G₂ r‖ ≤ M) (hC : ∀ r, ‖coeff G₃ r‖ ≤ M)
    (herr : ‖I - row P e₁ e₂ e₃ A (mask (teeth s (coeff G₂)) (coeff G₂))
      (mask (teeth s (coeff G₃)) (coeff G₃))‖ ≤ ε) (hI : D + ε ≤ ‖I‖) :
    ∃ j < P, s ≤ ‖coeff G₂ (e₂ j)‖ ∧ s ≤ ‖coeff G₃ (e₃ j)‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖A (e₁ j)‖ ∧ D*s^4/(E₂*E₃*M^2) ≤ ‖coeff G₂ (e₂ j)‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖coeff G₃ (e₃ j)‖ :=
  exists_peak_energy hP e₁ e₂ e₃ A _ _ hs hD hM ((parseval_coeff G₂).le.trans h₂)
    ((parseval_coeff G₃).le.trans h₃) hA hB hC herr hI

/-- Unit-interval selection, allowing coefficients, retained sets and row
errors to depend on the offset. No continuity or attainment assumption.
Use `exists_peak_energy` directly instead if the offset is already fixed
by the preceding moment argument. -/
theorem exists_peak_integral (hP : Nat.lcm q₂ q₃ = P)
    (e₁ : Equiv.Perm (ZMod q₁)) (e₂ : Equiv.Perm (ZMod q₂)) (e₃ : Equiv.Perm (ZMod q₃))
    (A : ℝ → ZMod q₁ → ℂ) (B : ℝ → ZMod q₂ → ℂ) (C : ℝ → ZMod q₃ → ℂ)
    {s D ε E₂ E₃ M : ℝ} (I : ℝ → ℂ) (hs : 0 < s) (hD : 0 < D) (hM : 0 < M)
    (h₂ : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∑ r, ‖B t r‖^2 ≤ E₂)
    (h₃ : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∑ r, ‖C t r‖^2 ≤ E₃)
    (hA : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ r, ‖A t r‖ ≤ M)
    (hB : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ r, ‖B t r‖ ≤ M)
    (hC : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ r, ‖C t r‖ ≤ M)
    (herr : ∀ t ∈ Set.Ioc (0:ℝ) 1, ‖I t - row P e₁ e₂ e₃ (A t)
      (mask (teeth s (B t)) (B t)) (mask (teeth s (C t)) (C t))‖ ≤ ε)
    (hI : D + ε < ‖∫ t in (0:ℝ)..1, I t‖) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ j < P, s ≤ ‖B t (e₂ j)‖ ∧ s ≤ ‖C t (e₃ j)‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖A t (e₁ j)‖ ∧ D*s^4/(E₂*E₃*M^2) ≤ ‖B t (e₂ j)‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖C t (e₃ j)‖ := by
  obtain ⟨t, ht, hlt⟩ : ∃ t ∈ Set.Ioc (0:ℝ) 1, D+ε < ‖I t‖ := by
    by_contra! h
    apply hI.not_ge
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (f := I) (a := 0) (b := 1)
      (C := D+ε) (by rwa [Set.uIoc_of_le zero_le_one])
  exact ⟨t, ht, exists_peak_energy hP e₁ e₂ e₃ (A t) (B t) (C t) hs hD hM
    (h₂ t ht) (h₃ t ht) (hA t ht) (hB t ht) (hC t ht) (herr t ht) hlt.le⟩

end Endpoint

section Triangle

/-- Unnormalized Fourier-side ℓ² norm. -/
def ell {ι : Type*} [Fintype ι] (A : ι → ℂ) : ℝ := Real.sqrt (∑ k, ‖A k‖^2)

lemma ell_nonneg {ι : Type*} [Fintype ι] (A : ι → ℂ) : 0 ≤ ell A := Real.sqrt_nonneg _

lemma ell_mask_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (A : ι → ℂ) :
    ell (mask S A) ≤ ell A := by
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k ∈ S <;> simp [mask, hk]

lemma ell_coeff {q : ℕ} [NeZero q] (G : ZMod q → ℂ) :
    ell (coeff G) = Real.sqrt ((∑ r, ‖G r‖^2) / q) := congrArg Real.sqrt (parseval_coeff G)

/-- Triangle Cauchy--Schwarz with counting measure on the edge tables.
Keeping counting measure throughout avoids a spurious multiplicity `P`. -/
theorem norm_triangle_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (A : Y × Z → ℂ) (B : X × Z → ℂ) (C : X × Y → ℂ) :
    ‖∑ p : X × Y, ∑ z : Z, A (p.2,z) * B (p.1,z) * C p‖ ≤ ell A * ell B * ell C := by
  let a := fun y : Y => Real.sqrt (∑ z : Z, ‖A (y,z)‖^2)
  let b := fun x : X => Real.sqrt (∑ z : Z, ‖B (x,z)‖^2)
  have hab : (∑ p : X × Y, (a p.2 * b p.1)^2) = (∑ r, ‖A r‖^2) * (∑ r, ‖B r‖^2) := by
    have ha (y : Y) : 0 ≤ ∑ z : Z, ‖A (y,z)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
    have hb (x : X) : 0 ≤ ∑ z : Z, ‖B (x,z)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [Fintype.sum_prod_type, a, b, mul_pow, Real.sq_sqrt (ha _), Real.sq_sqrt (hb _)]
    rw [sum_mul_sum, sum_comm]
  calc _ ≤ ∑ p : X × Y, ‖∑ z : Z, A (p.2,z) * B (p.1,z) * C p‖ := norm_sum_le ..
       _ ≤ ∑ p : X × Y, (a p.2 * b p.1) * ‖C p‖ := by
         refine sum_le_sum fun p _ => ?_
         calc _ ≤ ∑ z : Z, (‖A (p.2,z)‖ * ‖B (p.1,z)‖) * ‖C p‖ := by
                simpa only [norm_mul] using norm_sum_le univ (fun z : Z => A (p.2,z) * B (p.1,z) * C p)
              _ = (∑ z : Z, ‖A (p.2,z)‖ * ‖B (p.1,z)‖) * ‖C p‖ := (sum_mul ..).symm
              _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt univ _ _) (norm_nonneg _)
       _ ≤ Real.sqrt (∑ p : X × Y, (a p.2*b p.1)^2) * Real.sqrt (∑ p : X × Y, ‖C p‖^2) :=
         Real.sum_mul_le_sqrt_mul_sqrt univ _ _
       _ = _ := by rw [hab, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]; rfl

end Triangle

section CRTCoordinates

private def pairTable {a b : ℕ} (h : a.Coprime b) (e : Equiv.Perm (ZMod (a*b)))
    (A : ZMod (a*b) → ℂ) (p : ZMod a × ZMod b) := A (e ((ZMod.chineseRemainder h).symm p))

private theorem pairTable_cast {a b : ℕ} (h : a.Coprime b) (e : Equiv.Perm (ZMod (a*b)))
    (A : ZMod (a*b) → ℂ) (j : ℕ) : pairTable h e A (j,j) = A (e j) := by
  have he : ZMod.chineseRemainder h (j : ZMod (a*b)) = ((j : ZMod a),(j : ZMod b)) :=
    map_natCast ..
  simp only [pairTable, ← he, RingEquiv.symm_apply_apply]

private def tripleCRT {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) :
    Fin (a*b*c) ≃ (ZMod a × ZMod b) × ZMod c :=
  let f := fun j : Fin (a*b*c) => ((((j : ℕ) : ZMod a),((j : ℕ) : ZMod b)),((j : ℕ) : ZMod c))
  have h_inj : Function.Injective f := by
    intro i j h
    have h₁ := (ZMod.natCast_eq_natCast_iff _ _ a).mp (congrArg (fun p => p.1.1) h)
    have h₂ := (ZMod.natCast_eq_natCast_iff _ _ b).mp (congrArg (fun p => p.1.2) h)
    have h₃ := (ZMod.natCast_eq_natCast_iff _ _ c).mp (congrArg Prod.snd h)
    have h₁₂ := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨h₁, h₂⟩
    have h₁₂₃ := (Nat.modEq_and_modEq_iff_modEq_mul (hac.mul_left hbc)).mp ⟨h₁₂, h₃⟩
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h₁₂₃)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨h_inj, by simp⟩)

private theorem row_eq_triangle {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (e₁ : Equiv.Perm (ZMod (b*c))) (e₂ : Equiv.Perm (ZMod (a*c))) (e₃ : Equiv.Perm (ZMod (a*b)))
    (A : ZMod (b*c) → ℂ) (B : ZMod (a*c) → ℂ) (C : ZMod (a*b) → ℂ) :
    row (a*b*c) e₁ e₂ e₃ A B C = ∑ p : ZMod a × ZMod b, ∑ z : ZMod c,
      pairTable hbc e₁ A (p.2,z) * pairTable hac e₂ B (p.1,z) * pairTable hab e₃ C p := by
  let f := fun p : (ZMod a × ZMod b) × ZMod c => pairTable hbc e₁ A (p.1.2,p.2) *
    pairTable hac e₂ B (p.1.1,p.2) * pairTable hab e₃ C p.1
  change _ = ∑ p : ZMod a × ZMod b, ∑ z : ZMod c, f (p,z)
  rw [row, ← Fin.sum_univ_eq_sum_range, ← Fintype.sum_prod_type f]
  refine Fintype.sum_equiv (tripleCRT hab hac hbc) _ _ fun i => ?_
  change _ = pairTable hbc e₁ A ((i:ℕ),(i:ℕ)) * pairTable hac e₂ B ((i:ℕ),(i:ℕ)) *
    pairTable hab e₃ C ((i:ℕ),(i:ℕ))
  simp only [pairTable_cast]

end CRTCoordinates

section SmallTails

variable {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]

private theorem ell_pairTable {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (e : Equiv.Perm (ZMod (m*n))) (A : ZMod (m*n) → ℂ) : ell (pairTable h e A) = ell A :=
  congrArg Real.sqrt (((ZMod.chineseRemainder h).symm.toEquiv.trans e).sum_comp (fun k => ‖A k‖^2))

/-- Triangle bound on the *actual common-index Fourier row*, with arbitrary
orientations of its three registers. Unlike the two-teeth counting lemma,
this estimate uses the full three-factor CRT structure. -/
theorem norm_row_le (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (e₁ : Equiv.Perm (ZMod (b*c))) (e₂ : Equiv.Perm (ZMod (a*c))) (e₃ : Equiv.Perm (ZMod (a*b)))
    (A : ZMod (b*c) → ℂ) (B : ZMod (a*c) → ℂ) (C : ZMod (a*b) → ℂ) :
    ‖row (a*b*c) e₁ e₂ e₃ A B C‖ ≤ ell A * ell B * ell C := by
  rw [row_eq_triangle hab hac hbc]
  simpa only [ell_pairTable] using norm_triangle_le (pairTable hbc e₁ A) (pairTable hac e₂ B) (pairTable hab e₃ C)

/-- Removing only the two bounded tails. The heavy table is charged once
in ℓ² and never replaced by a cutoff. -/
theorem norm_row_sub_mask_le (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (e₁ : Equiv.Perm (ZMod (b*c))) (e₂ : Equiv.Perm (ZMod (a*c))) (e₃ : Equiv.Perm (ZMod (a*b)))
    (A : ZMod (b*c) → ℂ) (B : ZMod (a*c) → ℂ) (C : ZMod (a*b) → ℂ)
    (S : Finset (ZMod (a*c))) (T : Finset (ZMod (a*b))) :
    ‖row (a*b*c) e₁ e₂ e₃ A B C - row (a*b*c) e₁ e₂ e₃ A (mask S B) (mask T C)‖ ≤
      ell A * (ell (B - mask S B) * ell C + ell B * ell (C - mask T C)) := by
  rw [row_sub_mask]
  apply (norm_add_le ..).trans
  calc _ ≤ ell A * ell (B-mask S B) * ell C + ell A * ell (mask S B) * ell (C-mask T C) :=
         add_le_add (norm_row_le hab hac hbc ..) (norm_row_le hab hac hbc ..)
       _ ≤ ell A * ell (B-mask S B) * ell C + ell A * ell B * ell (C-mask T C) := by
         have := ell_mask_le S B
         gcongr <;> apply ell_nonneg
       _ = _ := by ring

/-- The spatial mean square for a residue table (uniform probability). -/
abbrev meanSq {q : ℕ} [NeZero q] (G : ZMod q → ℂ) : ℝ := (∑ r, ‖G r‖^2) / q

abbrev rms {q : ℕ} [NeZero q] (G : ZMod q → ℂ) : ℝ := Real.sqrt (meanSq G)

/-- The physical class table reconstructed from *only* coefficients below `s`. -/
def tailTable {q : ℕ} [NeZero q] (s : ℝ) (G : ZMod q → ℂ) : ZMod q → ℂ :=
  ZMod.dft (coeff G - mask (teeth s (coeff G)) (coeff G))

theorem coeff_tailTable {q : ℕ} [NeZero q] (s : ℝ) (G : ZMod q → ℂ) :
    coeff (tailTable s G) = coeff G - mask (teeth s (coeff G)) (coeff G) :=
  ZMod.dft.symm_apply_apply _

/-- Full finite row endpoint from a large **untruncated** character sum and
the two physical RMS tail bounds. No assumption about the error of a
truncated character sum, or the support of the first table, is required. -/
theorem exists_peak_small_tails (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (e₁ : Equiv.Perm (ZMod (b*c))) (e₂ : Equiv.Perm (ZMod (a*c))) (e₃ : Equiv.Perm (ZMod (a*b)))
    (G₁ : ZMod (b*c) → ℂ) (G₂ : ZMod (a*c) → ℂ) (G₃ : ZMod (a*b) → ℂ)
    {s D M L E₂ E₃ t₂ t₃ : ℝ} (hs : 0 < s) (hD : 0 < D) (hM : 0 < M)
    (h₁ : rms G₁ ≤ L) (h₂ : meanSq G₂ ≤ E₂) (h₃ : meanSq G₃ ≤ E₃)
    (ht₂ : rms (tailTable s G₂) ≤ t₂) (ht₃ : rms (tailTable s G₃) ≤ t₃)
    (hA : ∀ r, ‖coeff G₁ r‖ ≤ M) (hB : ∀ r, ‖coeff G₂ r‖ ≤ M) (hC : ∀ r, ‖coeff G₃ r‖ ≤ M)
    (hrow : D + L * (t₂*Real.sqrt E₃ + Real.sqrt E₂*t₃) ≤ ‖row (a*b*c) e₁ e₂ e₃ (coeff G₁) (coeff G₂) (coeff G₃)‖) :
    ∃ j < a*b*c, s ≤ ‖coeff G₂ (e₂ j)‖ ∧ s ≤ ‖coeff G₃ (e₃ j)‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖coeff G₁ (e₁ j)‖ ∧ D*s^4/(E₂*E₃*M^2) ≤ ‖coeff G₂ (e₂ j)‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖coeff G₃ (e₃ j)‖ := by
  have hP : Nat.lcm (a*c) (a*b) = a*b*c := by rw [Nat.lcm_mul_left, hbc.symm.lcm_eq_mul]; ac_rfl
  refine exists_peak_parseval hP e₁ e₂ e₃ (coeff G₁) G₂ G₃ hs hD hM h₂ h₃ hA hB hC ?_ hrow
  apply (norm_row_sub_mask_le hab hac hbc ..).trans
  simp only [← coeff_tailTable, ell_coeff]
  have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans h₁
  have ht : 0 ≤ t₂ := (Real.sqrt_nonneg _).trans ht₂
  gcongr

end SmallTails

section ClassTables
variable {q : ℕ} [NeZero q]

/-- A normalized residue class table for arbitrary complex weights on a
finite integer support. The offset character may already be part of `u`. -/
def classTable (N : ℕ) (X : Finset ℤ) (u : ℤ → ℂ) (r : ZMod q) : ℂ :=
  (q : ℂ) / N * ∑ z ∈ X with ((z : ℤ) : ZMod q) = r, u z

/-- Lifting a class-table coefficient returns the true character coefficient
on the **original integer support**. No independence of residues or
assumption on the interval length is needed. -/
theorem coeff_classTable (N : ℕ) (X : Finset ℤ) (u : ℤ → ℂ) (k : ZMod q) :
    coeff (classTable N X u) k = (∑ z ∈ X, u z * ZMod.stdAddChar ((z : ZMod q) * k)) / N := by
  have h : ∀ r : ZMod q, ZMod.stdAddChar (r*k) * (∑ z ∈ X with ((z : ℤ) : ZMod q) = r, u z) =
      ∑ z ∈ X with ((z : ℤ) : ZMod q) = r, u z * ZMod.stdAddChar ((z : ZMod q)*k) := by
    intro r
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [(mem_filter.mp hz).2, mul_comm]
  have hd (r : ZMod q) : ZMod.stdAddChar (r*k) * classTable N X u r =
      (q : ℂ) / N * ∑ z ∈ X with ((z : ℤ) : ZMod q) = r, u z * ZMod.stdAddChar ((z : ZMod q)*k) := by
    rw [classTable, ← h r, mul_left_comm]
  simp_rw [coeff_apply, hd]
  rw [← mul_sum, sum_fiberwise]
  simp only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (NeZero.ne (q : ℂ)), one_mul]
  rw [mul_comm]

/-- Integer representatives can have either sign; `j` is not replaced by
its least positive residue in the resulting exponential. -/
theorem coeff_classTable_int (N : ℕ) (X : Finset ℤ) (u : ℤ → ℂ) (j : ℤ) :
    coeff (classTable N X u : ZMod q → ℂ) (j : ZMod q) =
      (∑ z ∈ X, u z * Complex.exp (2 * Real.pi * Complex.I * (z*j : ℤ) / q)) / N := by
  rw [coeff_classTable]
  simp only [← Int.cast_mul, ZMod.stdAddChar_coe]

end ClassTables

section Offsets

/-- Same phase convention as `E773.e`; Mathlib-only to simplify imports. -/
def phase (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The normalized Fourier coefficient of the **original** finitely supported
integer weights; substitute `w(z) = v(z+h) * conj(v(z))` for a gap coefficient. -/
def original (N : ℕ) (X : Finset ℤ) (w : ℤ → ℂ) (t : ℝ) : ℂ :=
  (∑ z ∈ X, w z * phase (t * (z : ℝ))) / (N : ℂ)

/-- Modulating before forming the residue table shifts the *original*
frequency by exactly `j/q`, even at negative integer representatives. -/
theorem coeff_modulated {q : ℕ} [NeZero q] (N : ℕ) (X : Finset ℤ) (w : ℤ → ℂ) (β : ℝ) (j : ℤ) :
    coeff (classTable N X (fun z => w z * phase (β * (z : ℝ))) : ZMod q → ℂ) (j : ZMod q) =
      original N X w (β + (j : ℝ) / q) := by
  rw [coeff_classTable_int, original]
  apply congrArg (· / (N : ℂ))
  refine sum_congr rfl fun z _ => ?_
  rw [mul_assoc, phase, phase, ← Complex.exp_add]
  apply congrArg (fun t : ℂ => w z * Complex.exp t)
  push_cast
  ring

/-- Signed normalized frequency. At the common lift the argument is `θ+j`. -/
def frequency (q : ℕ) (flip : Bool) (x : ℝ) : ℝ := (if flip then -x else x) / q

/-- An offset class table on the original integer support. -/
def offsetTable (q : ℕ) (flip : Bool) (N : ℕ) (X : Finset ℤ) (w : ℤ → ℂ) (θ : ℝ) : ZMod q → ℂ :=
  classTable N X (fun z => w z * phase (frequency q flip θ * (z : ℝ)))

/-- True common lift with independent choices of `±`: a single offset `θ`
and integer `j` give the frequencies `±(θ+j)/q` in the original sums. -/
theorem coeff_offset {q : ℕ} [NeZero q] (flip : Bool) (N : ℕ) (X : Finset ℤ) (w : ℤ → ℂ)
    (θ : ℝ) (j : ℕ) :
    coeff (offsetTable q flip N X w θ) (orient q flip j) =
      original N X w (frequency q flip (θ + j)) := by
  cases flip
  · simpa [offsetTable, frequency, add_div] using coeff_modulated (q := q) N X w (θ / q) j
  · simpa [offsetTable, frequency, add_div, neg_add, add_comm] using coeff_modulated (q := q) N X w (-θ / q) (- (j : ℤ))

/-- A uniform cap supplied by original row mass; in the gap application
Cauchy--Schwarz gives the numerator from the unary root L² norm. -/
theorem norm_original_le (N : ℕ) (X : Finset ℤ) (w : ℤ → ℂ) (t : ℝ) :
    ‖original N X w t‖ ≤ (∑ z ∈ X, ‖w z‖) / N := by
  rw [original, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  calc ‖∑ z ∈ X, w z * phase (t * (z : ℝ))‖ ≤ ∑ z ∈ X, ‖w z * phase (t * (z : ℝ))‖ := norm_sum_le ..
       _ = _ := by simp

theorem norm_coeff_offset_le {q : ℕ} [NeZero q] (flip : Bool) (N : ℕ) (X : Finset ℤ) (w : ℤ → ℂ)
    (θ : ℝ) (r : ZMod q) : ‖coeff (offsetTable q flip N X w θ) r‖ ≤ (∑ z ∈ X, ‖w z‖) / N := by
  have he : orient q flip ((((orient q flip).symm r).val : ℕ) : ZMod q) = r := by simp
  rw [← he, coeff_offset]
  exact norm_original_le ..

end Offsets

/-- If `P = b*q`, the lifted frequency is equivalently the signed carrier
`(±b)*(θ+j)/P`; this does not change the common representative `j`. -/
theorem frequency_eq_carrier {b q P : ℕ} [NeZero b] [NeZero q] (h : b*q = P)
    (flip : Bool) (x : ℝ) : frequency q flip x = (if flip then -(b : ℝ) else (b : ℝ)) * x / P := by
  subst P
  cases flip <;> simp [frequency, div_eq_mul_inv, NeZero.ne (b : ℝ), mul_comm, mul_assoc]

/-- Original-coefficient version of `exists_peak_small_tails`, with the
same offset and the same common lift on all three legs. The cap is a mass
bound on each original weight sequence; the heavy leg needs neither a
pointwise bound on its integer weights nor any cutoff. -/
theorem exists_original_peak {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) (f₁ f₂ f₃ : Bool)
    (N : ℕ) (X : Finset ℤ) (w₁ w₂ w₃ : ℤ → ℂ) (θ : ℝ) {s D M L E₂ E₃ t₂ t₃ : ℝ}
    (hs : 0 < s) (hD : 0 < D) (hM : 0 < M)
    (hA : (∑ z ∈ X, ‖w₁ z‖) / N ≤ M) (hB : (∑ z ∈ X, ‖w₂ z‖) / N ≤ M)
    (hC : (∑ z ∈ X, ‖w₃ z‖) / N ≤ M) :
    let G₁ := offsetTable (b*c) f₁ N X w₁ θ
    let G₂ := offsetTable (a*c) f₂ N X w₂ θ
    let G₃ := offsetTable (a*b) f₃ N X w₃ θ
    rms G₁ ≤ L → meanSq G₂ ≤ E₂ → meanSq G₃ ≤ E₃ →
    rms (tailTable s G₂) ≤ t₂ → rms (tailTable s G₃) ≤ t₃ →
    D + L*(t₂ * Real.sqrt E₃ + Real.sqrt E₂ * t₃) ≤
      ‖row (a*b*c) (orient _ f₁) (orient _ f₂) (orient _ f₃) (coeff G₁) (coeff G₂) (coeff G₃)‖ →
    ∃ j < a*b*c, s ≤ ‖original N X w₂ (frequency (a*c) f₂ (θ+j))‖ ∧
      s ≤ ‖original N X w₃ (frequency (a*b) f₃ (θ+j))‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖original N X w₁ (frequency (b*c) f₁ (θ+j))‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖original N X w₂ (frequency (a*c) f₂ (θ+j))‖ ∧
      D*s^4/(E₂*E₃*M^2) ≤ ‖original N X w₃ (frequency (a*b) f₃ (θ+j))‖ := by
  intro G₁ G₂ G₃ h₁ h₂ h₃ ht₂ ht₃ hrow
  have hp := exists_peak_small_tails hab hac hbc (orient _ f₁) (orient _ f₂) (orient _ f₃)
    G₁ G₂ G₃ hs hD hM h₁ h₂ h₃ ht₂ ht₃ (fun r => (norm_coeff_offset_le f₁ N X w₁ θ r).trans hA)
    (fun r => (norm_coeff_offset_le f₂ N X w₂ θ r).trans hB)
    (fun r => (norm_coeff_offset_le f₃ N X w₃ θ r).trans hC) hrow
  simpa only [G₁, G₂, G₃, coeff_offset] using hp

end E773.CombLift
