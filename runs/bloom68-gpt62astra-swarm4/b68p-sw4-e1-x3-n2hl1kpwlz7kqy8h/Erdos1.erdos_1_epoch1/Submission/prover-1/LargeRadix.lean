import Mathlib

/-! # Binary lift of a box-free vector of integers -/
namespace Erdos1.LargeRadix
open Finset

abbrev IsSumDistinctSet (A : Finset ℕ) (N : ℕ) : Prop :=
    A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective
abbrev Conjecture : Prop :=
  ∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ), IsSumDistinctSet A N →
    N ≠ 0 → C * 2 ^ A.card < N

def BoxFree {d : ℕ} (L : ℕ) (b : Fin d → ℕ) : Prop :=
  ∀ v : Fin d → ℤ, (∀ i, |v i| < (L : ℤ)) →
    (∑ i, v i * (b i : ℤ)) = 0 → ∀ i, v i = 0

theorem boxFree_iff_digits {d L : ℕ} {b : Fin d → ℕ} :
    BoxFree L b ↔ ∀ x y : Fin d → ℕ, (∀ i, x i < L) → (∀ i, y i < L) →
      (∑ i, x i * b i) = (∑ i, y i * b i) → x = y := by
  constructor
  · intro hb x y hx hy he
    let v (i : Fin d) : ℤ := (x i : ℤ) - y i
    have hv (i : Fin d) : |v i| < (L : ℤ) := by
      have := hx i
      have := hy i
      dsimp [v]
      rw [abs_lt]
      omega
    have hz : (∑ i, v i * (b i : ℤ)) = 0 := by
      simp only [v, sub_mul, sum_sub_distrib, sub_eq_zero]
      exact_mod_cast he
    funext i
    have := hb v hv hz i
    dsimp [v] at this
    omega
  · intro h v hv hz
    let x (i : Fin d) := (v i).toNat
    let y (i : Fin d) := (-v i).toNat
    have hrep (i : Fin d) : (x i : ℤ) - y i = v i := by
      dsimp [x, y]
      omega
    have hx (i : Fin d) : x i < L := by
      have := abs_lt.mp (hv i)
      dsimp [x]
      omega
    have hy (i : Fin d) : y i < L := by
      have := abs_lt.mp (hv i)
      dsimp [y]
      omega
    simp_rw [← hrep, sub_mul] at hz
    rw [sum_sub_distrib, sub_eq_zero] at hz
    have he : (∑ i, x i * b i) = ∑ i, y i * b i := by exact_mod_cast hz
    intro i
    rw [← hrep, h x y hx hy he, sub_self]

def grid (d k : ℕ) : Finset (Fin d × ℕ) := univ ×ˢ range k
def weight {d : ℕ} (b : Fin d → ℕ) (p : Fin d × ℕ) : ℕ := 2 ^ p.2 * b p.1
def terms {d : ℕ} (k : ℕ) (b : Fin d → ℕ) : Finset ℕ := (grid d k).image (weight b)

private def row {d : ℕ} (k : ℕ) (S : Finset (Fin d × ℕ)) (i : Fin d) : Finset ℕ :=
  (range k).filter (fun j => (i,j) ∈ S)

private def digit {d : ℕ} (k : ℕ) (S : Finset (Fin d × ℕ)) (i : Fin d) : ℕ :=
  ∑ j ∈ row k S i, 2 ^ j

private theorem mem_row {d k : ℕ} {S : Finset (Fin d × ℕ)} (hS : S ⊆ grid d k)
    {i : Fin d} {j : ℕ} : j ∈ row k S i ↔ (i,j) ∈ S := by
  simp only [row, mem_filter]
  exact ⟨And.right, fun hp => ⟨(mem_product.mp (hS hp)).2, hp⟩⟩

private theorem digit_lt {d k : ℕ} (S : Finset (Fin d × ℕ)) (i : Fin d) :
    digit k S i < 2 ^ k := by
  have h : digit k S i ≤ ∑ j ∈ range k, 2 ^ j :=
    sum_le_sum_of_subset (filter_subset _ _)
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  rw [Nat.geomSum_eq (by decide : 2 ≤ 2)] at h
  simp at h
  omega

private theorem sum_weights {d k : ℕ} {S : Finset (Fin d × ℕ)} (b : Fin d → ℕ)
    (hS : S ⊆ grid d k) : S.sum (weight b) = ∑ i, digit k S i * b i := by
  calc
    S.sum (weight b) = ∑ i, ∑ j ∈ row k S i, weight b (i,j) :=
      sum_finset_product _ _ _ (fun p => by simp [mem_row hS])
    _ = _ := by simp only [weight, digit, sum_mul]

theorem indices_unique {d k : ℕ} {b : Fin d → ℕ} (hb : BoxFree (2 ^ k) b)
    {S T : Finset (Fin d × ℕ)} (hS : S ⊆ grid d k) (hT : T ⊆ grid d k)
    (he : S.sum (weight b) = T.sum (weight b)) : S = T := by
  rw [sum_weights b hS, sum_weights b hT] at he
  have hD := boxFree_iff_digits.mp hb _ _ (digit_lt S) (digit_lt T) he
  ext ⟨i,j⟩
  have hr : row k S i = row k T i := geomSum_injective (by decide : 2 ≤ 2) (congrFun hD i)
  rw [← mem_row hS, hr, mem_row hT]

theorem binary_lift {d k B : ℕ} {b : Fin d → ℕ} (hk : 0 < k)
    (hb : ∀ i, 1 ≤ b i ∧ b i ≤ B) (hf : BoxFree (2 ^ k) b) :
    (terms k b).card = d * k ∧ IsSumDistinctSet (terms k b) (2 ^ k * B / 2) := by
  have hinj : Set.InjOn (weight b) ↑(grid d k) := by
    intro p hp q hq heq
    have hh : ({p} : Finset _) = {q} := indices_unique hf (by simpa using hp)
      (by simpa using hq) (by simpa using heq)
    simpa using hh
  refine ⟨?_, ?_, ?_⟩
  · rw [terms, card_image_of_injOn hinj]
    simp [grid]
  · apply image_subset_iff.mpr
    rintro ⟨i,j⟩ hp
    have hj : j < k := mem_range.mp (mem_product.mp hp).2
    have hpow : (2 : ℕ) ^ j ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hN : 2 ^ k * B / 2 = 2 ^ (k - 1) * B := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ, mul_right_comm]
    rw [mem_Icc, hN]
    constructor
    · exact Nat.mul_pos (by positivity : 0 < (2 : ℕ) ^ j) (hb i).1
    · exact Nat.mul_le_mul hpow (hb i).2
  · intro X Y heq
    obtain ⟨S, hS, hSX⟩ := subset_image_iff.mp (mem_powerset.mp X.property)
    obtain ⟨T, hT, hTY⟩ := subset_image_iff.mp (mem_powerset.mp Y.property)
    change X.val.sum id = Y.val.sum id at heq
    rw [← hSX, ← hTY, sum_image (hinj.mono hS), sum_image (hinj.mono hT)] at heq
    apply Subtype.ext
    rw [← hSX, ← hTY, indices_unique hf hS hT heq]

theorem disproof_of_unbounded_radix
    (hunb : ∀ R : ℕ, ∃ d k B : ℕ, ∃ b : Fin d → ℕ, 0 < d ∧ 0 < k ∧
      (∀ i, 1 ≤ b i ∧ b i ≤ B) ∧ BoxFree (2 ^ k) b ∧ R * B ≤ (2 ^ k) ^ (d-1)) :
    ¬ Conjecture := by
  rintro ⟨C, hC, hClaim⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / C)
  have hCR : 1 ≤ C * (R : ℝ) := by linarith [(div_lt_iff₀ hC).mp hR]
  obtain ⟨d,k,B,b,hd,hk,hb,hf,hRB⟩ := hunb R
  obtain ⟨hcard,hset⟩ := binary_lift hk hb hf
  let A := terms k b
  let N := 2 ^ k * B / 2
  have hB : 0 < B := (hb ⟨0, hd⟩).1.trans (hb ⟨0, hd⟩).2
  have hN : N ≠ 0 := by
    cases k with
    | zero => omega
    | succ k => simpa [N, pow_succ, mul_right_comm] using Nat.ne_of_gt (Nat.mul_pos (by positivity : 0 < 2 ^ k) hB)
  have hRN : R * N ≤ (2 ^ k) ^ d := calc
    R * N ≤ R * (2 ^ k * B) := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    _ = (R * B) * 2 ^ k := by ac_rfl
    _ ≤ (2 ^ k) ^ (d-1) * 2 ^ k := Nat.mul_le_mul_right _ hRB
    _ = (2 ^ k) ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hD : (2 : ℕ) ^ A.card = (2 ^ k) ^ d := by
    rw [show A.card = d * k from hcard, Nat.mul_comm, pow_mul]
  rw [← hD] at hRN
  have hRN' : (R : ℝ) * N ≤ 2 ^ A.card := by exact_mod_cast hRN
  have hbad := hClaim N A hset hN
  apply (not_le_of_gt hbad)
  calc
    (N : ℝ) ≤ (C * R) * N := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hCR (Nat.cast_nonneg (α := ℝ) N)
    _ = C * (R * N) := mul_assoc ..
    _ ≤ C * 2 ^ A.card := mul_le_mul_of_nonneg_left hRN' hC.le

end Erdos1.LargeRadix
