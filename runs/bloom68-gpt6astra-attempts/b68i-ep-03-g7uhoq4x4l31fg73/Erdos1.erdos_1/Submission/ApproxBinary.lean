import Submission.Core

/-! From a short-vector-free integral kernel to positive integer binary streams,
with the original powerset-injectivity formulation of distinct subset sums. -/

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace DSSCounterexample.Approx

def RelationFree {ι : Type*} [Fintype ι] (f : ι → ℕ) : Prop :=
  ∀ v : ι → ℤ, Ternary v → (∑ i, v i * (f i : ℤ)) = 0 → v = 0

lemma relationFree_injective {ι : Type*} [Fintype ι] (f : ι → ℕ) (hf : RelationFree f) :
    Function.Injective f := by
  classical
  intro x y hxy
  by_contra hne
  let v : ι → ℤ := fun i => (if i = x then 1 else 0) - (if i = y then 1 else 0)
  have ht : Ternary v := by
    intro i
    dsimp [v]
    split_ifs <;> norm_num
  have hs : ∑ i, v i * (f i : ℤ) = 0 := by
    simp [v, sub_mul, Finset.sum_sub_distrib, ite_mul, hxy]
  have h := congr_fun (hf v ht hs) x
  simp [v, hne] at h

lemma sumDistinct_image {ι : Type*} [Fintype ι] (f : ι → ℕ) (hf : RelationFree f)
    (N : ℕ) (hpos : ∀ i, 0 < f i) (hle : ∀ i, f i ≤ N) :
    SumDistinct (Finset.univ.image f) N ∧ (Finset.univ.image f).card = Fintype.card ι := by
  classical
  have hinj := relationFree_injective f hf
  let A := Finset.univ.image f
  have hsum (S : Finset ℕ) (hS : S ⊆ A) :
      (∑ i, if f i ∈ S then (f i : ℤ) else 0) = ∑ x ∈ S, (x : ℤ) := by
    have himage : (Finset.univ.filter (fun i => f i ∈ S)).image f = S := by
      ext n
      constructor
      · intro hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        exact (Finset.mem_filter.mp hi).2
      · intro hn
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS hn)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
    rw [← Finset.sum_filter]
    conv_rhs => rw [← himage]
    rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨hpos i, hle i⟩
  · intro S T hST
    have hS : S.val ⊆ A := Finset.mem_powerset.mp S.property
    have hT : T.val ⊆ A := Finset.mem_powerset.mp T.property
    let v : ι → ℤ := fun i => (if f i ∈ S.val then 1 else 0) -
      (if f i ∈ T.val then 1 else 0)
    have ht : Ternary v := by
      intro i
      dsimp [v]
      split_ifs <;> norm_num
    change (∑ x ∈ S.val, x) = ∑ x ∈ T.val, x at hST
    have hcast : (∑ x ∈ S.val, (x : ℤ)) = ∑ x ∈ T.val, (x : ℤ) := by
      simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℤ)) hST
    have hs : ∑ i, v i * (f i : ℤ) = 0 := by
      simp only [v, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
      rw [hsum S.val hS, hsum T.val hT, hcast, sub_self]
    have hz := hf v ht hs
    apply Subtype.ext
    apply Finset.ext
    intro n
    by_cases hn : n ∈ A
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      have hi : ((if f i ∈ S.val then 1 else 0) -
          (if f i ∈ T.val then 1 else 0) : ℤ) = 0 := congr_fun hz i
      by_cases h₁ : f i ∈ S.val <;> by_cases h₂ : f i ∈ T.val <;>
        simp [h₁, h₂] at hi <;> simp [h₁, h₂]
    · have h₁ : n ∉ S.val := fun h => hn (hS h)
      have h₂ : n ∉ T.val := fun h => hn (hT h)
      simp [h₁, h₂]
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

lemma sum_two_pow (h : ℕ) : (∑ r : Fin h, (2 : ℤ) ^ r.val) = 2 ^ h - 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
    ring

lemma binary_zero (h : ℕ) (v : Fin h → ℤ) (hv : Ternary v)
    (hs : (∑ r, v r * (2 : ℤ) ^ r.val) = 0) : v = 0 := by
  induction h with
  | zero => ext i; exact Fin.elim0 i
  | succ h ih =>
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← Finset.sum_mul] at hs
    have hv₀ := abs_le.mp (hv 0)
    have h₀ : v 0 = 0 := by omega
    have htail : (∑ r : Fin h, v r.succ * (2 : ℤ) ^ r.val) = 0 := by omega
    have hi := ih (fun r => v r.succ) (fun r => hv r.succ) htail
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h₀
    · exact congr_fun hi i

lemma binary_bound (h : ℕ) (v : Fin h → ℤ) (hv : Ternary v) :
    |∑ r, v r * (2 : ℤ) ^ r.val| < (2 : ℤ) ^ h := by
  have h : |∑ r, v r * (2 : ℤ) ^ r.val| ≤ 2 ^ h - 1 := by
    calc
      _ ≤ ∑ r, |v r * (2 : ℤ) ^ r.val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin h, (2 : ℤ) ^ r.val := by
        apply Finset.sum_le_sum
        intro r _
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ r.val)]
        simpa using mul_le_mul_of_nonneg_right (hv r) (by positivity : (0 : ℤ) ≤ 2 ^ r.val)
      _ = _ := sum_two_pow h
  omega

lemma streams_relationFree {ι : Type*} [Fintype ι] (h : ℕ) (a : ι → ℤ)
    (hpos : ∀ i, 0 < a i)
    (hker : ∀ c : ι → ℤ, (∀ i, |c i| < (2 : ℤ) ^ h) →
      (∑ i, c i * a i) = 0 → c = 0) :
    RelationFree (fun p : ι × Fin h => (a p.1).toNat * 2 ^ p.2.val) := by
  intro v hv hs
  let c : ι → ℤ := fun i => ∑ r : Fin h, v (i, r) * (2 : ℤ) ^ r.val
  have hc : ∀ i, |c i| < (2 : ℤ) ^ h := fun i => binary_bound h _ (fun r => hv (i, r))
  have heq : (∑ i, c i * a i) = 0 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg (le_of_lt (hpos _))] at hs
    rw [Fintype.sum_prod_type] at hs
    convert hs using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hz := hker c hc heq
  have hstream (i : ι) : (fun r : Fin h => v (i, r)) = 0 :=
    binary_zero h _ (fun r => hv (i, r)) (congr_fun hz i)
  ext p
  exact congr_fun (hstream p.1) p.2

lemma binary_streams {n : ℕ} (h : ℕ) (a : Fin n → ℤ)
    (hpos : ∀ i, 0 < a i)
    (hker : ∀ c : Fin n → ℤ, (∀ i, |c i| < (2 : ℤ) ^ (h+1)) →
      (∑ i, c i * a i) = 0 → c = 0)
    (u : ℕ) (hu : ∀ i, (a i).toNat ≤ u) :
    ∃ A : Finset ℕ, SumDistinct A (u * 2 ^ h) ∧ A.card = n * (h+1) := by
  classical
  let f : Fin n × Fin (h+1) → ℕ := fun p => (a p.1).toNat * 2 ^ p.2.val
  have hf : RelationFree f := streams_relationFree (h+1) a hpos hker
  have hp (p : Fin n × Fin (h+1)) : 0 < f p :=
    Nat.mul_pos (Int.pos_iff_toNat_pos.mp (hpos p.1)) (pow_pos (by decide) _)
  have hb (p : Fin n × Fin (h+1)) : f p ≤ u * 2 ^ h := by
    apply Nat.mul_le_mul (hu p.1)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ p.2.isLt)
  obtain ⟨hA, hc⟩ := sumDistinct_image f hf (u * 2 ^ h) hp hb
  exact ⟨Finset.univ.image f, hA, by simpa using hc⟩

end DSSCounterexample.Approx
