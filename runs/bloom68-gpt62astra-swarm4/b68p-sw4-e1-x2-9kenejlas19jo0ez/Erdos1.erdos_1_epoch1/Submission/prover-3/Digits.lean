import Mathlib

namespace E1D

/-- Interpret a set of binary places below `r` as a natural number. -/
private def digitCode {r : ℕ} (J : Finset (Fin r)) : ℕ :=
  ∑ j ∈ J.map Fin.valEmbedding, 2 ^ j

private theorem digitCode_lt {r : ℕ} (J : Finset (Fin r)) : digitCode J < 2 ^ r := by
  apply Nat.geomSum_lt (by decide : 2 ≤ 2)
  intro k hk
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
  exact j.isLt

private theorem digitCode_injective {r : ℕ} : Function.Injective (@digitCode r) := by
  intro J K h
  apply Finset.map_injective Fin.valEmbedding
  exact Finset.geomSum_injective (by decide : 2 ≤ 2) h

private def digitFiber {m r : ℕ} (S : Finset (Fin m × Fin r)) (i : Fin m) : Finset (Fin r) :=
  Finset.univ.filter fun j ↦ (i, j) ∈ S

/-- Regroup an indexed subset sum by its first coordinate. -/
private theorem sum_by_digitFiber {m r : ℕ} (u : Fin m → ℕ) (S : Finset (Fin m × Fin r)) :
    (∑ p ∈ S, 2 ^ p.2.val * u p.1) = ∑ i, digitCode (digitFiber S i) * u i := by
  rw [← Finset.sum_ite_mem_eq S (fun p ↦ 2 ^ p.2.val * u p.1), Fintype.sum_prod_type]
  simp only [digitCode, Finset.sum_map, Finset.sum_mul, digitFiber, Finset.sum_filter,
    Fin.valEmbedding_apply, ite_mul, zero_mul]

/-- Equal weighted sums of digits in `[0,q)` give a short signed relation on `w`.
Choose the positive sign also when `w i = 0`, so reflecting signs never loses information. -/
private theorem box_abs_coeff_eq {m q : ℕ} (w : Fin m → ℤ)
    (hker : ∀ z : Fin m → ℤ, (∀ i, (z i).natAbs < q) → (∑ i, z i * w i = 0) → z = 0)
    {a b : Fin m → ℕ} (ha : ∀ i, a i < q) (hb : ∀ i, b i < q)
    (hs : ∑ i, a i * (w i).natAbs = ∑ i, b i * (w i).natAbs) : a = b := by
  let z (i : Fin m) : ℤ :=
    if 0 ≤ w i then (a i : ℤ) - b i else (b i : ℤ) - a i
  have hshort (i : Fin m) : (z i).natAbs < q := by
    have h₁ := ha i
    have h₂ := hb i
    dsimp [z]
    split_ifs <;> omega
  have hs' : ∑ i, (a i : ℤ) * ((w i).natAbs : ℤ) = ∑ i, (b i : ℤ) * ((w i).natAbs : ℤ) := by
    exact_mod_cast hs
  have hz : ∑ i, z i * w i = 0 := calc
    _ = ∑ i, ((a i : ℤ) - b i) * ((w i).natAbs : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [z]
      split_ifs with h
      · rw [Int.natAbs_of_nonneg h]
      · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)]
        ring
    _ = 0 := by simpa only [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hs'
  funext i
  have hi := congrFun (hker z hshort hz) i
  change z i = 0 at hi
  dsimp [z] at hi
  split_ifs at hi <;> omega

/-- Dyadic weights have distinct indexed subset sums, before taking their image in `ℕ`. -/
private theorem indexed_dyadic_injective {m r : ℕ} (w : Fin m → ℤ)
    (hker : ∀ z : Fin m → ℤ, (∀ i, (z i).natAbs < 2 ^ r) → (∑ i, z i * w i = 0) → z = 0) :
    Function.Injective (fun S : Finset (Fin m × Fin r) ↦ ∑ p ∈ S, 2 ^ p.2.val * (w p.1).natAbs) := by
  intro S T h
  simp only [sum_by_digitFiber (fun i ↦ (w i).natAbs)] at h
  have heq := box_abs_coeff_eq w hker (fun i ↦ digitCode_lt (digitFiber S i))
    (fun i ↦ digitCode_lt (digitFiber T i)) h
  ext ⟨i, j⟩
  have hf := digitCode_injective (congrFun heq i)
  simpa [digitFiber] using Finset.ext_iff.mp hf j

-- The requested positive-dimension assumptions are redundant: an empty index set also works.
set_option linter.unusedVariables false in
/-- Expand each integer row weight into `r` dyadic places. The resulting set
of `m * r` positive naturals has distinct subset sums. -/
theorem box_to_DSS {m r B : ℕ} (hm : 0 < m) (hr : 0 < r) (w : Fin m → ℤ)
    (hb : ∀ i, (w i).natAbs ≤ B)
    (hker : ∀ z : Fin m → ℤ, (∀ i, (z i).natAbs < 2 ^ r) → (∑ i, z i * w i = 0) → z = 0) :
    ∃ A : Finset ℕ, A.card = m * r ∧ A ⊆ Finset.Icc 1 (2 ^ (r - 1) * B) ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let d (p : Fin m × Fin r) := 2 ^ p.2.val * (w p.1).natAbs
  have hD : Function.Injective (fun S : Finset (Fin m × Fin r) ↦ S.sum d) :=
    indexed_dyadic_injective w hker
  -- Singleton sums separate indices, so taking the image loses no entries.
  have hd : Function.Injective d := by
    intro p q hpq
    have h : ({p} : Finset _) = {q} := hD (by simpa using hpq)
    simpa using h
  let e : (Fin m × Fin r) ↪ ℕ := ⟨d, hd⟩
  refine ⟨Finset.univ.map e, by simp, ?_, ?_⟩
  · intro n hn
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hn
    apply Finset.mem_Icc.mpr
    constructor
    · change 1 ≤ d p
      by_contra! hz
      have h0 : d p = 0 := by omega
      have h : ({p} : Finset _) = ∅ := hD (by simpa using h0)
      exact Finset.singleton_ne_empty _ h
    · change 2 ^ p.2.val * (w p.1).natAbs ≤ 2 ^ (r - 1) * B
      have hj := p.2.isLt
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (hb p.1)
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ h
    obtain ⟨P, _, hP⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨Q, _, hQ⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hT)
    apply Subtype.ext
    change S = T
    change S.sum id = T.sum id at h
    rw [hP, hQ] at h ⊢
    apply congrArg (Finset.map e)
    apply hD
    simpa [Finset.sum_map, e] using h

end E1D
