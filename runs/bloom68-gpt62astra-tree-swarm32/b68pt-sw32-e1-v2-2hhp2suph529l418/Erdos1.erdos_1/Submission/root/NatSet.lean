import Submission.Model

/-! # Passing from signed weights to sets of natural numbers -/

namespace DistinctSum
private theorem free_natAbs_cast {ι : Type*} [Fintype ι] (a : ι → ℤ) (ha : Free a) : Free (fun i => ((a i).natAbs : ℤ)) := by
  intro x hxe hxz i
  let y : ι → ℤ := fun j => if 0 ≤ a j then x j else -x j
  have hye : ∀ j, Ternary (y j) := by
    intro j
    by_cases hh : 0 ≤ a j
    · simpa [y, hh] using hxe j
    · rcases hxe j with h | h | h <;> simp [Ternary, y, h, hh]
  have hyz : ∑ j, y j * a j = 0 := by
    calc
      _ = ∑ j, x j * ((a j).natAbs : ℤ) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hh : 0 ≤ a j
        · simp [y, hh, abs_of_nonneg hh]
        · simp [y, hh, abs_of_nonpos (le_of_lt (lt_of_not_ge hh))]
      _ = 0 := hxz
  have h := ha y hye hyz i
  by_cases hh : 0 ≤ a i <;> simpa [y, hh] using h

private theorem free_subsum_inj {ι : Type*} [Fintype ι] (a : ι → ℤ) (ha : Free a) :
    Function.Injective (fun S : Finset ι => ∑ i ∈ S, a i) := by
  classical
  intro S T h
  let z (i : ι) : ℤ := (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)
  have bound : ∀ i, Ternary (z i) := fun i => by
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [Ternary, z, hs, ht]
  have dot : ∑ i, z i * a i = 0 := by
    change ∑ i ∈ S, a i = ∑ i ∈ T, a i at h
    simpa [z, sub_mul, ite_mul, Finset.sum_sub_distrib] using sub_eq_zero.2 h
  ext i
  have hi := ha z bound dot i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [z, hs, ht] at hi ⊢

private theorem free_nonzero {ι : Type*} [Fintype ι] (a : ι → ℤ) (ha : Free a) (i:ι) : a i ≠ 0 := by
  classical
  intro hi
  have hfalse : ({i} : Finset ι) = ∅ := free_subsum_inj a ha (by simpa using hi)
  simp at hfalse

private theorem free_injective {ι : Type*} [Fintype ι] (a : ι → ℤ) (ha : Free a) : Function.Injective a := by
  intro i j hij
  classical
  have h : ({i} : Finset ι) = {j} := free_subsum_inj a ha (by simpa using hij)
  simpa using h

private theorem sum_filter_preimage_nat {ι : Type*} [Fintype ι] (b : ι → ℕ)
    (hb : Function.Injective b) (S : Finset ℕ) (hS : S ⊆ Finset.univ.image b) :
    (∑ i, if b i ∈ S then (b i : ℤ) else 0) = ((S.sum (id : ℕ → ℕ) : ℕ) : ℤ) := by
  classical
  let V := Finset.univ.filter (fun i => b i ∈ S)
  have im : V.image b = S := by
    ext n
    constructor
    · intro hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      exact (Finset.mem_filter.mp hi).2
    · intro hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS hn)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
  calc
    _ = (∑ i ∈ V, (b i : ℤ)) := (Finset.sum_filter _ _).symm
    _ = (∑ n ∈ V.image b, (n : ℤ)) := (Finset.sum_image (fun a _ b _ eq => hb eq)).symm
    _ = _ := by simp [im]

/-- Turn an indexed list of signed ternary-relation-free integers into a sum-distinct
set of nonnegative integers; sign changes and deletion of the labels cost no points. -/
theorem free_to_finset {ι : Type*} [Fintype ι] (a : ι → ℤ) (ha : Free a)
    (D : ℕ) (hD : ∀ i, |a i| ≤ (D : ℤ)) :
    ∃ A : Finset ℕ, A.card = Fintype.card ι ∧ A ⊆ Finset.Icc 1 D ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let b : ι → ℕ := fun i => (a i).natAbs
  have h : Free (fun i => (b i : ℤ)) := free_natAbs_cast a ha
  have hb : Function.Injective b := by
    intro i j hij
    exact free_injective _ h (congrArg (fun n : ℕ => (n : ℤ)) hij)
  let A : Finset ℕ := Finset.univ.image b
  refine ⟨A, ?_, ?_, ?_⟩
  · simp [A, Finset.card_image_of_injective _ hb]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have h0 := free_nonzero _ h i
      change (b i : ℤ) ≠ 0 at h0
      omega
    · have hi : (b i : ℤ) ≤ (D : ℤ) := by simpa only [b, Int.natCast_natAbs] using hD i
      exact_mod_cast hi
  · rintro ⟨S, hS⟩ ⟨U, hU⟩ hSU
    change S.sum id = U.sum id at hSU
    let x : ι → ℤ := fun i => (if b i ∈ S then (1 : ℤ) else 0) - (if b i ∈ U then 1 else 0)
    have hx : ∀ i, Ternary (x i) := by
      intro i
      by_cases hs : b i ∈ S <;> by_cases hu : b i ∈ U <;> simp [x, hs, hu, Ternary]
    have heq : ∑ i, x i * (b i : ℤ) = 0 := by
      simp only [x, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        sum_filter_preimage_nat b hb S (Finset.mem_powerset.mp hS),
        sum_filter_preimage_nat b hb U (Finset.mem_powerset.mp hU), hSU, sub_self]
    have hzero := h x hx heq
    apply Subtype.ext
    ext n
    by_cases hn : n ∈ A
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      specialize hzero i
      by_cases hs : b i ∈ S <;> by_cases hu : b i ∈ U <;> simp_all [x]
    · have hs : n ∉ S := fun hnS => hn ((Finset.mem_powerset.mp hS) hnS)
      have hu : n ∉ U := fun hnU => hn ((Finset.mem_powerset.mp hU) hnU)
      simp [hs, hu]
end DistinctSum
