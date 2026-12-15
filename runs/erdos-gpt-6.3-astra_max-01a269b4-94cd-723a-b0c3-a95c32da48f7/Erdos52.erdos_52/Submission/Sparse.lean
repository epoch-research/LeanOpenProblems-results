import Submission.Distributed

/-!
# Using different lists in different parts of the multiplier set

If products have only a short list of possible support labels for their
multipliers, we can sum the estimates for individual labels. In particular
this permits prime supports that vary across the set.
-/
open Finset Real
open scoped Pointwise
namespace Erdos52

lemma overlap {ι : Type} (I : Finset ι) (F : ι → Finset ℤ) (Y : Finset ℤ)
    (h : ∀ i ∈ I, F i ⊆ Y) (r : ℕ)
    (hl : ∀ y ∈ Y, (I.filter fun i ↦ y ∈ F i).card ≤ r) :
    (∑ i ∈ I, ((F i).card:ℝ)) ≤ r * (Y.card:ℝ) := by
  calc
    _ = ∑ i ∈ I, ∑ y ∈ Y, if y ∈ F i then (1:ℝ) else 0 := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [← sum_filter,show Y.filter (fun y ↦ y ∈ F i) = F i by
        ext y; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hy ↦ h i hi hy]
      simp
    _ ≤ _ := by
      rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun y hy ↦ ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hl y hy

/-- The number of primes per member matters, rather than the total number of
primes. `S` can for instance list the primes dividing each member, with no
bound on their multiplicities. -/
theorem sparse {δ : ℝ} (hd : 0 < δ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (A : Finset ℤ) (S : ℤ → Finset ℕ) (r : ℕ), 1 < A.card →
    (∀ a ∈ A, a ≠ 0) → (∀ a ∈ A, (S a).card ≤ r) →
    (∀ a ∈ A, ∀ p ∈ S a, p.Prime) →
    (∀ a ∈ A, ∀ b ∈ A, S (a*b) = S a ∪ S b) →
    (∀ a ∈ A, ∀ b ∈ A, S a = S b →
      (∀ p ∈ S a, padicValInt p a = padicValInt p b) → a=b) →
    (A.card:ℝ)^2 ≤ C^(r+1) * ((A.card:ℝ)^2)^δ * growth A := by
  obtain ⟨C,hC,h⟩ := separated hd
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨4*C,by linarith,?_⟩
  intro A S r ha hz hs hp hm hi
  let I := A.image S
  let D (s : Finset ℕ) := A.filter fun a ↦ S a = s
  let Q := C^(r+1) * ((A.card:ℝ)^2)^δ
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hu : ∀ s, D s ⊆ A := fun _ ↦ filter_subset ..
  have hv : ∀ s ∈ I, (A.card:ℝ)^2 ≤ Q * (A+A).card ∨
      (D s).card * (A.card:ℝ) ≤ Q * (D s*A).card := by
    intro s hmem
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hmem
    have h₁ : Set.InjOn (vector (S a).toList) ↑(D (S a)) := by
      intro x hx y hy he
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      apply hi x hx y hy (hx'.trans hy'.symm)
      intro p hpi
      rw [hx'] at hpi
      exact List.map_inj_left.mp he p (mem_toList.mpr hpi)
    have h₂ : C^((S a).toList.length+1) * ((D (S a)).card * (A.card:ℝ))^δ ≤ Q := by
      unfold Q; rw [length_toList,sq]
      have := hs a ha'
      have := card_le_card (hu (S a))
      gcongr
    rcases h (S a).toList (fun p h' ↦ hp a ha' _ (mem_toList.mp h')) A (D (S a)) ha
        (fun b hb ↦ hz b (hu _ hb)) h₁ with h'|h'
    · exact .inl (h'.trans (mul_le_mul_of_nonneg_right h₂ (by positivity)))
    · exact .inr (h'.trans (mul_le_mul_of_nonneg_right h₂ (by positivity)))
  have hl : ∑ s ∈ I, ((D s*A).card:ℝ) ≤ (2^(2*r):ℕ) * ((A*A).card:ℝ) := by
    apply overlap I (fun s ↦ D s*A) (A*A) (fun s _ ↦ mul_subset_mul (hu s) (Subset.refl A))
    intro y hy
    have ht : (I.filter fun s ↦ y ∈ D s*A) ⊆ (S y).powerset := by
      intro s h'
      obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp (mem_filter.mp h').2
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      rw [mem_powerset,hm b hb c hc,← hb']
      exact subset_union_left
    refine (card_le_card ht).trans ?_
    obtain ⟨a,ha',b,hb,rfl⟩ := mem_mul.mp hy
    rw [card_powerset,hm a ha' b hb]
    have := card_union_le (S a) (S b)
    have := hs a ha'
    have := hs b hb
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hg : (A.card:ℝ)^2 ≤ Q * (4:ℝ)^(r+1) * growth A := by
    by_cases hh : (A.card:ℝ)^2 ≤ Q * (A+A).card
    · refine hh.trans ?_
      rw [mul_assoc Q ((4:ℝ)^(r+1))]
      apply mul_le_mul_of_nonneg_left _ hq
      exact le_trans (show ((A+A).card:ℝ) ≤ growth A by exact_mod_cast (show (A+A).card ≤ growth A from le_max_left _ _))
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    have ht := sum_le_sum (s := I) (fun s h' ↦ (hv s h').resolve_left hh)
    have he : (∑ s ∈ I, ((D s).card:ℝ)) = A.card := by
      exact_mod_cast (card_eq_sum_card_fiberwise (s := A) (t := I) (f := S)
        (fun _ h' ↦ mem_image_of_mem _ h')).symm
    rw [← sum_mul,← mul_sum,he,← sq] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left hl hq).trans ?_)
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul,← mul_assoc]
    have hh' : (A*A).card ≤ growth A := le_max_right _ _
    norm_num
    gcongr <;> norm_num
  rw [mul_pow, mul_comm ((4:ℝ)^(r+1)),mul_assoc (C^(r+1)),mul_comm ((4:ℝ)^(r+1)),
    ← mul_assoc (C^(r+1))]
  exact hg
end Erdos52
