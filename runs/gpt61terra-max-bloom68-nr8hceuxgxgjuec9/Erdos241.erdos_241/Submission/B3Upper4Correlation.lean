import Submission.BoseDifferences
import Submission.BoseGeneralUpper

/-!
# Triple-sum uniqueness and fourth correlations

All definitions here are independent of the two admitted declarations in
`Submission.Spec`.  `rho A t` counts ordered quadruples in `A` with signed
pair-sum difference `t`.  `differences A` also includes zero; this costs only
an immaterial extra exceptional difference in the eventual estimate.
-/

open Finset

namespace B3Upper4

/-- All signed differences, including zero. -/
def differences (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ A).image fun p => (p.1 : ℤ) - (p.2 : ℤ)

/-- The ordered quadruples with a prescribed difference of pair sums. -/
def rhoQuad (A : Finset ℕ) (t : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p =>
    (p.1.1 : ℤ) + (p.1.2 : ℤ) - (p.2.1 : ℤ) - (p.2.2 : ℤ) = t

/-- The fourth correlation of the indicator of `A`. -/
def rho (A : Finset ℕ) (t : ℤ) : ℕ := (rhoQuad A t).card

lemma differences_card_le (A : Finset ℕ) : (differences A).card ≤ A.card ^ 2 := by
  calc
    _ ≤ (A ×ˢ A).card := Finset.card_image_le
    _ = A.card ^ 2 := by simp [pow_two]

lemma triple_multiset_eq {A : Finset ℕ} (h : BoseCounting.IsBr A 3)
    {a b c d e f : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hs : a+b+c = d+e+f) :
    a ::ₘ b ::ₘ c ::ₘ (0 : Multiset ℕ) =
      d ::ₘ e ::ₘ f ::ₘ (0 : Multiset ℕ) := by
  apply h
  · simp
  · simp
  · intro x hx
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simpa [add_assoc] using hs

/-- A B₃ set is also B₂; the two ordered representations are permutations. -/
theorem pair_unique {A : Finset ℕ} (h : BoseCounting.IsBr A 3)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hs : a+b = c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ht := triple_multiset_eq h ha ha hb ha hc hd (by omega : a+a+b = a+c+d)
  have hp : a ::ₘ b ::ₘ (0 : Multiset ℕ) = c ::ₘ d ::ₘ (0 : Multiset ℕ) :=
    (Multiset.cons_inj_right a).mp ht
  have hm : a ∈ c ::ₘ d ::ₘ (0 : Multiset ℕ) := hp ▸ Multiset.mem_cons_self a _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
  rcases hm with hac | had
  · subst c
    left
    refine ⟨rfl, ?_⟩
    have h1 := (Multiset.cons_inj_right a).mp hp
    simpa using h1
  · subst d
    right
    refine ⟨rfl, ?_⟩
    rw [Multiset.cons_swap c a] at hp
    have h1 := (Multiset.cons_inj_right a).mp hp
    simpa using h1

/-- Every representation of a nonzero difference `u-v` must use `u` in its
positive pair. -/
lemma positive_pair_contains_difference_head {A : Finset ℕ} (h : BoseCounting.IsBr A 3)
    {a b c d u v : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (ht : (a : ℤ) + b - c - d = (u : ℤ) - v) : a = u ∨ b = u := by
  have hi : (a : ℤ) + b + v = (c : ℤ) + d + u := by omega
  have hn : a+b+v = c+d+u := by exact_mod_cast hi
  have hms := triple_multiset_eq h ha hb hv hc hd hu hn
  have hm : u ∈ c ::ₘ d ::ₘ u ::ₘ (0 : Multiset ℕ) := by simp
  rw [← hms] at hm
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
  rcases hm with h1 | h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm
  · exact False.elim (huv h1)

/-- At difference zero B₂ uniqueness gives at most two choices of the negative
pair for each positive pair. -/
theorem rho_zero_le (A : Finset ℕ) (h : BoseCounting.IsBr A 3) :
    rho A 0 ≤ 2 * A.card ^ 2 := by
  let T := A ×ˢ A
  let L := T.image (fun p => (p, p))
  let R := T.image (fun p => (p, (p.2, p.1)))
  have hsub : rhoQuad A 0 ⊆ L ∪ R := by
    rintro ⟨⟨a,b⟩,c,d⟩ hp
    simp only [rhoQuad, mem_filter, mem_product] at hp
    rcases hp with ⟨⟨⟨ha,hb⟩,hc,hd⟩,ht⟩
    have hi : (a : ℤ) + b = (c : ℤ) + d := by omega
    have hn : a+b = c+d := by exact_mod_cast hi
    rcases pair_unique h ha hb hc hd hn with ⟨hac,hbd⟩ | ⟨had,hbc⟩
    · subst c; subst d
      exact mem_union_left R (mem_image.mpr ⟨(a,b), by simp [T, ha, hb], rfl⟩)
    · subst d; subst c
      exact mem_union_right L (mem_image.mpr ⟨(a,b), by simp [T, ha, hb], rfl⟩)
  have hL : L.card ≤ A.card^2 := by
    calc
      _ ≤ T.card := card_image_le
      _ = _ := by simp [T, pow_two]
  have hR : R.card ≤ A.card^2 := by
    calc
      _ ≤ T.card := card_image_le
      _ = _ := by simp [T, pow_two]
  have hu := card_union_le L R
  have hc := card_le_card hsub
  dsimp [rho]
  omega


/-- A nonzero signed difference has at most one ordered representation. -/
theorem nonzero_difference_unique {A : Finset ℕ} (h : BoseCounting.IsBr A 3)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hs : (a : ℤ) - b = (c : ℤ) - d) : a = c ∧ b = d := by
  have hi : (a : ℤ) + d = (c : ℤ) + b := by omega
  have hn : a+d = c+b := by exact_mod_cast hi
  rcases pair_unique h ha hd hc hb hn with ⟨hac,hdb⟩ | ⟨hab',_⟩
  · exact ⟨hac, hdb.symm⟩
  · exact False.elim (hab hab')

/-- The fourth correlation at a nonzero difference from `A-A` is at most
`4 |A|`.  This upper bound includes repetitions in the quadruples. -/
theorem rho_difference_le {A : Finset ℕ} (h : BoseCounting.IsBr A 3)
    {t : ℤ} (ht : t ∈ differences A) (ht0 : t ≠ 0) : rho A t ≤ 4 * A.card := by
  obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_image.mp ht
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  have huv' : u ≠ v := by
    intro heq
    subst v
    simp at ht0
  let S₁ := A.image (fun b => ((u,b),(b,v)))
  let S₂ := A.image (fun b => ((u,b),(v,b)))
  let S₃ := A.image (fun a => ((a,u),(a,v)))
  let S₄ := A.image (fun a => ((a,u),(v,a)))
  have hsub : rhoQuad A ((u : ℤ) - v) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    rintro ⟨⟨a,b⟩,c,d⟩ hp
    simp only [rhoQuad, mem_filter, mem_product] at hp
    rcases hp with ⟨⟨⟨ha,hb⟩,hc,hd⟩,heq⟩
    rcases positive_pair_contains_difference_head h ha hb hc hd hu hv huv' heq with hau | hbu
    · subst a
      have hi : (b : ℤ) + v = (c : ℤ) + d := by omega
      have hn : b+v = c+d := by exact_mod_cast hi
      rcases pair_unique h hb hv hc hd hn with ⟨hbc,hvd⟩ | ⟨hbd,hvc⟩
      · subst c; subst d
        simp [S₁, S₂, S₃, S₄, hb]
      · subst d; subst c
        simp [S₁, S₂, S₃, S₄, hb]
    · subst b
      have hi : (a : ℤ) + v = (c : ℤ) + d := by omega
      have hn : a+v = c+d := by exact_mod_cast hi
      rcases pair_unique h ha hv hc hd hn with ⟨hac,hvd⟩ | ⟨had,hvc⟩
      · subst c; subst d
        simp [S₁, S₂, S₃, S₄, ha]
      · subst d; subst c
        simp [S₁, S₂, S₃, S₄, ha]
  have h1 : S₁.card ≤ A.card := card_image_le
  have h2 : S₂.card ≤ A.card := card_image_le
  have h3 : S₃.card ≤ A.card := card_image_le
  have h4 : S₄.card ≤ A.card := card_image_le
  have hu12 := card_union_le S₁ S₂
  have hu123 := card_union_le (S₁ ∪ S₂) S₃
  have hu1234 := card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
  have hc := card_le_card hsub
  dsimp [rho]
  omega


/-- Away from all differences of elements of `A`, fixing the first positive
summand fixes the second positive summand. -/
lemma second_coordinate_unique_not_difference {A : Finset ℕ}
    (h : BoseCounting.IsBr A 3) {t : ℤ} (ht : t ∉ differences A)
    {a b c d b' c' d' : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hb' : b' ∈ A) (hc' : c' ∈ A) (hd' : d' ∈ A)
    (he : (a : ℤ) + b - c - d = t)
    (he' : (a : ℤ) + b' - c' - d' = t) : b = b' := by
  by_contra hbb
  have hi : (b : ℤ) + c' + d' = (b' : ℤ) + c + d := by omega
  have hn : b + c' + d' = b' + c + d := by exact_mod_cast hi
  have hms := triple_multiset_eq h hb hc' hd' hb' hc hd hn
  have hm : b ∈ b' ::ₘ c ::ₘ d ::ₘ (0 : Multiset ℕ) :=
    hms ▸ Multiset.mem_cons_self b _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
  rcases hm with h1 | h1 | h1
  · exact hbb h1
  · apply ht
    apply mem_image.mpr
    refine ⟨(a,d), mem_product.mpr ⟨ha,hd⟩, ?_⟩
    dsimp
    omega
  · apply ht
    apply mem_image.mpr
    refine ⟨(a,c), mem_product.mpr ⟨ha,hc⟩, ?_⟩
    dsimp
    omega

/-- Outside `A-A`, the fourth correlation has at most `2 |A|` terms. -/
theorem rho_outside_differences_le {A : Finset ℕ} (h : BoseCounting.IsBr A 3)
    {t : ℤ} (ht : t ∉ differences A) : rho A t ≤ 2 * A.card := by
  let F : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × Bool :=
    fun q => (q.1.1, decide (q.2.1 ≤ q.2.2))
  have hcard : (rhoQuad A t).card ≤ (A ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn F
    · rintro ⟨⟨a,b⟩,c,d⟩ hp
      change ((a,b),(c,d)) ∈ rhoQuad A t at hp
      change F ((a,b),(c,d)) ∈ A ×ˢ (univ : Finset Bool)
      simp only [rhoQuad, mem_filter, mem_product] at hp
      simp only [F, mem_product, mem_univ, and_true]
      exact hp.1.1.1
    · rintro ⟨⟨a,b⟩,c,d⟩ hp ⟨⟨a',b'⟩,c',d'⟩ hp' heq
      change ((a,b),(c,d)) ∈ rhoQuad A t at hp
      change ((a',b'),(c',d')) ∈ rhoQuad A t at hp'
      simp only [rhoQuad, mem_filter, mem_product] at hp hp'
      rcases hp with ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩
      rcases hp' with ⟨⟨⟨ha',hb'⟩,hc',hd'⟩,he'⟩
      have haa' : a = a' := congrArg Prod.fst heq
      have hc_order : (c ≤ d) ↔ (c' ≤ d') := decide_eq_decide.mp (congrArg Prod.snd heq)
      subst a'
      have hbb' := second_coordinate_unique_not_difference h ht ha hb hc hd hb' hc' hd' he he'
      subst b'
      have hi : (c : ℤ) + d = (c' : ℤ) + d' := by omega
      have hn : c+d = c'+d' := by exact_mod_cast hi
      rcases pair_unique h hc hd hc' hd' hn with ⟨hcc,hdd⟩ | ⟨hcd,hdc⟩
      · subst c'; subst d'; rfl
      · subst d'; subst c'
        have hcd : c = d := by omega
        subst d
        rfl
  simpa [rho, Finset.card_product, mul_comm] using hcard

/-- A uniform bound convenient for summing over smoothing shifts. -/
theorem rho_uniform_le (A : Finset ℕ) (h : BoseCounting.IsBr A 3) (t : ℤ) :
    rho A t ≤ 2*A.card + (if t ∈ differences A then 2*A.card else 0) +
      (if t = 0 then 2*A.card^2 else 0) := by
  by_cases h0 : t = 0
  · subst t
    have hz := rho_zero_le A h
    by_cases hd0 : (0 : ℤ) ∈ differences A <;> simp [hd0] <;> omega
  · by_cases hd : t ∈ differences A
    · have hr := rho_difference_le h hd h0
      simp [hd,h0]
      omega
    · have hr := rho_outside_differences_le h hd
      simp [hd,h0]
      exact hr

#print axioms pair_unique
#print axioms nonzero_difference_unique
#print axioms rho_difference_le
#print axioms rho_zero_le
#print axioms rho_outside_differences_le
#print axioms rho_uniform_le

end B3Upper4
