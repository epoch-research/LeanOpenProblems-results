import Submission.BoseChowla

/-!
# Structural and Combinatorial Bounds for $B_3$ Sets
-/

open Finset

namespace Erdos241

/-- A finite set `A : Finset ℕ` is a $B_r$ set if all $r$-element multisets in `A`
have distinct sums. -/
def IsBSet (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = r → m₂.card = r →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

lemma IsBSet.mono {r : ℕ} {A B : Finset ℕ} (hB : IsBSet r B) (hAB : A ⊆ B) :
    IsBSet r A := by
  intro m₁ m₂ hm₁ hm₂ h₁ h₂ hsum
  exact hB m₁ m₂ hm₁ hm₂ (fun x hx ↦ hAB (h₁ x hx)) (fun x hx ↦ hAB (h₂ x hx)) hsum

/-- Every $B_3$ set is also a $B_2$ set. -/
lemma IsBSet.b2_of_b3 {A : Finset ℕ} (hA : IsBSet 3 A) : IsBSet 2 A := by
  intro m₁ m₂ hm₁ hm₂ h₁ h₂ hsum
  have ha : m₁ ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hm₁
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero ha
  have hxA : x ∈ A := h₁ x hx
  have hcard₁ : (x ::ₘ m₁).card = 3 := by simp [hm₁]
  have hcard₂ : (x ::ₘ m₂).card = 3 := by simp [hm₂]
  have hmem₁ : ∀ y ∈ x ::ₘ m₁, y ∈ A := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact hxA
    · exact h₁ y hy
  have hmem₂ : ∀ y ∈ x ::ₘ m₂, y ∈ A := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact hxA
    · exact h₂ y hy
  have hsum' : (x ::ₘ m₁).sum = (x ::ₘ m₂).sum := by
    simp [hsum]
  have heq := hA (x ::ₘ m₁) (x ::ₘ m₂) hcard₁ hcard₂ hmem₁ hmem₂ hsum'
  exact (Multiset.cons_inj_right x).mp heq

/-- In a $B_3$ set `A`, if `a₁ + a₂ + a₃ = b₁ + b₂ + b₃` with all elements in `A`, then the
multisets `{a₁, a₂, a₃}` and `{b₁, b₂, b₃}` are equal. -/
lemma IsBSet.eq_of_sum_three_eq {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (hb₃ : b₃ ∈ A)
    (hsum : a₁ + a₂ + a₃ = b₁ + b₂ + b₃) :
    ({a₁, a₂, a₃} : Multiset ℕ) = {b₁, b₂, b₃} := by
  apply hA
  · simp
  · simp
  · intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp; omega

/-- In a $B_3$ set `A`, if `a₁ < a₂` and `b₁ < b₂` in `A` have `a₂ - a₁ = b₂ - b₁`,
then `a₁ = b₁` and `a₂ = b₂`. -/
lemma IsBSet.diff_injective {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A)
    (ha : a₁ < a₂) (hb : b₁ < b₂)
    (hdiff : a₂ - a₁ = b₂ - b₁) : a₁ = b₁ ∧ a₂ = b₂ := by
  have hB2 := hA.b2_of_b3
  have hsum : a₂ + b₁ = b₂ + a₁ := by omega
  have hm : ({a₂, b₁} : Multiset ℕ) = {b₂, a₁} := by
    apply hB2
    · simp
    · simp
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · simp [hsum]
  have hmem : a₂ ∈ ({b₂, a₁} : Multiset ℕ) := by
    rw [← hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h1 | h2
  · omega
  · omega

/-- For an ordered triple `a₁ < a₂ < a₃` in a $B_3$ set `A`, the mid-point element
`a₁ + a₃ - a₂` never belongs to `A`. -/
lemma IsBSet.mid_not_mem {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ : ℕ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    a₁ + a₃ - a₂ ∉ A := by
  intro hmem
  have hB2 := hA.b2_of_b3
  set b := a₁ + a₃ - a₂
  have hsum : a₁ + a₃ = a₂ + b := by omega
  have hm : ({a₁, a₃} : Multiset ℕ) = {a₂, b} := by
    apply hB2
    · simp
    · simp
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · simp [hsum]
  have ha₁_mem : a₁ ∈ ({a₂, b} : Multiset ℕ) := by rw [← hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem
  rcases ha₁_mem with h1 | h2 <;> omega

/-- For ordered triples `a₁ < a₂ < a₃` and `b₁ < b₂ < b₃` in a $B_3$ set `A`,
if `a₁ + a₃ - a₂ = b₁ + b₃ - b₂`, then `(a₁, a₂, a₃) = (b₁, b₂, b₃)`. -/
lemma IsBSet.mid_injective {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (hb₃ : b₃ ∈ A)
    (ha12 : a₁ < a₂) (ha23 : a₂ < a₃)
    (hb12 : b₁ < b₂) (hb23 : b₂ < b₃)
    (heq : a₁ + a₃ - a₂ = b₁ + b₃ - b₂) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  have hsum : a₁ + a₃ + b₂ = b₁ + b₃ + a₂ := by omega
  have hm := hA.eq_of_sum_three_eq ha₁ ha₃ hb₂ hb₁ hb₃ ha₂ hsum
  have ha₂_mem : a₂ ∈ ({a₁, a₃, b₂} : Multiset ℕ) := by rw [hm]; simp
  have hb₁_mem : b₁ ∈ ({a₁, a₃, b₂} : Multiset ℕ) := by rw [hm]; simp
  have hb₃_mem : b₃ ∈ ({a₁, a₃, b₂} : Multiset ℕ) := by rw [hm]; simp
  have ha₁_mem : a₁ ∈ ({b₁, b₃, a₂} : Multiset ℕ) := by rw [← hm]; simp
  have ha₃_mem : a₃ ∈ ({b₁, b₃, a₂} : Multiset ℕ) := by rw [← hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₂_mem hb₁_mem hb₃_mem ha₁_mem ha₃_mem
  rcases ha₂_mem with rfl | rfl | h_a2_b2
  · omega
  · omega
  · subst h_a2_b2
    rcases ha₁_mem with rfl | rfl | rfl
    · rcases ha₃_mem with rfl | rfl | rfl <;> omega
    · omega
    · omega

/-- The finset of strictly ordered triples `(a₁, a₂, a₃)` of elements of `A`. -/
def orderedTriples (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ (A ×ˢ A)).filter (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2)

@[simp]
lemma mem_orderedTriples {A : Finset ℕ} {a₁ a₂ a₃ : ℕ} :
    (a₁, a₂, a₃) ∈ orderedTriples A ↔
      a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₁ < a₂ ∧ a₂ < a₃ := by
  simp [orderedTriples, and_assoc]

lemma card_orderedTriples (A : Finset ℕ) :
    (orderedTriples A).card = A.card.choose 3 := by
  rw [← Finset.card_powersetCard 3 A]
  apply Finset.card_bij (fun t _ ↦ ({t.1, t.2.1, t.2.2} : Finset ℕ))
  · intro ⟨a₁, a₂, a₃⟩ ht
    rw [mem_orderedTriples] at ht
    rcases ht with ⟨ha₁, ha₂, ha₃, h12, h23⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
  · intro ⟨a₁, a₂, a₃⟩ ht ⟨b₁, b₂, b₃⟩ hs heq
    rw [mem_orderedTriples] at ht hs
    dsimp only at heq
    have ha₁ : a₁ ∈ ({b₁, b₂, b₃} : Finset ℕ) := by rw [← heq]; simp
    have ha₂ : a₂ ∈ ({b₁, b₂, b₃} : Finset ℕ) := by rw [← heq]; simp
    have ha₃ : a₃ ∈ ({b₁, b₂, b₃} : Finset ℕ) := by rw [← heq]; simp
    have hb₁ : b₁ ∈ ({a₁, a₂, a₃} : Finset ℕ) := by rw [heq]; simp
    have hb₂ : b₂ ∈ ({a₁, a₂, a₃} : Finset ℕ) := by rw [heq]; simp
    have hb₃ : b₃ ∈ ({a₁, a₂, a₃} : Finset ℕ) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂ ha₃ hb₁ hb₂ hb₃
    ext <;> simp <;> omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases hs with ⟨hsA, hscard⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hscard
    have hx : x ∈ A := hsA (by simp)
    have hy : y ∈ A := hsA (by simp)
    have hz : z ∈ A := hsA (by simp)
    have hsort : ∃ a₁ a₂ a₃ : ℕ, a₁ < a₂ ∧ a₂ < a₃ ∧ ({a₁, a₂, a₃} : Finset ℕ) = {x, y, z} := by
      rcases lt_trichotomy x y with hxy' | rfl | hyx'
      · rcases lt_trichotomy y z with hyz' | rfl | hzy'
        · exact ⟨x, y, z, hxy', hyz', rfl⟩
        · exact (hyz rfl).elim
        · rcases lt_trichotomy x z with hxz' | rfl | hzx'
          · refine ⟨x, z, y, hxz', hzy', ?_⟩; ext; simp; tauto
          · exact (hxz rfl).elim
          · refine ⟨z, x, y, hzx', hxy', ?_⟩; ext; simp; tauto
      · exact (hxy rfl).elim
      · rcases lt_trichotomy x z with hxz' | rfl | hzx'
        · refine ⟨y, x, z, hyx', hxz', ?_⟩; ext; simp; tauto
        · exact (hxz rfl).elim
        · rcases lt_trichotomy y z with hyz' | rfl | hzy'
          · refine ⟨y, z, x, hyz', hzx', ?_⟩; ext; simp; tauto
          · exact (hyz rfl).elim
          · refine ⟨z, y, x, hzy', hyx', ?_⟩; ext; simp; tauto
    rcases hsort with ⟨a₁, a₂, a₃, h12, h23, heq⟩
    have ha₁ : a₁ ∈ A := hsA (by rw [← heq]; simp)
    have ha₂ : a₂ ∈ A := hsA (by rw [← heq]; simp)
    have ha₃ : a₃ ∈ A := hsA (by rw [← heq]; simp)
    exact ⟨⟨a₁, a₂, a₃⟩, mem_orderedTriples.mpr ⟨ha₁, ha₂, ha₃, h12, h23⟩, heq⟩

/-- For any $B_3$ subset `A ⊆ Icc 1 N`, the mid-point sum-difference map embeds
`orderedTriples A` into `(Icc 1 N) \ A`, yielding `A.card.choose 3 + A.card ≤ N`. -/
theorem IsBSet.choose_three_add_card_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    A.card.choose 3 + A.card ≤ N := by
  have hle : (orderedTriples A).card ≤ ((Icc 1 N) \ A).card := by
    apply Finset.card_le_card_of_injOn (fun t ↦ t.1 + t.2.2 - t.2.1)
    · intro ⟨a₁, a₂, a₃⟩ ht
      rw [Finset.mem_coe, mem_orderedTriples] at ht
      rcases ht with ⟨ha₁, ha₂, ha₃, h12, h23⟩
      have ha₁_Icc := Finset.mem_Icc.mp (hAN ha₁)
      have ha₃_Icc := Finset.mem_Icc.mp (hAN ha₃)
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, hA.mid_not_mem ha₁ ha₂ ha₃ h12 h23⟩
    · intro ⟨a₁, a₂, a₃⟩ ht ⟨b₁, b₂, b₃⟩ hs heq
      rw [Finset.mem_coe, mem_orderedTriples] at ht hs
      rcases ht with ⟨ha₁, ha₂, ha₃, ha12, ha23⟩
      rcases hs with ⟨hb₁, hb₂, hb₃, hb12, hb23⟩
      dsimp only at heq
      have h := hA.mid_injective ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ ha12 ha23 hb12 hb23 heq
      ext <;> simp [h.1, h.2.1, h.2.2]
  rw [card_orderedTriples] at hle
  have hsdiff : ((Icc 1 N) \ A).card + A.card = (Icc 1 N).card :=
    Finset.card_sdiff_add_card_eq_card hAN
  rw [Nat.card_Icc] at hsdiff
  omega

/-- The finset of triples `(a₁, a₂, a₃)` in `A` with `a₁ < a₂` and `a₃ ∉ {a₁, a₂}`,
representing the `3 * (#A).choose 3` elements `a₁ + a₂ - a₃` of `S_{2,1}`. -/
def s21Triples (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ (A ×ˢ A)).filter (fun t ↦ t.1 < t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1)

@[simp]
lemma mem_s21Triples {A : Finset ℕ} {a₁ a₂ a₃ : ℕ} :
    (a₁, a₂, a₃) ∈ s21Triples A ↔
      a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₁ < a₂ ∧ a₃ ≠ a₁ ∧ a₃ ≠ a₂ := by
  simp [s21Triples, and_assoc]

/-- The map `(a₁, a₂, a₃) ↦ (a₁ : ℤ) + a₂ - a₃` is injective on `s21Triples A` for any
$B_3$ set `A`. -/
lemma IsBSet.s21_injective {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (ha : (a₁, a₂, a₃) ∈ s21Triples A) (hb : (b₁, b₂, b₃) ∈ s21Triples A)
    (heq : (a₁ : ℤ) + a₂ - a₃ = (b₁ : ℤ) + b₂ - b₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  rw [mem_s21Triples] at ha hb
  rcases ha with ⟨ha₁, ha₂, ha₃, ha12, ha31, ha32⟩
  rcases hb with ⟨hb₁, hb₂, hb₃, hb12, hb31, hb32⟩
  have hsum : a₁ + a₂ + b₃ = b₁ + b₂ + a₃ := by omega
  have hm := hA.eq_of_sum_three_eq ha₁ ha₂ hb₃ hb₁ hb₂ ha₃ hsum
  have ha₃_mem : a₃ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
  have hb₁_mem : b₁ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
  have hb₂_mem : b₂ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
  have ha₁_mem : a₁ ∈ ({b₁, b₂, a₃} : Multiset ℕ) := by rw [← hm]; simp
  have ha₂_mem : a₂ ∈ ({b₁, b₂, a₃} : Multiset ℕ) := by rw [← hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₃_mem hb₁_mem hb₂_mem ha₁_mem ha₂_mem
  rcases ha₃_mem with rfl | rfl | h_a3_b3
  · exact (ha31 rfl).elim
  · exact (ha32 rfl).elim
  · subst h_a3_b3
    rcases ha₁_mem with rfl | rfl | rfl
    · rcases ha₂_mem with rfl | rfl | rfl <;> omega
    · omega
    · exact (ha31 rfl).elim

lemma IsBSet.s21_not_mem {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ b : ℕ} (ha : (a₁, a₂, a₃) ∈ s21Triples A) (hb : b ∈ A) :
    (a₁ : ℤ) + a₂ - a₃ ≠ b := by
  intro heq
  rw [mem_s21Triples] at ha
  rcases ha with ⟨ha₁, ha₂, ha₃, ha12, ha31, ha32⟩
  have hB2 := hA.b2_of_b3
  have hsum : a₁ + a₂ = a₃ + b := by omega
  have hm : ({a₁, a₂} : Multiset ℕ) = {a₃, b} := by
    apply hB2
    · simp
    · simp
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · simp [hsum]
  have ha₃_mem : a₃ ∈ ({a₁, a₂} : Multiset ℕ) := by rw [hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₃_mem
  rcases ha₃_mem with rfl | rfl
  · exact ha31 rfl
  · exact ha32 rfl

lemma card_s21Triples (A : Finset ℕ) :
    (s21Triples A).card = 3 * A.card.choose 3 := by
  have hbij : (s21Triples A).card = ((orderedTriples A) ×ˢ (Iio 3)).card := by
    symm
    apply Finset.card_bij (fun p _ ↦
      if p.2 = 0 then (p.1.1, p.1.2.1, p.1.2.2)
      else if p.2 = 1 then (p.1.1, p.1.2.2, p.1.2.1)
      else (p.1.2.1, p.1.2.2, p.1.1))
    · intro ⟨⟨a₁, a₂, a₃⟩, i⟩ hp
      rw [Finset.mem_product, mem_orderedTriples, Finset.mem_Iio] at hp
      rcases hp with ⟨⟨ha₁, ha₂, ha₃, h12, h23⟩, hi⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [mem_s21Triples, ha₁, ha₂, ha₃] <;> omega
    · intro ⟨⟨a₁, a₂, a₃⟩, i⟩ hp ⟨⟨b₁, b₂, b₃⟩, j⟩ hq heq
      rw [Finset.mem_product, mem_orderedTriples, Finset.mem_Iio] at hp hq
      rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha12, ha23⟩, hi⟩
      rcases hq with ⟨⟨hb₁, hb₂, hb₃, hb12, hb23⟩, hj⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        simp only [ Prod.mk.injEq, ↓reduceIte, Nat.reduceEqDiff] at heq <;>
        ext <;> simp <;> omega
    · intro ⟨x, y, z⟩ ht
      rw [mem_s21Triples] at ht
      rcases ht with ⟨hx, hy, hz, hxy, hzx, hzy⟩
      rcases lt_trichotomy z x with hzx' | rfl | hxz'
      · refine ⟨⟨(z, x, y), 2⟩, ?_, by simp⟩
        rw [Finset.mem_product, mem_orderedTriples, Finset.mem_Iio]
        exact ⟨⟨hz, hx, hy, hzx', hxy⟩, by omega⟩
      · exact (hzx rfl).elim
      · rcases lt_trichotomy z y with hzy' | rfl | hyz'
        · refine ⟨⟨(x, z, y), 1⟩, ?_, by simp⟩
          rw [Finset.mem_product, mem_orderedTriples, Finset.mem_Iio]
          exact ⟨⟨hx, hz, hy, hxz', hzy'⟩, by omega⟩
        · exact (hzy rfl).elim
        · refine ⟨⟨(x, y, z), 0⟩, ?_, by simp⟩
          rw [Finset.mem_product, mem_orderedTriples, Finset.mem_Iio]
          exact ⟨⟨hx, hy, hz, hxy, hyz'⟩, by omega⟩
  rw [hbij, Finset.card_product, card_orderedTriples, Nat.card_Iio, mul_comm]

/-- Maximum cardinality of a $B_r$ set in `Icc 1 N` (definitionally equal to `Erdos241.f N r`). -/
noncomputable def maxBSetCard (N r : ℕ) : ℕ :=
  open scoped Classical in
  ((Icc 1 N).powerset.filter (IsBSet r)).sup card

lemma le_maxBSetCard {N r : ℕ} {A : Finset ℕ} (hAN : A ⊆ Icc 1 N) (hA : IsBSet r A) :
    A.card ≤ maxBSetCard N r := by
  classical
  unfold maxBSetCard
  apply Finset.le_sup (f := card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hAN, hA⟩

lemma maxBSetCard_mono {N₁ N₂ r : ℕ} (h : N₁ ≤ N₂) :
    maxBSetCard N₁ r ≤ maxBSetCard N₂ r := by
  classical
  unfold maxBSetCard
  apply Finset.sup_mono
  intro A hA
  rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  exact ⟨hA.1.trans (Finset.Icc_subset_Icc_right h), hA.2⟩

theorem bose_chowla_le_maxBSetCard {p N : ℕ} (hp : p.Prime) (hN : p ^ 3 - 1 ≤ N) :
    p ≤ maxBSetCard N 3 := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_bose_chowla_B3 p hp
  rw [Finset.mem_powerset] at hAN
  have hle := le_maxBSetCard (hAN.trans (Finset.Icc_subset_Icc_right hN)) hA
  omega

lemma isBSet_empty {r : ℕ} (hr : 0 < r) : IsBSet r ∅ := by
  intro m₁ m₂ hm₁ _ h₁ _ _
  have hne : m₁ ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hm₁
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  exact (Finset.notMem_empty x (h₁ x hx)).elim

lemma exists_eq_maxBSetCard (N : ℕ) {r : ℕ} (hr : 0 < r) :
    ∃ A ⊆ Icc 1 N, IsBSet r A ∧ A.card = maxBSetCard N r := by
  classical
  let candidates := (Icc 1 N).powerset.filter (IsBSet r)
  have hne : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, isBSet_empty hr⟩
  obtain ⟨A, hA, hsup⟩ := Finset.exists_mem_eq_sup candidates hne card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, hsup.symm⟩

theorem choose_three_add_maxBSetCard_le (N : ℕ) :
    (maxBSetCard N 3).choose 3 + maxBSetCard N 3 ≤ N := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_eq_maxBSetCard N (by decide : 0 < 3)
  rw [← hcard]
  exact hA.choose_three_add_card_le hAN

/-- For any $B_3$ set `A` and `x > 0` not of the form `v - u` with `u, v ∈ A`,
if `a₁ < a₂`, `a₃ < a₄`, `b₁ < b₂`, `b₃ < b₄` in `A` satisfy
`a₁ + a₂ = a₃ + a₄ + x` and `b₁ + b₂ = b₃ + b₄ + x`, then:
1. `{a₁, a₂}` and `{a₃, a₄}` are disjoint, and
2. if `{a₁, a₂}` and `{b₁, b₂}` share an element (or `{a₃, a₄}` and `{b₃, b₄}` share an element),
   then `(a₁, a₂, a₃, a₄) = (b₁, b₂, b₃, b₄)`. -/
lemma IsBSet.pair_diff_eq_of_share_pos {A : Finset ℕ} (hA : IsBSet 3 A)
    {x : ℕ} (hx_pos : 0 < x) (hx_diff : ∀ u ∈ A, ∀ v ∈ A, v ≠ u + x)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (hb₃ : b₃ ∈ A) (hb₄ : b₄ ∈ A)
    (ha12 : a₁ < a₂) (ha34 : a₃ < a₄) (hb12 : b₁ < b₂) (hb34 : b₃ < b₄)
    (ha_eq : a₁ + a₂ = a₃ + a₄ + x) (hb_eq : b₁ + b₂ = b₃ + b₄ + x)
    (hshare : a₁ = b₁ ∨ a₁ = b₂ ∨ a₂ = b₁ ∨ a₂ = b₂) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  have ⟨hb13, hb14, hb23, hb24⟩ : b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
    · exact hx_diff b₄ hb₄ b₂ hb₂ (by omega)
    · exact hx_diff b₃ hb₃ b₂ hb₂ (by omega)
    · exact hx_diff b₄ hb₄ b₁ hb₁ (by omega)
    · exact hx_diff b₃ hb₃ b₁ hb₁ (by omega)
  rcases hshare with h | h | h | h
  · have hsum : a₂ + b₃ + b₄ = b₂ + a₃ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq ha₂ hb₃ hb₄ hb₂ ha₃ ha₄ hsum
    have hb₂_mem : b₂ ∈ ({a₂, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    have ha₃_mem : a₃ ∈ ({a₂, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    have ha₄_mem : a₄ ∈ ({a₂, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₂_mem ha₃_mem ha₄_mem
    rcases hb₂_mem with rfl | rfl | rfl
    · rcases ha₃_mem with rfl | rfl | rfl <;> rcases ha₄_mem with rfl | rfl | rfl <;> omega
    · exact (hb23 rfl).elim
    · exact (hb24 rfl).elim
  · have hsum : a₂ + b₃ + b₄ = b₁ + a₃ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq ha₂ hb₃ hb₄ hb₁ ha₃ ha₄ hsum
    have hb₁_mem : b₁ ∈ ({a₂, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₁_mem
    rcases hb₁_mem with rfl | rfl | rfl
    · omega
    · exact (hb13 rfl).elim
    · exact (hb14 rfl).elim
  · have hsum : a₁ + b₃ + b₄ = b₂ + a₃ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq ha₁ hb₃ hb₄ hb₂ ha₃ ha₄ hsum
    have hb₂_mem : b₂ ∈ ({a₁, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₂_mem
    rcases hb₂_mem with rfl | rfl | rfl
    · omega
    · exact (hb23 rfl).elim
    · exact (hb24 rfl).elim
  · have hsum : a₁ + b₃ + b₄ = b₁ + a₃ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq ha₁ hb₃ hb₄ hb₁ ha₃ ha₄ hsum
    have hb₁_mem : b₁ ∈ ({a₁, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    have ha₃_mem : a₃ ∈ ({a₁, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    have ha₄_mem : a₄ ∈ ({a₁, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₁_mem ha₃_mem ha₄_mem
    rcases hb₁_mem with rfl | rfl | rfl
    · rcases ha₃_mem with rfl | rfl | rfl <;> rcases ha₄_mem with rfl | rfl | rfl <;> omega
    · exact (hb13 rfl).elim
    · exact (hb14 rfl).elim

/-- For any strictly ordered quadruple `a₁ < a₂ < a₃ < a₄` in a $B_3$ set `A`,
neither `(a₂ - a₁) + (a₄ - a₃)` nor `|(a₄ - a₃) - (a₂ - a₁)|` ever belongs to `D⁺(A)`. -/
lemma IsBSet.delta1_not_mem_diff {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ a₄ u v : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (hu : u ∈ A) (hv : v ∈ A)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄) :
    (a₂ - a₁) + (a₄ - a₃) + u ≠ v := by
  intro heq
  have hsum : a₂ + a₄ + u = a₁ + a₃ + v := by omega
  have hm := hA.eq_of_sum_three_eq ha₂ ha₄ hu ha₁ ha₃ hv hsum
  have ha₄_mem : a₄ ∈ ({a₁, a₃, v} : Multiset ℕ) := by rw [← hm]; simp
  have ha₂_mem : a₂ ∈ ({a₁, a₃, v} : Multiset ℕ) := by rw [← hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₄_mem ha₂_mem
  rcases ha₄_mem with rfl | rfl | rfl <;> rcases ha₂_mem with rfl | rfl | rfl <;> omega

lemma IsBSet.delta0_not_mem_diff {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ a₄ u v : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (hu : u ∈ A) (hv : v ∈ A)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄) :
    (a₄ : ℤ) - a₃ - (a₂ - a₁) ≠ (v : ℤ) - u := by
  intro heq
  have hsum : a₁ + a₄ + u = a₂ + a₃ + v := by omega
  have hm := hA.eq_of_sum_three_eq ha₁ ha₄ hu ha₂ ha₃ hv hsum
  have ha₁_mem : a₁ ∈ ({a₂, a₃, v} : Multiset ℕ) := by rw [← hm]; simp
  have ha₄_mem : a₄ ∈ ({a₂, a₃, v} : Multiset ℕ) := by rw [← hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem ha₄_mem
  rcases ha₁_mem with rfl | rfl | rfl <;> rcases ha₄_mem with rfl | rfl | rfl <;> omega

/-- The finset of quadruples `(a₁, a₂, a₃, a₄)` in `A` with `a₁ < a₂`, `a₃ < a₄`, and
`(a₁ + a₂) - (a₃ + a₄) = x`. -/
def pairDiffSet (A : Finset ℕ) (x : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (A ×ˢ (A ×ˢ (A ×ˢ A))).filter (fun q ↦
    q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.1 + q.2.1 = q.2.2.1 + q.2.2.2 + x)

@[simp]
lemma mem_pairDiffSet {A : Finset ℕ} {x a₁ a₂ a₃ a₄ : ℕ} :
    (a₁, a₂, a₃, a₄) ∈ pairDiffSet A x ↔
      a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₄ ∈ A ∧
      a₁ < a₂ ∧ a₃ < a₄ ∧ a₁ + a₂ = a₃ + a₄ + x := by
  simp [pairDiffSet, and_assoc]

/-- For every `x > 0` not in `D⁺(A)`, all positive pairs `{a₁, a₂}` of solutions in `pairDiffSet A x`
are pairwise disjoint subsets of `A`, so `2 * (pairDiffSet A x).card ≤ A.card`. -/
theorem IsBSet.two_mul_card_pairDiffSet_le {A : Finset ℕ} (hA : IsBSet 3 A)
    {x : ℕ} (hx_pos : 0 < x) (hx_diff : ∀ u ∈ A, ∀ v ∈ A, v ≠ u + x) :
    2 * (pairDiffSet A x).card ≤ A.card := by
  have hle : ((pairDiffSet A x) ×ˢ (Iio 2)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun p ↦ if p.2 = 0 then p.1.1 else p.1.2.1)
    · intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp
      rw [Finset.mem_coe, Finset.mem_product, mem_pairDiffSet, Finset.mem_Iio] at hp
      rcases hp with ⟨⟨ha₁, ha₂, _⟩, _⟩
      rw [Finset.mem_coe]
      dsimp only
      split_ifs <;> assumption
    · intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp ⟨⟨b₁, b₂, b₃, b₄⟩, j⟩ hq heq
      rw [Finset.mem_coe, Finset.mem_product, mem_pairDiffSet, Finset.mem_Iio] at hp hq
      rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, ha12, ha34, ha_eq⟩, hi⟩
      rcases hq with ⟨⟨hb₁, hb₂, hb₃, hb₄, hb12, hb34, hb_eq⟩, hj⟩
      dsimp only at heq
      have hshare : a₁ = b₁ ∨ a₁ = b₂ ∨ a₂ = b₁ ∨ a₂ = b₂ := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
          simp only [↓reduceIte, Nat.one_ne_zero] at heq <;> omega
      have h := hA.pair_diff_eq_of_share_pos hx_pos hx_diff
        ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄ ha12 ha34 hb12 hb34 ha_eq hb_eq hshare
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      have hij : i = j := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
          simp only [↓reduceIte, Nat.one_ne_zero] at heq <;> omega
      ext <;> simp [hij]
  rw [Finset.card_product, Nat.card_Iio, mul_comm] at hle
  exact hle

lemma IsBSet.pair_diff_eq_of_share_neg {A : Finset ℕ} (hA : IsBSet 3 A)
    {x : ℕ} (hx_pos : 0 < x) (hx_diff : ∀ u ∈ A, ∀ v ∈ A, v ≠ u + x)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (hb₃ : b₃ ∈ A) (hb₄ : b₄ ∈ A)
    (ha12 : a₁ < a₂) (ha34 : a₃ < a₄) (hb12 : b₁ < b₂) (hb34 : b₃ < b₄)
    (ha_eq : a₁ + a₂ = a₃ + a₄ + x) (hb_eq : b₁ + b₂ = b₃ + b₄ + x)
    (hshare : a₃ = b₃ ∨ a₃ = b₄ ∨ a₄ = b₃ ∨ a₄ = b₄) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  have ⟨ha13, ha14, ha23, ha24⟩ : a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
    · exact hx_diff a₄ ha₄ a₂ ha₂ (by omega)
    · exact hx_diff a₃ ha₃ a₂ ha₂ (by omega)
    · exact hx_diff a₄ ha₄ a₁ ha₁ (by omega)
    · exact hx_diff a₃ ha₃ a₁ ha₁ (by omega)
  rcases hshare with h | h | h | h
  · have hsum : a₁ + a₂ + b₄ = b₁ + b₂ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq ha₁ ha₂ hb₄ hb₁ hb₂ ha₄ hsum
    have ha₄_mem : a₄ ∈ ({a₁, a₂, b₄} : Multiset ℕ) := by rw [hm]; simp
    have hb₁_mem : b₁ ∈ ({a₁, a₂, b₄} : Multiset ℕ) := by rw [hm]; simp
    have hb₂_mem : b₂ ∈ ({a₁, a₂, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₄_mem hb₁_mem hb₂_mem
    rcases ha₄_mem with rfl | rfl | rfl
    · exact (ha14 rfl).elim
    · exact (ha24 rfl).elim
    · rcases hb₁_mem with rfl | rfl | rfl <;> rcases hb₂_mem with rfl | rfl | rfl <;> omega
  · have hsum : a₁ + a₂ + b₃ = b₁ + b₂ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq ha₁ ha₂ hb₃ hb₁ hb₂ ha₄ hsum
    have ha₄_mem : a₄ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₄_mem
    rcases ha₄_mem with rfl | rfl | rfl
    · exact (ha14 rfl).elim
    · exact (ha24 rfl).elim
    · omega
  · have hsum : a₁ + a₂ + b₄ = b₁ + b₂ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₁ ha₂ hb₄ hb₁ hb₂ ha₃ hsum
    have ha₃_mem : a₃ ∈ ({a₁, a₂, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₃_mem
    rcases ha₃_mem with rfl | rfl | rfl
    · exact (ha13 rfl).elim
    · exact (ha23 rfl).elim
    · omega
  · have hsum : a₁ + a₂ + b₃ = b₁ + b₂ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₁ ha₂ hb₃ hb₁ hb₂ ha₃ hsum
    have ha₃_mem : a₃ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    have hb₁_mem : b₁ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    have hb₂_mem : b₂ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₃_mem hb₁_mem hb₂_mem
    rcases ha₃_mem with rfl | rfl | rfl
    · exact (ha13 rfl).elim
    · exact (ha23 rfl).elim
    · rcases hb₁_mem with rfl | rfl | rfl <;> rcases hb₂_mem with rfl | rfl | rfl <;> omega

/-- For disjoint subsets `A₁, A₂ ⊆ A` and any `x : ℤ`, the finset of quadruples
`(a₁, a₂, a₃, a₄)` with `a₁ < a₂` in `A₂`, `a₃ < a₄` in `A₁`, and
`(a₁ : ℤ) + a₂ - (a₃ + a₄) = x`. -/
def pairDiffCross (A₁ A₂ : Finset ℕ) (x : ℤ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (A₂ ×ˢ (A₂ ×ˢ (A₁ ×ˢ A₁))).filter (fun q ↦
    q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ (q.1 : ℤ) + q.2.1 - (q.2.2.1 + q.2.2.2) = x)

@[simp]
lemma mem_pairDiffCross {A₁ A₂ : Finset ℕ} {x : ℤ} {a₁ a₂ a₃ a₄ : ℕ} :
    (a₁, a₂, a₃, a₄) ∈ pairDiffCross A₁ A₂ x ↔
      a₁ ∈ A₂ ∧ a₂ ∈ A₂ ∧ a₃ ∈ A₁ ∧ a₄ ∈ A₁ ∧
      a₁ < a₂ ∧ a₃ < a₄ ∧ (a₁ : ℤ) + a₂ - (a₃ + a₄) = x := by
  simp [pairDiffCross, and_assoc]

lemma IsBSet.pair_diff_cross_eq_of_share {A A₁ A₂ : Finset ℕ} (hA : IsBSet 3 A)
    (hA₁ : A₁ ⊆ A) (hA₂ : A₂ ⊆ A) (hdisj : Disjoint A₁ A₂)
    {x : ℤ} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ}
    (ha : (a₁, a₂, a₃, a₄) ∈ pairDiffCross A₁ A₂ x)
    (hb : (b₁, b₂, b₃, b₄) ∈ pairDiffCross A₁ A₂ x)
    (hshare : (a₁ = b₁ ∨ a₁ = b₂ ∨ a₂ = b₁ ∨ a₂ = b₂) ∨
              (a₃ = b₃ ∨ a₃ = b₄ ∨ a₄ = b₃ ∨ a₄ = b₄)) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  rw [mem_pairDiffCross] at ha hb
  rcases ha with ⟨ha₁, ha₂, ha₃, ha₄, ha12, ha34, ha_eq⟩
  rcases hb with ⟨hb₁, hb₂, hb₃, hb₄, hb12, hb34, hb_eq⟩
  have hne : ∀ u ∈ A₁, ∀ v ∈ A₂, u ≠ v := fun u hu v hv huv ↦
    Finset.disjoint_left.mp hdisj hu (huv ▸ hv)
  rcases hshare with (h | h | h | h) | (h | h | h | h)
  · have hsum : a₂ + b₃ + b₄ = b₂ + a₃ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq (hA₂ ha₂) (hA₁ hb₃) (hA₁ hb₄) (hA₂ hb₂) (hA₁ ha₃) (hA₁ ha₄) hsum
    have hb₂_mem : b₂ ∈ ({a₂, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    have ha₃_mem : a₃ ∈ ({a₂, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    have ha₄_mem : a₄ ∈ ({a₂, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₂_mem ha₃_mem ha₄_mem
    rcases hb₂_mem with rfl | rfl | rfl
    · rcases ha₃_mem with rfl | rfl | rfl <;> rcases ha₄_mem with rfl | rfl | rfl <;> omega
    · exact (hne _ hb₃ _ hb₂ rfl.symm).elim
    · exact (hne _ hb₄ _ hb₂ rfl.symm).elim
  · have hsum : a₂ + b₃ + b₄ = b₁ + a₃ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq (hA₂ ha₂) (hA₁ hb₃) (hA₁ hb₄) (hA₂ hb₁) (hA₁ ha₃) (hA₁ ha₄) hsum
    have hb₁_mem : b₁ ∈ ({a₂, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₁_mem
    rcases hb₁_mem with rfl | rfl | rfl
    · omega
    · exact (hne _ hb₃ _ hb₁ rfl.symm).elim
    · exact (hne _ hb₄ _ hb₁ rfl.symm).elim
  · have hsum : a₁ + b₃ + b₄ = b₂ + a₃ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq (hA₂ ha₁) (hA₁ hb₃) (hA₁ hb₄) (hA₂ hb₂) (hA₁ ha₃) (hA₁ ha₄) hsum
    have hb₂_mem : b₂ ∈ ({a₁, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₂_mem
    rcases hb₂_mem with rfl | rfl | rfl
    · omega
    · exact (hne _ hb₃ _ hb₂ rfl.symm).elim
    · exact (hne _ hb₄ _ hb₂ rfl.symm).elim
  · have hsum : a₁ + b₃ + b₄ = b₁ + a₃ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq (hA₂ ha₁) (hA₁ hb₃) (hA₁ hb₄) (hA₂ hb₁) (hA₁ ha₃) (hA₁ ha₄) hsum
    have hb₁_mem : b₁ ∈ ({a₁, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    have ha₃_mem : a₃ ∈ ({a₁, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    have ha₄_mem : a₄ ∈ ({a₁, b₃, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₁_mem ha₃_mem ha₄_mem
    rcases hb₁_mem with rfl | rfl | rfl
    · rcases ha₃_mem with rfl | rfl | rfl <;> rcases ha₄_mem with rfl | rfl | rfl <;> omega
    · exact (hne _ hb₃ _ hb₁ rfl.symm).elim
    · exact (hne _ hb₄ _ hb₁ rfl.symm).elim
  · have hsum : a₁ + a₂ + b₄ = b₁ + b₂ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq (hA₂ ha₁) (hA₂ ha₂) (hA₁ hb₄) (hA₂ hb₁) (hA₂ hb₂) (hA₁ ha₄) hsum
    have ha₄_mem : a₄ ∈ ({a₁, a₂, b₄} : Multiset ℕ) := by rw [hm]; simp
    have hb₁_mem : b₁ ∈ ({a₁, a₂, b₄} : Multiset ℕ) := by rw [hm]; simp
    have hb₂_mem : b₂ ∈ ({a₁, a₂, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₄_mem hb₁_mem hb₂_mem
    rcases ha₄_mem with rfl | rfl | rfl
    · exact (hne _ ha₄ _ ha₁ rfl).elim
    · exact (hne _ ha₄ _ ha₂ rfl).elim
    · rcases hb₁_mem with rfl | rfl | rfl <;> rcases hb₂_mem with rfl | rfl | rfl <;> omega
  · have hsum : a₁ + a₂ + b₃ = b₁ + b₂ + a₄ := by omega
    have hm := hA.eq_of_sum_three_eq (hA₂ ha₁) (hA₂ ha₂) (hA₁ hb₃) (hA₂ hb₁) (hA₂ hb₂) (hA₁ ha₄) hsum
    have ha₄_mem : a₄ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₄_mem
    rcases ha₄_mem with rfl | rfl | rfl
    · exact (hne _ ha₄ _ ha₁ rfl).elim
    · exact (hne _ ha₄ _ ha₂ rfl).elim
    · omega
  · have hsum : a₁ + a₂ + b₄ = b₁ + b₂ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq (hA₂ ha₁) (hA₂ ha₂) (hA₁ hb₄) (hA₂ hb₁) (hA₂ hb₂) (hA₁ ha₃) hsum
    have ha₃_mem : a₃ ∈ ({a₁, a₂, b₄} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₃_mem
    rcases ha₃_mem with rfl | rfl | rfl
    · exact (hne _ ha₃ _ ha₁ rfl).elim
    · exact (hne _ ha₃ _ ha₂ rfl).elim
    · omega
  · have hsum : a₁ + a₂ + b₃ = b₁ + b₂ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq (hA₂ ha₁) (hA₂ ha₂) (hA₁ hb₃) (hA₂ hb₁) (hA₂ hb₂) (hA₁ ha₃) hsum
    have ha₃_mem : a₃ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    have hb₁_mem : b₁ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    have hb₂_mem : b₂ ∈ ({a₁, a₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₃_mem hb₁_mem hb₂_mem
    rcases ha₃_mem with rfl | rfl | rfl
    · exact (hne _ ha₃ _ ha₁ rfl).elim
    · exact (hne _ ha₃ _ ha₂ rfl).elim
    · rcases hb₁_mem with rfl | rfl | rfl <;> rcases hb₂_mem with rfl | rfl | rfl <;> omega

/-- For any partition of subsets `A₁, A₂ ⊆ A` with `Disjoint A₁ A₂` and ANY `x : ℤ` (with zero
diagonal exceptions), `4 * (pairDiffCross A₁ A₂ x).card ≤ A.card`. -/
theorem IsBSet.four_mul_card_pairDiffCross_le {A A₁ A₂ : Finset ℕ} (hA : IsBSet 3 A)
    (hA₁ : A₁ ⊆ A) (hA₂ : A₂ ⊆ A) (hdisj : Disjoint A₁ A₂) (x : ℤ) :
    4 * (pairDiffCross A₁ A₂ x).card ≤ A.card := by
  have hle : ((pairDiffCross A₁ A₂ x) ×ˢ (Iio 4)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun p ↦
      if p.2 = 0 then p.1.1
      else if p.2 = 1 then p.1.2.1
      else if p.2 = 2 then p.1.2.2.1
      else p.1.2.2.2)
    · intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp
      rw [Finset.mem_coe, Finset.mem_product, mem_pairDiffCross, Finset.mem_Iio] at hp
      rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, _⟩, _⟩
      rw [Finset.mem_coe]
      dsimp only
      split_ifs
      · exact hA₂ ha₁
      · exact hA₂ ha₂
      · exact hA₁ ha₃
      · exact hA₁ ha₄
    · intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp ⟨⟨b₁, b₂, b₃, b₄⟩, j⟩ hq heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Iio] at hp hq
      rcases hp with ⟨ha, hi⟩
      rcases hq with ⟨hb, hj⟩
      rcases mem_pairDiffCross.mp ha with ⟨ha₁, ha₂, ha₃, ha₄, ha12, ha34, ha_eq⟩
      rcases mem_pairDiffCross.mp hb with ⟨hb₁, hb₂, hb₃, hb₄, hb12, hb34, hb_eq⟩
      have hne : ∀ u ∈ A₁, ∀ v ∈ A₂, u ≠ v := fun u hu v hv huv ↦
        Finset.disjoint_left.mp hdisj hu (huv ▸ hv)
      dsimp only at heq
      have hshare : (a₁ = b₁ ∨ a₁ = b₂ ∨ a₂ = b₁ ∨ a₂ = b₂) ∨
                    (a₃ = b₃ ∨ a₃ = b₄ ∨ a₄ = b₃ ∨ a₄ = b₄) := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
          simp only [↓reduceIte, Nat.reduceEqDiff] at heq
        · left; left; exact heq
        · left; right; left; exact heq
        · exact (hne _ hb₃ _ ha₁ heq.symm).elim
        · exact (hne _ hb₄ _ ha₁ heq.symm).elim
        · left; right; right; left; exact heq
        · left; right; right; right; exact heq
        · exact (hne _ hb₃ _ ha₂ heq.symm).elim
        · exact (hne _ hb₄ _ ha₂ heq.symm).elim
        · exact (hne _ ha₃ _ hb₁ heq).elim
        · exact (hne _ ha₃ _ hb₂ heq).elim
        · right; left; exact heq
        · right; right; left; exact heq
        · exact (hne _ ha₄ _ hb₁ heq).elim
        · exact (hne _ ha₄ _ hb₂ heq).elim
        · right; right; right; left; exact heq
        · right; right; right; right; exact heq
      have h := hA.pair_diff_cross_eq_of_share hA₁ hA₂ hdisj ha hb hshare
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      have hij : i = j := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
          simp only [↓reduceIte, Nat.reduceEqDiff] at heq
        · rfl
        · omega
        · exact (hne _ ha₃ _ ha₁ heq.symm).elim
        · exact (hne _ ha₄ _ ha₁ heq.symm).elim
        · omega
        · rfl
        · exact (hne _ ha₃ _ ha₂ heq.symm).elim
        · exact (hne _ ha₄ _ ha₂ heq.symm).elim
        · exact (hne _ ha₃ _ ha₁ heq).elim
        · exact (hne _ ha₃ _ ha₂ heq).elim
        · rfl
        · omega
        · exact (hne _ ha₄ _ ha₁ heq).elim
        · exact (hne _ ha₄ _ ha₂ heq).elim
        · omega
        · rfl
      ext <;> simp [hij]
  rw [Finset.card_product, Nat.card_Iio, mul_comm] at hle
  exact hle

/-- For any two strictly ordered quadruples `a₁ < a₂ < a₃ < a₄` and `b₁ < b₂ < b₃ < b₄`
in a $B_3$ set `A` with `(a₄ - a₃) - (a₂ - a₁) = (b₄ - b₃) - (b₂ - b₁)`, if they share
any coordinate (`aᵢ = bᵢ` for some `i ∈ {1, 2, 3, 4}`), then the two quadruples are equal. -/
theorem IsBSet.delta0_eq_of_share_coord {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (hb₃ : b₃ ∈ A) (hb₄ : b₄ ∈ A)
    (ha12 : a₁ < a₂) (ha23 : a₂ < a₃) (ha34 : a₃ < a₄)
    (hb12 : b₁ < b₂) (hb23 : b₂ < b₃) (hb34 : b₃ < b₄)
    (heq : (a₄ : ℤ) - a₃ - (a₂ - a₁) = (b₄ : ℤ) - b₃ - (b₂ - b₁))
    (hshare : a₁ = b₁ ∨ a₂ = b₂ ∨ a₃ = b₃ ∨ a₄ = b₄) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  rcases hshare with rfl | rfl | rfl | rfl
  · have hsum : a₄ + b₂ + b₃ = b₄ + a₂ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₄ hb₂ hb₃ hb₄ ha₂ ha₃ hsum
    have ha₄_mem : a₄ ∈ ({b₄, a₂, a₃} : Multiset ℕ) := by rw [← hm]; simp
    have hb₄_mem : b₄ ∈ ({a₄, b₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    have ha₂_mem : a₂ ∈ ({a₄, b₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    have ha₃_mem : a₃ ∈ ({a₄, b₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₄_mem hb₄_mem ha₂_mem ha₃_mem
    rcases ha₄_mem with h1 | h1 | h1 <;> rcases hb₄_mem with h2 | h2 | h2 <;>
      rcases ha₂_mem with h3 | h3 | h3 <;> rcases ha₃_mem with h4 | h4 | h4 <;> omega
  · have hsum : a₁ + a₄ + b₃ = b₁ + b₄ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₁ ha₄ hb₃ hb₁ hb₄ ha₃ hsum
    have ha₁_mem : a₁ ∈ ({b₁, b₄, a₃} : Multiset ℕ) := by rw [← hm]; simp
    have ha₄_mem : a₄ ∈ ({b₁, b₄, a₃} : Multiset ℕ) := by rw [← hm]; simp
    have hb₄_mem : b₄ ∈ ({a₁, a₄, b₃} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem ha₄_mem hb₄_mem
    rcases ha₁_mem with h1 | h1 | h1 <;> rcases ha₄_mem with h2 | h2 | h2 <;>
      rcases hb₄_mem with h3 | h3 | h3 <;> omega
  · have hsum : a₁ + a₄ + b₂ = b₁ + b₄ + a₂ := by omega
    have hm := hA.eq_of_sum_three_eq ha₁ ha₄ hb₂ hb₁ hb₄ ha₂ hsum
    have ha₄_mem : a₄ ∈ ({b₁, b₄, a₂} : Multiset ℕ) := by rw [← hm]; simp
    have ha₁_mem : a₁ ∈ ({b₁, b₄, a₂} : Multiset ℕ) := by rw [← hm]; simp
    have hb₁_mem : b₁ ∈ ({a₁, a₄, b₂} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₄_mem ha₁_mem hb₁_mem
    rcases ha₄_mem with h1 | h1 | h1 <;> rcases ha₁_mem with h2 | h2 | h2 <;>
      rcases hb₁_mem with h3 | h3 | h3 <;> omega
  · have hsum : a₁ + b₂ + b₃ = b₁ + a₂ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₁ hb₂ hb₃ hb₁ ha₂ ha₃ hsum
    have ha₁_mem : a₁ ∈ ({b₁, a₂, a₃} : Multiset ℕ) := by rw [← hm]; simp
    have hb₁_mem : b₁ ∈ ({a₁, b₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    have ha₂_mem : a₂ ∈ ({a₁, b₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    have ha₃_mem : a₃ ∈ ({a₁, b₂, b₃} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem hb₁_mem ha₂_mem ha₃_mem
    rcases ha₁_mem with h1 | h1 | h1 <;> rcases hb₁_mem with h2 | h2 | h2 <;>
      rcases ha₂_mem with h3 | h3 | h3 <;> rcases ha₃_mem with h4 | h4 | h4 <;> omega

/-- For any two strictly ordered quadruples `a₁ < a₂ < a₃ < a₄` and `b₁ < b₂ < b₃ < b₄`
in a $B_3$ set `A` with `(a₂ - a₁) + (a₄ - a₃) = (b₂ - b₁) + (b₄ - b₃)`, if they share
any coordinate (`aᵢ = bᵢ` for some `i ∈ {1, 2, 3, 4}`), then the two quadruples are equal. -/
theorem IsBSet.delta1_eq_of_share_coord {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (hb₃ : b₃ ∈ A) (hb₄ : b₄ ∈ A)
    (ha12 : a₁ < a₂) (ha23 : a₂ < a₃) (ha34 : a₃ < a₄)
    (hb12 : b₁ < b₂) (hb23 : b₂ < b₃) (hb34 : b₃ < b₄)
    (heq : (a₂ - a₁) + (a₄ - a₃) = (b₂ - b₁) + (b₄ - b₃))
    (hshare : a₁ = b₁ ∨ a₂ = b₂ ∨ a₃ = b₃ ∨ a₄ = b₄) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  rcases hshare with rfl | rfl | rfl | rfl
  · have hsum : a₂ + a₄ + b₃ = b₂ + b₄ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₂ ha₄ hb₃ hb₂ hb₄ ha₃ hsum
    have ha₂_mem : a₂ ∈ ({b₂, b₄, a₃} : Multiset ℕ) := by rw [← hm]; simp
    have hb₂_mem : b₂ ∈ ({a₂, a₄, b₃} : Multiset ℕ) := by rw [hm]; simp
    have ha₃_mem : a₃ ∈ ({a₂, a₄, b₃} : Multiset ℕ) := by rw [hm]; simp
    have ha₄_mem : a₄ ∈ ({b₂, b₄, a₃} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₂_mem hb₂_mem ha₃_mem ha₄_mem
    rcases ha₂_mem with h1 | h1 | h1 <;> rcases hb₂_mem with h2 | h2 | h2 <;>
      rcases ha₃_mem with h3 | h3 | h3 <;> rcases ha₄_mem with h4 | h4 | h4 <;> omega
  · have hsum : a₄ + b₁ + b₃ = b₄ + a₁ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₄ hb₁ hb₃ hb₄ ha₁ ha₃ hsum
    have hb₁_mem : b₁ ∈ ({b₄, a₁, a₃} : Multiset ℕ) := by rw [← hm]; simp
    have ha₄_mem : a₄ ∈ ({b₄, a₁, a₃} : Multiset ℕ) := by rw [← hm]; simp
    have hb₄_mem : b₄ ∈ ({a₄, b₁, b₃} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₁_mem ha₄_mem hb₄_mem
    rcases hb₁_mem with h1 | h1 | h1 <;> rcases ha₄_mem with h2 | h2 | h2 <;>
      rcases hb₄_mem with h3 | h3 | h3 <;> omega
  · have hsum : a₂ + a₄ + b₁ = b₂ + b₄ + a₁ := by omega
    have hm := hA.eq_of_sum_three_eq ha₂ ha₄ hb₁ hb₂ hb₄ ha₁ hsum
    have ha₄_mem : a₄ ∈ ({b₂, b₄, a₁} : Multiset ℕ) := by rw [← hm]; simp
    have ha₂_mem : a₂ ∈ ({b₂, b₄, a₁} : Multiset ℕ) := by rw [← hm]; simp
    have hb₂_mem : b₂ ∈ ({a₂, a₄, b₁} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₄_mem ha₂_mem hb₂_mem
    rcases ha₄_mem with h1 | h1 | h1 <;> rcases ha₂_mem with h2 | h2 | h2 <;>
      rcases hb₂_mem with h3 | h3 | h3 <;> omega
  · have hsum : a₂ + b₁ + b₃ = b₂ + a₁ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₂ hb₁ hb₃ hb₂ ha₁ ha₃ hsum
    have hb₃_mem : b₃ ∈ ({b₂, a₁, a₃} : Multiset ℕ) := by rw [← hm]; simp
    have ha₃_mem : a₃ ∈ ({a₂, b₁, b₃} : Multiset ℕ) := by rw [hm]; simp
    have ha₂_mem : a₂ ∈ ({b₂, a₁, a₃} : Multiset ℕ) := by rw [← hm]; simp
    have hb₂_mem : b₂ ∈ ({a₂, b₁, b₃} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₃_mem ha₃_mem ha₂_mem hb₂_mem
    rcases hb₃_mem with h1 | h1 | h1 <;> rcases ha₃_mem with h2 | h2 | h2 <;>
      rcases ha₂_mem with h3 | h3 | h3 <;> rcases hb₂_mem with h4 | h4 | h4 <;> omega

lemma IsBSet.delta2_not_mem_diff {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ a₄ u v : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (hu : u ∈ A) (hv : v ∈ A)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄) :
    (a₃ - a₁) + (a₄ - a₂) + u ≠ v := by
  intro heq
  have hsum : a₃ + a₄ + u = a₁ + a₂ + v := by omega
  have hm := hA.eq_of_sum_three_eq ha₃ ha₄ hu ha₁ ha₂ hv hsum
  have ha₃_mem : a₃ ∈ ({a₁, a₂, v} : Multiset ℕ) := by rw [← hm]; simp
  have ha₄_mem : a₄ ∈ ({a₁, a₂, v} : Multiset ℕ) := by rw [← hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₃_mem ha₄_mem
  rcases ha₃_mem with h1 | h1 | h1 <;> rcases ha₄_mem with h2 | h2 | h2 <;> omega

/-- The finset of strictly ordered quadruples `(a₁, a₂, a₃, a₄)` of elements of `A`. -/
def orderedQuadruples (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (A ×ˢ (A ×ˢ (A ×ˢ A))).filter (fun q ↦ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2)

@[simp]
lemma mem_orderedQuadruples {A : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ} :
    (a₁, a₂, a₃, a₄) ∈ orderedQuadruples A ↔
      a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₄ ∈ A ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ := by
  simp [orderedQuadruples, and_assoc]

lemma exists_orderedTriple_of_card_eq_three {s : Finset ℕ} (hs : s.card = 3) :
    ∃ a₁ a₂ a₃ : ℕ, a₁ < a₂ ∧ a₂ < a₃ ∧ ({a₁, a₂, a₃} : Finset ℕ) = s := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs
  rcases lt_trichotomy x y with hxy' | rfl | hyx'
  · rcases lt_trichotomy y z with hyz' | rfl | hzy'
    · exact ⟨x, y, z, hxy', hyz', rfl⟩
    · exact (hyz rfl).elim
    · rcases lt_trichotomy x z with hxz' | rfl | hzx'
      · refine ⟨x, z, y, hxz', hzy', ?_⟩; ext; simp; tauto
      · exact (hxz rfl).elim
      · refine ⟨z, x, y, hzx', hxy', ?_⟩; ext; simp; tauto
  · exact (hxy rfl).elim
  · rcases lt_trichotomy x z with hxz' | rfl | hzx'
    · refine ⟨y, x, z, hyx', hxz', ?_⟩; ext; simp; tauto
    · exact (hxz rfl).elim
    · rcases lt_trichotomy y z with hyz' | rfl | hzy'
      · refine ⟨y, z, x, hyz', hzx', ?_⟩; ext; simp; tauto
      · exact (hyz rfl).elim
      · refine ⟨z, y, x, hzy', hyx', ?_⟩; ext; simp; tauto

lemma card_orderedQuadruples (A : Finset ℕ) :
    (orderedQuadruples A).card = A.card.choose 4 := by
  rw [← Finset.card_powersetCard 4 A]
  apply Finset.card_bij (fun q _ ↦ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℕ))
  · intro ⟨a₁, a₂, a₃, a₄⟩ hq
    rw [mem_orderedQuadruples] at hq
    rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
      · simp; omega
  · intro ⟨a₁, a₂, a₃, a₄⟩ hq ⟨b₁, b₂, b₃, b₄⟩ hp heq
    rw [mem_orderedQuadruples] at hq hp
    dsimp only at heq
    have ha₁ : a₁ ∈ ({b₁, b₂, b₃, b₄} : Finset ℕ) := by rw [← heq]; simp
    have ha₂ : a₂ ∈ ({b₁, b₂, b₃, b₄} : Finset ℕ) := by rw [← heq]; simp
    have ha₃ : a₃ ∈ ({b₁, b₂, b₃, b₄} : Finset ℕ) := by rw [← heq]; simp
    have ha₄ : a₄ ∈ ({b₁, b₂, b₃, b₄} : Finset ℕ) := by rw [← heq]; simp
    have hb₁ : b₁ ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) := by rw [heq]; simp
    have hb₂ : b₂ ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) := by rw [heq]; simp
    have hb₃ : b₃ ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) := by rw [heq]; simp
    have hb₄ : b₄ ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
    ext <;> simp <;> omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases hs with ⟨hsA, hscard⟩
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let a₁ := s.min' hs_ne
    have ha₁_mem : a₁ ∈ s := Finset.min'_mem s hs_ne
    have herase_card : (s.erase a₁).card = 3 := by
      rw [Finset.card_erase_of_mem ha₁_mem, hscard]
    obtain ⟨a₂, a₃, a₄, h23, h34, heq₃⟩ := exists_orderedTriple_of_card_eq_three herase_card
    have ha₂_erase : a₂ ∈ s.erase a₁ := by rw [← heq₃]; simp
    have ha₃_erase : a₃ ∈ s.erase a₁ := by rw [← heq₃]; simp
    have ha₄_erase : a₄ ∈ s.erase a₁ := by rw [← heq₃]; simp
    have ha₂_ne : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂_erase).1
    have ha₂_le : a₁ ≤ a₂ := Finset.min'_le s a₂ (Finset.mem_erase.mp ha₂_erase).2
    have h12 : a₁ < a₂ := by omega
    have heq₄ : ({a₁, a₂, a₃, a₄} : Finset ℕ) = s := by
      calc ({a₁, a₂, a₃, a₄} : Finset ℕ)
        _ = insert a₁ ({a₂, a₃, a₄} : Finset ℕ) := rfl
        _ = insert a₁ (s.erase a₁) := by rw [heq₃]
        _ = s := Finset.insert_erase ha₁_mem
    refine ⟨⟨a₁, a₂, a₃, a₄⟩, mem_orderedQuadruples.mpr ⟨?_, ?_, ?_, ?_, h12, h23, h34⟩, heq₄⟩
    · exact hsA ha₁_mem
    · exact hsA (Finset.mem_erase.mp ha₂_erase).2
    · exact hsA (Finset.mem_erase.mp ha₃_erase).2
    · exact hsA (Finset.mem_erase.mp ha₄_erase).2

/-- The finset of strictly ordered pairs `(a₁, a₂)` of elements of `A`. -/
def orderedPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p ↦ p.1 < p.2)

@[simp]
lemma mem_orderedPairs {A : Finset ℕ} {a₁ a₂ : ℕ} :
    (a₁, a₂) ∈ orderedPairs A ↔ a₁ ∈ A ∧ a₂ ∈ A ∧ a₁ < a₂ := by
  simp [orderedPairs, and_assoc]

lemma card_orderedPairs (A : Finset ℕ) :
    (orderedPairs A).card = A.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 A]
  apply Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset ℕ))
  · intro ⟨a₁, a₂⟩ hp
    rw [mem_orderedPairs] at hp
    rcases hp with ⟨ha₁, ha₂, h12⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp; omega
  · intro ⟨a₁, a₂⟩ hp ⟨b₁, b₂⟩ hq heq
    rw [mem_orderedPairs] at hp hq
    dsimp only at heq
    have ha₁ : a₁ ∈ ({b₁, b₂} : Finset ℕ) := by rw [← heq]; simp
    have ha₂ : a₂ ∈ ({b₁, b₂} : Finset ℕ) := by rw [← heq]; simp
    have hb₁ : b₁ ∈ ({a₁, a₂} : Finset ℕ) := by rw [heq]; simp
    have hb₂ : b₂ ∈ ({a₁, a₂} : Finset ℕ) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂ hb₁ hb₂
    ext <;> simp <;> omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases hs with ⟨hsA, hscard⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hscard
    have hx : x ∈ A := hsA (by simp)
    have hy : y ∈ A := hsA (by simp)
    rcases lt_trichotomy x y with hxy' | rfl | hyx'
    · exact ⟨⟨x, y⟩, mem_orderedPairs.mpr ⟨hx, hy, hxy'⟩, rfl⟩
    · exact (hxy rfl).elim
    · refine ⟨⟨y, x⟩, mem_orderedPairs.mpr ⟨hy, hx, hyx'⟩, ?_⟩
      ext; simp; tauto

/-- The positive difference set `D⁺(A) = {a₂ - a₁ : a₁ < a₂ ∈ A}`. -/
def posDiffSet (A : Finset ℕ) : Finset ℕ :=
  (orderedPairs A).image (fun p ↦ p.2 - p.1)

lemma IsBSet.card_posDiffSet {A : Finset ℕ} (hA : IsBSet 3 A) :
    (posDiffSet A).card = A.card.choose 2 := by
  unfold posDiffSet
  rw [Finset.card_image_of_injOn, card_orderedPairs]
  intro ⟨a₁, a₂⟩ hp ⟨b₁, b₂⟩ hq heq
  rw [Finset.mem_coe, mem_orderedPairs] at hp hq
  dsimp only at heq
  have h := hA.diff_injective hp.1 hp.2.1 hq.1 hq.2.1 hp.2.2 hq.2.2 heq
  ext <;> simp [h.1, h.2]

lemma posDiffSet_subset_Icc {N : ℕ} {A : Finset ℕ} (hAN : A ⊆ Icc 1 N) :
    posDiffSet A ⊆ Icc 1 (N - 1) := by
  intro d hd
  rw [posDiffSet, Finset.mem_image] at hd
  rcases hd with ⟨⟨a₁, a₂⟩, hp, rfl⟩
  rw [mem_orderedPairs] at hp
  rcases hp with ⟨ha₁, ha₂, h12⟩
  have h1 := Finset.mem_Icc.mp (hAN ha₁)
  have h2 := Finset.mem_Icc.mp (hAN ha₂)
  rw [Finset.mem_Icc]
  omega

lemma not_mem_posDiffSet_iff {A : Finset ℕ} {x : ℕ} (hx : 0 < x) :
    x ∉ posDiffSet A ↔ ∀ u ∈ A, ∀ v ∈ A, v ≠ u + x := by
  simp only [posDiffSet, Finset.mem_image, Prod.exists, mem_orderedPairs]
  constructor
  · intro h u hu v hv hvu
    apply h
    exact ⟨u, v, ⟨hu, hv, by omega⟩, by omega⟩
  · intro h ⟨u, v, ⟨hu, hv, huv⟩, hvux⟩
    exact h u hu v hv (by omega)

/-- Every strictly ordered quadruple `q = (a₁, a₂, a₃, a₄) ∈ orderedQuadruples A` produces two
distinct elements in `biUnion ((Icc 1 (N - 1)) \ posDiffSet A) (pairDiffSet A)` via its
`Δ₁ = (a₂ - a₁) + (a₄ - a₃)` and `|Δ₀| = |(a₄ - a₃) - (a₂ - a₁)|` representations, yielding
`4 * (#A).choose 4 + #A * (#A).choose 2 ≤ #A * (N - 1)`. -/
theorem IsBSet.four_mul_choose_four_add_card_mul_choose_two_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    4 * A.card.choose 4 + A.card * A.card.choose 2 ≤ A.card * (N - 1) := by
  let S := (Icc 1 (N - 1)) \ posDiffSet A
  let mapQuad (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ × ℕ × ℕ × ℕ :=
    let a₁ := p.1.1
    let a₂ := p.1.2.1
    let a₃ := p.1.2.2.1
    let a₄ := p.1.2.2.2
    if p.2 = 0 then (a₂, a₄, a₁, a₃)
    else if a₂ - a₁ < a₄ - a₃ then (a₁, a₄, a₂, a₃)
    else (a₂, a₃, a₁, a₄)
  have hle : ((orderedQuadruples A) ×ˢ (Iio 2)).card ≤ (S.biUnion (pairDiffSet A)).card := by
    apply Finset.card_le_card_of_injOn mapQuad
    · intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp
      rw [Finset.mem_coe, Finset.mem_product, mem_orderedQuadruples, Finset.mem_Iio] at hp
      rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩, hi⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h4 := Finset.mem_Icc.mp (hAN ha₄)
      rw [Finset.mem_coe, Finset.mem_biUnion]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · refine ⟨(a₂ - a₁) + (a₄ - a₃), ?_, ?_⟩
        · rw [Finset.mem_sdiff, Finset.mem_Icc, not_mem_posDiffSet_iff (by omega)]
          refine ⟨⟨by omega, by omega⟩, fun u hu v hv hvu ↦ ?_⟩
          exact hA.delta1_not_mem_diff ha₁ ha₂ ha₃ ha₄ hu hv h12 h23 h34 (by omega)
        · simp only [mapQuad, ↓reduceIte, mem_pairDiffSet]
          refine ⟨ha₂, ha₄, ha₁, ha₃, by omega, by omega, by omega⟩
      · by_cases hlt : a₂ - a₁ < a₄ - a₃
        · refine ⟨(a₄ - a₃) - (a₂ - a₁), ?_, ?_⟩
          · rw [Finset.mem_sdiff, Finset.mem_Icc, not_mem_posDiffSet_iff (by omega)]
            refine ⟨⟨by omega, by omega⟩, fun u hu v hv hvu ↦ ?_⟩
            exact hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ hu hv h12 h23 h34 (by omega)
          · simp only [mapQuad, Nat.one_ne_zero, ↓reduceIte, hlt, mem_pairDiffSet]
            refine ⟨ha₁, ha₄, ha₂, ha₃, by omega, by omega, by omega⟩
        · have hgt : a₄ - a₃ < a₂ - a₁ := by
            have hne := hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ ha₁ ha₁ h12 h23 h34
            omega
          refine ⟨(a₂ - a₁) - (a₄ - a₃), ?_, ?_⟩
          · rw [Finset.mem_sdiff, Finset.mem_Icc, not_mem_posDiffSet_iff (by omega)]
            refine ⟨⟨by omega, by omega⟩, fun u hu v hv hvu ↦ ?_⟩
            exact hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ hv hu h12 h23 h34 (by omega)
          · simp only [mapQuad, Nat.one_ne_zero, ↓reduceIte, hlt, mem_pairDiffSet]
            refine ⟨ha₂, ha₃, ha₁, ha₄, by omega, by omega, by omega⟩
    · intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp ⟨⟨b₁, b₂, b₃, b₄⟩, j⟩ hq heq
      rw [Finset.mem_coe, Finset.mem_product, mem_orderedQuadruples, Finset.mem_Iio] at hp hq
      rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, ha12, ha23, ha34⟩, hi⟩
      rcases hq with ⟨⟨hb₁, hb₂, hb₃, hb₄, hb12, hb23, hb34⟩, hj⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [mapQuad, ↓reduceIte, Prod.mk.injEq] at heq
        ext <;> simp [heq]
      · simp only [mapQuad, ↓reduceIte, Nat.one_ne_zero] at heq
        split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega
      · simp only [mapQuad, ↓reduceIte, Nat.one_ne_zero] at heq
        split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega
      · simp only [mapQuad, ↓reduceIte, Nat.one_ne_zero] at heq
        split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
          (ext <;> simp <;> omega)
  rw [Finset.card_product, card_orderedQuadruples, Nat.card_Iio] at hle
  have hbi : 2 * (S.biUnion (pairDiffSet A)).card ≤ S.card * A.card := by
    calc 2 * (S.biUnion (pairDiffSet A)).card
      _ ≤ 2 * ∑ x ∈ S, (pairDiffSet A x).card :=
          Nat.mul_le_mul_left 2 (Finset.card_biUnion_le)
      _ = ∑ x ∈ S, 2 * (pairDiffSet A x).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _x ∈ S, A.card := by
          apply Finset.sum_le_sum
          intro x hx
          rw [Finset.mem_sdiff, Finset.mem_Icc] at hx
          have hx_pos : 0 < x := by omega
          rw [not_mem_posDiffSet_iff hx_pos] at hx
          exact hA.two_mul_card_pairDiffSet_le hx_pos hx.2
      _ = S.card * A.card := by simp
  have hS : S.card + A.card.choose 2 ≤ N - 1 := by
    rw [← hA.card_posDiffSet]
    have hsub := posDiffSet_subset_Icc hAN
    have hsdiff : S.card + (posDiffSet A).card = (Icc 1 (N - 1)).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [Nat.card_Icc] at hsdiff
    omega
  nlinarith

/-- Overlap-cancellation bound on `pairDiffSet A x`: at every `x > 0` not in `D⁺(A)`,
`(2 * (N - 1) + x) * (pairDiffSet A x).card ≤ (N - 1) * A.card`. -/
theorem IsBSet.weighted_card_pairDiffSet_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A)
    {x : ℕ} (hx_pos : 0 < x) (hx_diff : ∀ u ∈ A, ∀ v ∈ A, v ≠ u + x) :
    (2 * (N - 1) + x) * (pairDiffSet A x).card ≤ (N - 1) * A.card := by
  let Q := pairDiffSet A x
  let f_pos (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ := if p.2 = 0 then p.1.1 else p.1.2.1
  let f_neg (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ := if p.2 = 0 then p.1.2.2.1 else p.1.2.2.2
  let D := Q ×ˢ (Iio 2)
  let P_pos := D.image f_pos
  let P_neg := D.image f_neg
  have hP_pos_sub : P_pos ⊆ A := by
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨⟨⟨a₁, a₂, a₃, a₄⟩, i⟩, hp, rfl⟩
    rw [Finset.mem_product, mem_pairDiffSet, Finset.mem_Iio] at hp
    rcases hp with ⟨⟨ha₁, ha₂, _⟩, _⟩
    dsimp only [f_pos]
    split_ifs <;> assumption
  have hP_neg_sub : P_neg ⊆ A := by
    intro b hb
    rw [Finset.mem_image] at hb
    rcases hb with ⟨⟨⟨a₁, a₂, a₃, a₄⟩, i⟩, hp, rfl⟩
    rw [Finset.mem_product, mem_pairDiffSet, Finset.mem_Iio] at hp
    rcases hp with ⟨⟨_, _, ha₃, ha₄, _⟩, _⟩
    dsimp only [f_neg]
    split_ifs <;> assumption
  have hinj_pos : Set.InjOn f_pos D := by
    intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp ⟨⟨b₁, b₂, b₃, b₄⟩, j⟩ hq heq
    rw [Finset.mem_coe, Finset.mem_product, mem_pairDiffSet, Finset.mem_Iio] at hp hq
    rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, ha12, ha34, ha_eq⟩, hi⟩
    rcases hq with ⟨⟨hb₁, hb₂, hb₃, hb₄, hb12, hb34, hb_eq⟩, hj⟩
    dsimp only [f_pos] at heq
    have hshare : a₁ = b₁ ∨ a₁ = b₂ ∨ a₂ = b₁ ∨ a₂ = b₂ := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [↓reduceIte, Nat.one_ne_zero] at heq <;> omega
    rcases hA.pair_diff_eq_of_share_pos hx_pos hx_diff
      ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄ ha12 ha34 hb12 hb34 ha_eq hb_eq hshare with ⟨rfl, rfl, rfl, rfl⟩
    have hij : i = j := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [↓reduceIte, Nat.one_ne_zero] at heq <;> omega
    ext <;> simp [hij]
  have hinj_neg : Set.InjOn f_neg D := by
    intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp ⟨⟨b₁, b₂, b₃, b₄⟩, j⟩ hq heq
    rw [Finset.mem_coe, Finset.mem_product, mem_pairDiffSet, Finset.mem_Iio] at hp hq
    rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, ha12, ha34, ha_eq⟩, hi⟩
    rcases hq with ⟨⟨hb₁, hb₂, hb₃, hb₄, hb12, hb34, hb_eq⟩, hj⟩
    dsimp only [f_neg] at heq
    have hshare : a₃ = b₃ ∨ a₃ = b₄ ∨ a₄ = b₃ ∨ a₄ = b₄ := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [↓reduceIte, Nat.one_ne_zero] at heq <;> omega
    rcases hA.pair_diff_eq_of_share_neg hx_pos hx_diff
      ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄ ha12 ha34 hb12 hb34 ha_eq hb_eq hshare with ⟨rfl, rfl, rfl, rfl⟩
    have hij : i = j := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [↓reduceIte, Nat.one_ne_zero] at heq <;> omega
    ext <;> simp [hij]
  have hcard_pos : P_pos.card = 2 * Q.card := by
    rw [Finset.card_image_of_injOn hinj_pos, Finset.card_product, Nat.card_Iio, mul_comm]
  have hcard_neg : P_neg.card = 2 * Q.card := by
    rw [Finset.card_image_of_injOn hinj_neg, Finset.card_product, Nat.card_Iio, mul_comm]
  have hIio2 : (Iio 2 : Finset ℕ) = {0, 1} := by decide
  have hsum_pos : ∑ a ∈ P_pos, a = ∑ q ∈ Q, (q.1 + q.2.1) := by
    rw [Finset.sum_image hinj_pos, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q _
    rw [hIio2, Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  have hsum_neg : ∑ b ∈ P_neg, b = ∑ q ∈ Q, (q.2.2.1 + q.2.2.2) := by
    rw [Finset.sum_image hinj_neg, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q _
    rw [hIio2, Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  have hsum_eq : ∑ a ∈ P_pos, a = (∑ b ∈ P_neg, b) + Q.card * x := by
    rw [hsum_pos, hsum_neg]
    have hq_eq : ∀ q ∈ Q, q.1 + q.2.1 = (q.2.2.1 + q.2.2.2) + x := by
      intro ⟨a₁, a₂, a₃, a₄⟩ hq
      exact (mem_pairDiffSet.mp hq).2.2.2.2.2.2
    rw [Finset.sum_congr rfl hq_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsdiff_pos := Finset.sum_sdiff (Finset.inter_subset_left : P_pos ∩ P_neg ⊆ P_pos) (f := id)
  have hsdiff_neg := Finset.sum_sdiff (Finset.inter_subset_right : P_pos ∩ P_neg ⊆ P_neg) (f := id)
  simp only [id_eq] at hsdiff_pos hsdiff_neg
  have hcard_sdiff_pos := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : P_pos ∩ P_neg ⊆ P_pos)
  have hcard_sdiff_neg := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : P_pos ∩ P_neg ⊆ P_neg)
  have h_pos_diff_eq : P_pos \ (P_pos ∩ P_neg) = P_pos \ P_neg := Finset.sdiff_inter_self_left P_pos P_neg
  have h_neg_diff_eq : P_neg \ (P_pos ∩ P_neg) = P_neg \ P_pos := by
    rw [Finset.inter_comm, Finset.sdiff_inter_self_left]
  rw [h_pos_diff_eq] at hsdiff_pos hcard_sdiff_pos
  rw [h_neg_diff_eq] at hsdiff_neg hcard_sdiff_neg
  have hsum_upper : ∑ a ∈ P_pos \ P_neg, a ≤ (P_pos \ P_neg).card * (N - 1) + (P_pos \ P_neg).card := by
    calc ∑ a ∈ P_pos \ P_neg, a
      _ ≤ ∑ _a ∈ P_pos \ P_neg, ((N - 1) + 1) := by
          apply Finset.sum_le_sum
          intro a ha
          have haA : a ∈ A := hP_pos_sub (Finset.mem_sdiff.mp ha).1
          have haIcc := Finset.mem_Icc.mp (hAN haA)
          omega
      _ = (P_pos \ P_neg).card * (N - 1) + (P_pos \ P_neg).card := by
          rw [Finset.sum_add_distrib]
          simp
  have hsum_lower : (P_neg \ P_pos).card ≤ ∑ b ∈ P_neg \ P_pos, b := by
    calc (P_neg \ P_pos).card
      _ = ∑ _b ∈ P_neg \ P_pos, 1 := by simp
      _ ≤ ∑ b ∈ P_neg \ P_pos, b := by
          apply Finset.sum_le_sum
          intro b hb
          have hbA : b ∈ A := hP_neg_sub (Finset.mem_sdiff.mp hb).1
          exact (Finset.mem_Icc.mp (hAN hbA)).1
  have hunion_sub : (P_pos \ P_neg) ∪ P_neg ⊆ A :=
    Finset.union_subset (Finset.sdiff_subset.trans hP_pos_sub) hP_neg_sub
  have hunion_card : (P_pos \ P_neg).card + P_neg.card ≤ A.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint]
    exact Finset.card_le_card hunion_sub
  have h_qx : Q.card * x ≤ (P_pos \ P_neg).card * (N - 1) := by omega
  have h_uc : (P_pos \ P_neg).card + 2 * Q.card ≤ A.card := by omega
  have h_mul : ((P_pos \ P_neg).card + 2 * Q.card) * (N - 1) ≤ A.card * (N - 1) :=
    Nat.mul_le_mul_right (N - 1) h_uc
  change (2 * (N - 1) + x) * Q.card ≤ (N - 1) * A.card
  nlinarith

/-- General overlap-cancellation inequality on `pairDiffSet A x` for any weight `φ : ℕ → ℕ`
bounded by `M` on `A`. -/
theorem IsBSet.sum_phi_pairDiffSet_le {A : Finset ℕ} (hA : IsBSet 3 A)
    {x : ℕ} (hx_pos : 0 < x) (hx_diff : ∀ u ∈ A, ∀ v ∈ A, v ≠ u + x)
    (φ : ℕ → ℕ) {M : ℕ} (hφ : ∀ a ∈ A, φ a ≤ M) :
    ∑ q ∈ pairDiffSet A x, (φ q.1 + φ q.2.1) + 2 * (pairDiffSet A x).card * M ≤
      ∑ q ∈ pairDiffSet A x, (φ q.2.2.1 + φ q.2.2.2) + A.card * M := by
  let Q := pairDiffSet A x
  let f_pos (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ := if p.2 = 0 then p.1.1 else p.1.2.1
  let f_neg (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ := if p.2 = 0 then p.1.2.2.1 else p.1.2.2.2
  let D := Q ×ˢ (Iio 2)
  let P_pos := D.image f_pos
  let P_neg := D.image f_neg
  have hP_pos_sub : P_pos ⊆ A := by
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨⟨⟨a₁, a₂, a₃, a₄⟩, i⟩, hp, rfl⟩
    rw [Finset.mem_product, mem_pairDiffSet, Finset.mem_Iio] at hp
    rcases hp with ⟨⟨ha₁, ha₂, _⟩, _⟩
    dsimp only [f_pos]
    split_ifs <;> assumption
  have hP_neg_sub : P_neg ⊆ A := by
    intro b hb
    rw [Finset.mem_image] at hb
    rcases hb with ⟨⟨⟨a₁, a₂, a₃, a₄⟩, i⟩, hp, rfl⟩
    rw [Finset.mem_product, mem_pairDiffSet, Finset.mem_Iio] at hp
    rcases hp with ⟨⟨_, _, ha₃, ha₄, _⟩, _⟩
    dsimp only [f_neg]
    split_ifs <;> assumption
  have hinj_pos : Set.InjOn f_pos D := by
    intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp ⟨⟨b₁, b₂, b₃, b₄⟩, j⟩ hq heq
    rw [Finset.mem_coe, Finset.mem_product, mem_pairDiffSet, Finset.mem_Iio] at hp hq
    rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, ha12, ha34, ha_eq⟩, hi⟩
    rcases hq with ⟨⟨hb₁, hb₂, hb₃, hb₄, hb12, hb34, hb_eq⟩, hj⟩
    dsimp only [f_pos] at heq
    have hshare : a₁ = b₁ ∨ a₁ = b₂ ∨ a₂ = b₁ ∨ a₂ = b₂ := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [↓reduceIte, Nat.one_ne_zero] at heq <;> omega
    rcases hA.pair_diff_eq_of_share_pos hx_pos hx_diff
      ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄ ha12 ha34 hb12 hb34 ha_eq hb_eq hshare with ⟨rfl, rfl, rfl, rfl⟩
    have hij : i = j := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [↓reduceIte, Nat.one_ne_zero] at heq <;> omega
    ext <;> simp [hij]
  have hinj_neg : Set.InjOn f_neg D := by
    intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp ⟨⟨b₁, b₂, b₃, b₄⟩, j⟩ hq heq
    rw [Finset.mem_coe, Finset.mem_product, mem_pairDiffSet, Finset.mem_Iio] at hp hq
    rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, ha12, ha34, ha_eq⟩, hi⟩
    rcases hq with ⟨⟨hb₁, hb₂, hb₃, hb₄, hb12, hb34, hb_eq⟩, hj⟩
    dsimp only [f_neg] at heq
    have hshare : a₃ = b₃ ∨ a₃ = b₄ ∨ a₄ = b₃ ∨ a₄ = b₄ := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [↓reduceIte, Nat.one_ne_zero] at heq <;> omega
    rcases hA.pair_diff_eq_of_share_neg hx_pos hx_diff
      ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄ ha12 ha34 hb12 hb34 ha_eq hb_eq hshare with ⟨rfl, rfl, rfl, rfl⟩
    have hij : i = j := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp only [↓reduceIte, Nat.one_ne_zero] at heq <;> omega
    ext <;> simp [hij]
  have hcard_neg : P_neg.card = 2 * Q.card := by
    rw [Finset.card_image_of_injOn hinj_neg, Finset.card_product, Nat.card_Iio, mul_comm]
  have hIio2 : (Iio 2 : Finset ℕ) = {0, 1} := by decide
  have hsum_pos : ∑ a ∈ P_pos, φ a = ∑ q ∈ Q, (φ q.1 + φ q.2.1) := by
    rw [Finset.sum_image hinj_pos, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q _
    rw [hIio2, Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  have hsum_neg : ∑ b ∈ P_neg, φ b = ∑ q ∈ Q, (φ q.2.2.1 + φ q.2.2.2) := by
    rw [Finset.sum_image hinj_neg, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q _
    rw [hIio2, Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  have hsdiff_pos := Finset.sum_sdiff (Finset.inter_subset_left : P_pos ∩ P_neg ⊆ P_pos) (f := φ)
  have hsdiff_neg := Finset.sum_sdiff (Finset.inter_subset_right : P_pos ∩ P_neg ⊆ P_neg) (f := φ)
  have h_pos_diff_eq : P_pos \ (P_pos ∩ P_neg) = P_pos \ P_neg := Finset.sdiff_inter_self_left P_pos P_neg
  have h_neg_diff_eq : P_neg \ (P_pos ∩ P_neg) = P_neg \ P_pos := by
    rw [Finset.inter_comm, Finset.sdiff_inter_self_left]
  rw [h_pos_diff_eq] at hsdiff_pos
  rw [h_neg_diff_eq] at hsdiff_neg
  have hsum_upper : ∑ a ∈ P_pos \ P_neg, φ a ≤ (P_pos \ P_neg).card * M := by
    calc ∑ a ∈ P_pos \ P_neg, φ a
      _ ≤ ∑ _a ∈ P_pos \ P_neg, M := by
          apply Finset.sum_le_sum
          intro a ha
          exact hφ a (hP_pos_sub (Finset.mem_sdiff.mp ha).1)
      _ = (P_pos \ P_neg).card * M := by simp
  have hunion_sub : (P_pos \ P_neg) ∪ P_neg ⊆ A :=
    Finset.union_subset (Finset.sdiff_subset.trans hP_pos_sub) hP_neg_sub
  have hunion_card : (P_pos \ P_neg).card + P_neg.card ≤ A.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint]
    exact Finset.card_le_card hunion_sub
  have h_uc : (P_pos \ P_neg).card + 2 * Q.card ≤ A.card := by omega
  have h_mul : ((P_pos \ P_neg).card + 2 * Q.card) * M ≤ A.card * M :=
    Nat.mul_le_mul_right M h_uc
  change ∑ q ∈ Q, (φ q.1 + φ q.2.1) + 2 * Q.card * M ≤
    ∑ q ∈ Q, (φ q.2.2.1 + φ q.2.2.2) + A.card * M
  rw [add_mul] at h_mul
  omega

theorem four_mul_choose_four_add_maxBSetCard_mul_choose_two_le (N : ℕ) :
    4 * (maxBSetCard N 3).choose 4 + maxBSetCard N 3 * (maxBSetCard N 3).choose 2 ≤
      maxBSetCard N 3 * (N - 1) := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_eq_maxBSetCard N (by decide : 0 < 3)
  rw [← hcard]
  exact hA.four_mul_choose_four_add_card_mul_choose_two_le hAN

/-- For a cut threshold `c : ℕ` (splitting `A` into `A_L = A.filter (· ≤ c)` and
`A_R = A.filter (c < ·)`) and `x : ℤ`, the finset of quadruples `(a₁, a₂, a₃, a₄)` with
`a₁ < a₂` in `A_L`, `a₃ < a₄` in `A_R`, and `(a₄ : ℤ) - a₃ - (a₂ - a₁) = x`. -/
def cutDiffSet (A : Finset ℕ) (c : ℕ) (x : ℤ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (A ×ˢ (A ×ˢ (A ×ˢ A))).filter (fun q ↦
    q.1 ≤ c ∧ q.2.1 ≤ c ∧ c < q.2.2.1 ∧ c < q.2.2.2 ∧
    q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ (q.2.2.2 : ℤ) - q.2.2.1 - (q.2.1 - q.1) = x)

@[simp]
lemma mem_cutDiffSet {A : Finset ℕ} {c : ℕ} {x : ℤ} {a₁ a₂ a₃ a₄ : ℕ} :
    (a₁, a₂, a₃, a₄) ∈ cutDiffSet A c x ↔
      a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₄ ∈ A ∧
      a₁ ≤ c ∧ a₂ ≤ c ∧ c < a₃ ∧ c < a₄ ∧
      a₁ < a₂ ∧ a₃ < a₄ ∧ (a₄ : ℤ) - a₃ - (a₂ - a₁) = x := by
  simp [cutDiffSet, and_assoc]

/-- At every `x : ℤ` (with zero exceptions), each coordinate projection on `cutDiffSet A c x`
is injective into `A_L` or `A_R`. -/
theorem IsBSet.card_cutDiffSet_le_left {A : Finset ℕ} (hA : IsBSet 3 A) (c : ℕ) (x : ℤ) :
    (cutDiffSet A c x).card ≤ (A.filter (· ≤ c)).card := by
  apply Finset.card_le_card_of_injOn (fun q ↦ q.1)
  · intro ⟨a₁, a₂, a₃, a₄⟩ hq
    rw [Finset.mem_coe, mem_cutDiffSet] at hq
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hq.1, hq.2.2.2.2.1⟩
  · intro ⟨a₁, a₂, a₃, a₄⟩ hq ⟨b₁, b₂, b₃, b₄⟩ hp heq
    rw [Finset.mem_coe, mem_cutDiffSet] at hq hp
    rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, ha₁c, ha₂c, ha₃c, ha₄c, ha12, ha34, ha_eq⟩
    rcases hp with ⟨hb₁, hb₂, hb₃, hb₄, hb₁c, hb₂c, hb₃c, hb₄c, hb12, hb34, hb_eq⟩
    dsimp only at heq
    have h := hA.delta0_eq_of_share_coord ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
      ha12 (by omega) ha34 hb12 (by omega) hb34 (by omega) (Or.inl heq)
    ext <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem IsBSet.card_cutDiffSet_le_right {A : Finset ℕ} (hA : IsBSet 3 A) (c : ℕ) (x : ℤ) :
    (cutDiffSet A c x).card ≤ (A.filter (c < ·)).card := by
  apply Finset.card_le_card_of_injOn (fun q ↦ q.2.2.2)
  · intro ⟨a₁, a₂, a₃, a₄⟩ hq
    rw [Finset.mem_coe, mem_cutDiffSet] at hq
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hq.2.2.2.1, hq.2.2.2.2.2.2.2.1⟩
  · intro ⟨a₁, a₂, a₃, a₄⟩ hq ⟨b₁, b₂, b₃, b₄⟩ hp heq
    rw [Finset.mem_coe, mem_cutDiffSet] at hq hp
    rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, ha₁c, ha₂c, ha₃c, ha₄c, ha12, ha34, ha_eq⟩
    rcases hp with ⟨hb₁, hb₂, hb₃, hb₄, hb₁c, hb₂c, hb₃c, hb₄c, hb12, hb34, hb_eq⟩
    dsimp only at heq
    have h := hA.delta0_eq_of_share_coord ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
      ha12 (by omega) ha34 hb12 (by omega) hb34 (by omega) (Or.inr (Or.inr (Or.inr heq)))
    ext <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- For any cut `c : ℕ` with `2 ≤ c` and `c + 2 ≤ N`, every pair of ordered pairs in
`A_L = A.filter (· ≤ c)` and `A_R = A.filter (c < ·)` has difference in
`Icc (2 - (c : ℤ)) ((N : ℤ) - c - 2)` (of cardinality `N - 3`), yielding both
`(#A_L).choose 2 * (#A_R).choose 2 ≤ (N - 3) * #A_L` and
`(#A_L).choose 2 * (#A_R).choose 2 ≤ (N - 3) * #A_R`. -/
theorem IsBSet.cut_choose_two_mul_choose_two_le_left {N c : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ N) :
    (A.filter (· ≤ c)).card.choose 2 * (A.filter (c < ·)).card.choose 2 ≤
      (N - 3) * (A.filter (· ≤ c)).card := by
  let A_L := A.filter (· ≤ c)
  let A_R := A.filter (c < ·)
  let I : Finset ℤ := Icc (2 - (c : ℤ)) ((N : ℤ) - c - 2)
  have hle : ((orderedPairs A_L) ×ˢ (orderedPairs A_R)).card ≤ (I.biUnion (cutDiffSet A c)).card := by
    apply Finset.card_le_card_of_injOn (fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2))
    · intro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ hp
      rw [Finset.mem_coe, Finset.mem_product, mem_orderedPairs, mem_orderedPairs,
          Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hp
      rcases hp with ⟨⟨⟨ha₁, ha₁c⟩, ⟨ha₂, ha₂c⟩, h12⟩, ⟨⟨ha₃, ha₃c⟩, ⟨ha₄, ha₄c⟩, h34⟩⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h4 := Finset.mem_Icc.mp (hAN ha₄)
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨(a₄ : ℤ) - a₃ - (a₂ - a₁), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        omega
      · rw [mem_cutDiffSet]
        exact ⟨ha₁, ha₂, ha₃, ha₄, ha₁c, ha₂c, ha₃c, ha₄c, h12, h34, rfl⟩
    · intro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ _ ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> simp [heq]
  rw [Finset.card_product, card_orderedPairs, card_orderedPairs] at hle
  have hbi : (I.biUnion (cutDiffSet A c)).card ≤ I.card * A_L.card := by
    calc (I.biUnion (cutDiffSet A c)).card
      _ ≤ ∑ x ∈ I, (cutDiffSet A c x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ I, A_L.card := by
          apply Finset.sum_le_sum
          intro x _
          exact hA.card_cutDiffSet_le_left c x
      _ = I.card * A_L.card := by simp
  have hI : I.card = N - 3 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  rw [hI] at hbi
  exact hle.trans hbi

theorem IsBSet.cut_choose_two_mul_choose_two_le_right {N c : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ N) :
    (A.filter (· ≤ c)).card.choose 2 * (A.filter (c < ·)).card.choose 2 ≤
      (N - 3) * (A.filter (c < ·)).card := by
  let A_L := A.filter (· ≤ c)
  let A_R := A.filter (c < ·)
  let I : Finset ℤ := Icc (2 - (c : ℤ)) ((N : ℤ) - c - 2)
  have hle : ((orderedPairs A_L) ×ˢ (orderedPairs A_R)).card ≤ (I.biUnion (cutDiffSet A c)).card := by
    apply Finset.card_le_card_of_injOn (fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2))
    · intro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ hp
      rw [Finset.mem_coe, Finset.mem_product, mem_orderedPairs, mem_orderedPairs,
          Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hp
      rcases hp with ⟨⟨⟨ha₁, ha₁c⟩, ⟨ha₂, ha₂c⟩, h12⟩, ⟨⟨ha₃, ha₃c⟩, ⟨ha₄, ha₄c⟩, h34⟩⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h4 := Finset.mem_Icc.mp (hAN ha₄)
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨(a₄ : ℤ) - a₃ - (a₂ - a₁), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        omega
      · rw [mem_cutDiffSet]
        exact ⟨ha₁, ha₂, ha₃, ha₄, ha₁c, ha₂c, ha₃c, ha₄c, h12, h34, rfl⟩
    · intro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ _ ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> simp [heq]
  rw [Finset.card_product, card_orderedPairs, card_orderedPairs] at hle
  have hbi : (I.biUnion (cutDiffSet A c)).card ≤ I.card * A_R.card := by
    calc (I.biUnion (cutDiffSet A c)).card
      _ ≤ ∑ x ∈ I, (cutDiffSet A c x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ I, A_R.card := by
          apply Finset.sum_le_sum
          intro x _
          exact hA.card_cutDiffSet_le_right c x
      _ = I.card * A_R.card := by simp
  have hI : I.card = N - 3 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  rw [hI] at hbi
  exact hle.trans hbi

/-- The subset of `s21Triples A` whose value `a₁ + a₂ - a₃` lies in `Icc 1 N`. -/
def s21InIcc (A : Finset ℕ) (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (s21Triples A).filter (fun t ↦ t.2.2 + 1 ≤ t.1 + t.2.1 ∧ t.1 + t.2.1 ≤ t.2.2 + N)

@[simp]
lemma mem_s21InIcc {A : Finset ℕ} {N a₁ a₂ a₃ : ℕ} :
    (a₁, a₂, a₃) ∈ s21InIcc A N ↔
      (a₁, a₂, a₃) ∈ s21Triples A ∧ a₃ + 1 ≤ a₁ + a₂ ∧ a₁ + a₂ ≤ a₃ + N := by
  simp [s21InIcc, and_assoc]

/-- For any $B_3$ subset `A ⊆ Icc 1 N`, `s21InIcc A N` embeds into `(Icc 1 N) \ A`, yielding
`(s21InIcc A N).card + A.card ≤ N`. -/
theorem IsBSet.card_s21InIcc_add_card_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    (s21InIcc A N).card + A.card ≤ N := by
  have hle : (s21InIcc A N).card ≤ ((Icc 1 N) \ A).card := by
    apply Finset.card_le_card_of_injOn (fun t ↦ t.1 + t.2.1 - t.2.2)
    · intro ⟨a₁, a₂, a₃⟩ ht
      rw [Finset.mem_coe, mem_s21InIcc] at ht
      rcases ht with ⟨ht_s21, hlo, hhi⟩
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hmem
      exact hA.s21_not_mem ht_s21 hmem (by omega)
    · intro ⟨a₁, a₂, a₃⟩ ht ⟨b₁, b₂, b₃⟩ hs heq
      rw [Finset.mem_coe, mem_s21InIcc] at ht hs
      dsimp only at heq
      have h := hA.s21_injective ht.1 hs.1 (by omega)
      ext <;> simp [h.1, h.2.1, h.2.2]
  have hsdiff : ((Icc 1 N) \ A).card + A.card = (Icc 1 N).card :=
    Finset.card_sdiff_add_card_eq_card hAN
  rw [Nat.card_Icc] at hsdiff
  omega

/-- Combining `S_mid` (`(#A).choose 3` elements in `s21InIcc A N`) with the `S_low^+ ⊔ S_high^-`
elements produced by `orderedQuadruples A` yields
`#A * (#A).choose 3 + (#A).choose 4 + #A * #A ≤ #A * N`. -/
theorem IsBSet.card_mul_choose_three_add_choose_four_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    A.card * A.card.choose 3 + A.card.choose 4 + A.card * A.card ≤ A.card * N := by
  let S_mid := (s21InIcc A N).filter (fun t ↦ t.1 < t.2.2 ∧ t.2.2 < t.2.1)
  let S_ext := (s21InIcc A N) \ S_mid
  have h_part : S_ext.card + S_mid.card = (s21InIcc A N).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have h_mid : A.card.choose 3 ≤ S_mid.card := by
    rw [← card_orderedTriples]
    apply Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.2, t.2.1))
    · intro ⟨a₁, a₂, a₃⟩ ht
      rw [Finset.mem_coe, mem_orderedTriples] at ht
      rcases ht with ⟨ha₁, ha₂, ha₃, h12, h23⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h3 := Finset.mem_Icc.mp (hAN ha₃)
      rw [Finset.mem_coe, Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
      dsimp only
      refine ⟨⟨⟨ha₁, ha₃, ha₂, by omega, by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
    · intro ⟨a₁, a₂, a₃⟩ _ ⟨b₁, b₂, b₃⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> simp [heq]
  have h_ext : A.card.choose 4 ≤ S_ext.card * A.card := by
    rw [← card_orderedQuadruples, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun q ↦
      if q.2.1 - q.1 < q.2.2.2 - q.2.2.1 then ((q.2.1, q.2.2.1, q.1), q.2.2.2)
      else ((q.2.1, q.2.2.1, q.2.2.2), q.1))
    · intro ⟨a₁, a₂, a₃, a₄⟩ hq
      rw [Finset.mem_coe, mem_orderedQuadruples] at hq
      rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h4 := Finset.mem_Icc.mp (hAN ha₄)
      rw [Finset.mem_coe, Finset.mem_product]
      dsimp only
      split_ifs with hlt
      · refine ⟨?_, ha₄⟩
        rw [Finset.mem_sdiff, Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
        dsimp only
        refine ⟨⟨⟨ha₂, ha₃, ha₁, h23, by omega, by omega⟩, by omega, by omega⟩, by omega⟩
      · have hgt : a₄ - a₃ < a₂ - a₁ := by
          have hne := hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ ha₁ ha₁ h12 h23 h34
          omega
        refine ⟨?_, ha₁⟩
        rw [Finset.mem_sdiff, Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
        dsimp only
        refine ⟨⟨⟨ha₂, ha₃, ha₄, h23, by omega, by omega⟩, by omega, by omega⟩, by omega⟩
    · intro ⟨a₁, a₂, a₃, a₄⟩ hq ⟨b₁, b₂, b₃, b₄⟩ hp heq
      rw [Finset.mem_coe, mem_orderedQuadruples] at hq hp
      rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, ha12, ha23, ha34⟩
      rcases hp with ⟨hb₁, hb₂, hb₃, hb₄, hb12, hb23, hb34⟩
      dsimp only at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
        (ext <;> simp <;> omega)
  have h_tot := hA.card_s21InIcc_add_card_le hAN
  have h_mul : A.card * ((s21InIcc A N).card + A.card) ≤ A.card * N :=
    Nat.mul_le_mul_left A.card h_tot
  nlinarith

theorem maxBSetCard_mul_choose_three_add_choose_four_le (N : ℕ) :
    maxBSetCard N 3 * (maxBSetCard N 3).choose 3 +
      (maxBSetCard N 3).choose 4 +
      maxBSetCard N 3 * maxBSetCard N 3 ≤
      maxBSetCard N 3 * N := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_eq_maxBSetCard N (by decide : 0 < 3)
  rw [← hcard]
  exact hA.card_mul_choose_three_add_choose_four_le hAN

lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  have h := Nat.choose_succ_right_eq k 1
  simp only [Nat.choose_one_right] at h
  linarith

lemma six_mul_choose_three (k : ℕ) : 6 * k.choose 3 = k * (k - 1) * (k - 2) := by
  have h2 := two_mul_choose_two k
  have h3 := Nat.choose_succ_right_eq k 2
  nlinarith

lemma twenty_four_mul_choose_four (k : ℕ) :
    24 * k.choose 4 = k * (k - 1) * (k - 2) * (k - 3) := by
  have h3 := six_mul_choose_three k
  have h4 := Nat.choose_succ_right_eq k 3
  nlinarith

theorem maxBSetCard_cubic_le (N : ℕ) :
    maxBSetCard N 3 * (maxBSetCard N 3 - 1) * (maxBSetCard N 3 - 2) +
      6 * maxBSetCard N 3 ≤ 6 * N := by
  have h := choose_three_add_maxBSetCard_le N
  have h3 := six_mul_choose_three (maxBSetCard N 3)
  linarith

theorem five_mul_maxBSetCard_cubic_le (N : ℕ) :
    5 * (maxBSetCard N 3 - 1) * (maxBSetCard N 3 - 2) * (maxBSetCard N 3 - 3) +
      12 * (maxBSetCard N 3 - 1) * (maxBSetCard N 3 - 2) +
      24 * maxBSetCard N 3 ≤ 24 * N := by
  set k := maxBSetCard N 3
  rcases eq_or_ne k 0 with hk0 | hk_pos
  · simp [hk0]
  · have h := maxBSetCard_mul_choose_three_add_choose_four_le N
    have h3 := six_mul_choose_three k
    have h4 := twenty_four_mul_choose_four k
    have h4' : 4 * k.choose 4 = (k - 3) * k.choose 3 := by
      have := Nat.choose_succ_right_eq k 3
      linarith
    have h_ident : 6 * k * (k - 1) * (k - 2) =
        6 * (k - 1) * (k - 2) * (k - 3) + 18 * (k - 1) * (k - 2) := by
      rcases (by omega : k ≤ 2 ∨ 3 ≤ k) with hk2 | hk3
      · interval_cases k <;> rfl
      · zify [hk3]
        ring
    have h_mul : k * (5 * (k - 1) * (k - 2) * (k - 3) + 12 * (k - 1) * (k - 2) + 24 * k) ≤
        k * (24 * N) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left h_mul (by omega)

/-- Cut-refined `s21InIcc` bound: for any threshold `c : ℕ` splitting `A` into
`A_L = A.filter (· ≤ c)` and `A_R = A.filter (c < ·)`, every quadruple in
`orderedQuadruples A \ (orderedQuadruples A_L ∪ orderedQuadruples A_R)` maps into
`(S_high^- ×ˢ A_R) ⊔ (S_low^+ ×ˢ A_L)`, yielding
`(#A).choose 4 ≤ (#A_L).choose 4 + (#A_R).choose 4 + (N - #A - (#A).choose 3) * max (#A_L) (#A_R)`. -/
theorem IsBSet.cut_s21InIcc_choose_four_le {N c : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    let A_L := A.filter (· ≤ c)
    let A_R := A.filter (c < ·)
    let m := max A_L.card A_R.card
    A.card.choose 4 + m * A.card.choose 3 + m * A.card ≤
      A_L.card.choose 4 + A_R.card.choose 4 + m * N := by
  intro A_L A_R m
  let S_mid := (s21InIcc A N).filter (fun t ↦ t.1 < t.2.2 ∧ t.2.2 < t.2.1)
  let S_high := (s21InIcc A N).filter (fun t ↦ t.2.2 < t.1 ∧ t.1 < t.2.1)
  let S_low := (s21InIcc A N).filter (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  have h_disj_mid_high : Disjoint S_mid S_high := by
    rw [Finset.disjoint_filter]
    intro ⟨a₁, a₂, a₃⟩ _ h1 h2
    omega
  have h_disj_mid_low : Disjoint S_mid S_low := by
    rw [Finset.disjoint_filter]
    intro ⟨a₁, a₂, a₃⟩ _ h1 h2
    omega
  have h_disj_high_low : Disjoint S_high S_low := by
    rw [Finset.disjoint_filter]
    intro ⟨a₁, a₂, a₃⟩ _ h1 h2
    omega
  have h_union_sub : (S_mid ∪ S_high) ∪ S_low ⊆ s21InIcc A N :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have h_three_parts : S_mid.card + S_high.card + S_low.card ≤ (s21InIcc A N).card := by
    have h1 := Finset.card_le_card h_union_sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h_disj_mid_low, h_disj_high_low⟩),
        Finset.card_union_of_disjoint h_disj_mid_high] at h1
    exact h1
  have h_mid : A.card.choose 3 ≤ S_mid.card := by
    rw [← card_orderedTriples]
    apply Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.2, t.2.1))
    · intro ⟨a₁, a₂, a₃⟩ ht
      rw [Finset.mem_coe, mem_orderedTriples] at ht
      rcases ht with ⟨ha₁, ha₂, ha₃, h12, h23⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h3 := Finset.mem_Icc.mp (hAN ha₃)
      rw [Finset.mem_coe, Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
      dsimp only
      refine ⟨⟨⟨ha₁, ha₃, ha₂, by omega, by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
    · intro ⟨a₁, a₂, a₃⟩ _ ⟨b₁, b₂, b₃⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> simp [heq]
  let Q_cross := (orderedQuadruples A).filter (fun q ↦ q.1 ≤ c ∧ c < q.2.2.2)
  have h_quad_union : orderedQuadruples A ⊆
      (orderedQuadruples A_L ∪ orderedQuadruples A_R) ∪ Q_cross := by
    intro ⟨a₁, a₂, a₃, a₄⟩ hq
    rw [mem_orderedQuadruples] at hq
    rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩
    simp only [Q_cross, A_L, A_R, Finset.mem_union, Finset.mem_filter, mem_orderedQuadruples]
    rcases le_or_gt a₄ c with ha₄c | ha₄c
    · left; left
      exact ⟨⟨ha₁, by omega⟩, ⟨ha₂, by omega⟩, ⟨ha₃, by omega⟩, ⟨ha₄, ha₄c⟩, h12, h23, h34⟩
    · rcases le_or_gt a₁ c with ha₁c | ha₁c
      · right
        exact ⟨⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩, ha₁c, ha₄c⟩
      · left; right
        exact ⟨⟨ha₁, ha₁c⟩, ⟨ha₂, by omega⟩, ⟨ha₃, by omega⟩, ⟨ha₄, ha₄c⟩, h12, h23, h34⟩
  have h_quad_card : A.card.choose 4 ≤ A_L.card.choose 4 + A_R.card.choose 4 + Q_cross.card := by
    rw [← card_orderedQuadruples A, ← card_orderedQuadruples A_L, ← card_orderedQuadruples A_R]
    calc (orderedQuadruples A).card
      _ ≤ ((orderedQuadruples A_L ∪ orderedQuadruples A_R) ∪ Q_cross).card :=
          Finset.card_le_card h_quad_union
      _ ≤ (orderedQuadruples A_L ∪ orderedQuadruples A_R).card + Q_cross.card :=
          Finset.card_union_le _ _
      _ ≤ (orderedQuadruples A_L).card + (orderedQuadruples A_R).card + Q_cross.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  have h_cross_le : Q_cross.card ≤ (S_high ×ˢ A_R ∪ S_low ×ˢ A_L).card := by
    apply Finset.card_le_card_of_injOn (fun q ↦
      if q.2.1 - q.1 < q.2.2.2 - q.2.2.1 then ((q.2.1, q.2.2.1, q.1), q.2.2.2)
      else ((q.2.1, q.2.2.1, q.2.2.2), q.1))
    · intro ⟨a₁, a₂, a₃, a₄⟩ hq
      rw [Finset.mem_coe, Finset.mem_filter, mem_orderedQuadruples] at hq
      rcases hq with ⟨⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩, ha₁c, ha₄c⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h4 := Finset.mem_Icc.mp (hAN ha₄)
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_product]
      dsimp only
      split_ifs with hlt
      · left
        refine ⟨?_, Finset.mem_filter.mpr ⟨ha₄, ha₄c⟩⟩
        rw [Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
        dsimp only
        refine ⟨⟨⟨ha₂, ha₃, ha₁, h23, by omega, by omega⟩, by omega, by omega⟩, by omega, h23⟩
      · have hgt : a₄ - a₃ < a₂ - a₁ := by
          have hne := hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ ha₁ ha₁ h12 h23 h34
          omega
        right
        refine ⟨?_, Finset.mem_filter.mpr ⟨ha₁, ha₁c⟩⟩
        rw [Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
        dsimp only
        refine ⟨⟨⟨ha₂, ha₃, ha₄, h23, by omega, by omega⟩, by omega, by omega⟩, h23, h34⟩
    · intro ⟨a₁, a₂, a₃, a₄⟩ hq ⟨b₁, b₂, b₃, b₄⟩ hp heq
      rw [Finset.mem_coe, Finset.mem_filter, mem_orderedQuadruples] at hq hp
      rcases hq with ⟨⟨ha₁, ha₂, ha₃, ha₄, ha12, ha23, ha34⟩, _⟩
      rcases hp with ⟨⟨hb₁, hb₂, hb₃, hb₄, hb12, hb23, hb34⟩, _⟩
      dsimp only at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
        (ext <;> simp <;> omega)
  have h_prod_card : (S_high ×ˢ A_R ∪ S_low ×ˢ A_L).card ≤ (S_high.card + S_low.card) * m := by
    have hL : A_L.card ≤ m := le_max_left _ _
    have hR : A_R.card ≤ m := le_max_right _ _
    calc (S_high ×ˢ A_R ∪ S_low ×ˢ A_L).card
      _ ≤ (S_high ×ˢ A_R).card + (S_low ×ˢ A_L).card := Finset.card_union_le _ _
      _ = S_high.card * A_R.card + S_low.card * A_L.card := by
          rw [Finset.card_product, Finset.card_product]
      _ ≤ S_high.card * m + S_low.card * m :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hR) (Nat.mul_le_mul_left _ hL)
      _ = (S_high.card + S_low.card) * m := by rw [add_mul]
  have h_tot := hA.card_s21InIcc_add_card_le hAN
  have h_mul : ((s21InIcc A N).card + A.card) * m ≤ N * m :=
    Nat.mul_le_mul_right m h_tot
  nlinarith

/-- The finset of pairs `(a₁, a₂)` of distinct elements in `A` such that `2 * a₁ - a₂ ∈ Icc 1 N`. -/
def twoASubAInIcc (A : Finset ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2 ∧ p.2 + 1 ≤ 2 * p.1 ∧ 2 * p.1 ≤ p.2 + N)

@[simp]
lemma mem_twoASubAInIcc {A : Finset ℕ} {N a₁ a₂ : ℕ} :
    (a₁, a₂) ∈ twoASubAInIcc A N ↔
      a₁ ∈ A ∧ a₂ ∈ A ∧ a₁ ≠ a₂ ∧ a₂ + 1 ≤ 2 * a₁ ∧ 2 * a₁ ≤ a₂ + N := by
  simp [twoASubAInIcc, and_assoc]

lemma IsBSet.twoASubA_injective {A : Finset ℕ} (hA : IsBSet 3 A)
    {N a₁ a₂ b₁ b₂ : ℕ}
    (ha : (a₁, a₂) ∈ twoASubAInIcc A N) (hb : (b₁, b₂) ∈ twoASubAInIcc A N)
    (heq : 2 * a₁ - a₂ = 2 * b₁ - b₂) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  rw [mem_twoASubAInIcc] at ha hb
  rcases ha with ⟨ha₁, ha₂, hne_a, hlo_a, hhi_a⟩
  rcases hb with ⟨hb₁, hb₂, hne_b, hlo_b, hhi_b⟩
  have hsum : a₁ + a₁ + b₂ = b₁ + b₁ + a₂ := by omega
  have hm := hA.eq_of_sum_three_eq ha₁ ha₁ hb₂ hb₁ hb₁ ha₂ hsum
  have ha₁_mem : a₁ ∈ ({b₁, b₁, a₂} : Multiset ℕ) := by rw [← hm]; simp
  have hb₁_mem : b₁ ∈ ({a₁, a₁, b₂} : Multiset ℕ) := by rw [hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem hb₁_mem
  rcases ha₁_mem with h1 | h1 | h1 <;> rcases hb₁_mem with h2 | h2 | h2 <;> omega

lemma IsBSet.twoASubA_not_mem {A : Finset ℕ} (hA : IsBSet 3 A)
    {N a₁ a₂ b : ℕ} (ha : (a₁, a₂) ∈ twoASubAInIcc A N) (hb : b ∈ A) :
    2 * a₁ - a₂ ≠ b := by
  intro heq
  rw [mem_twoASubAInIcc] at ha
  rcases ha with ⟨ha₁, ha₂, hne_a, hlo_a, _⟩
  have hsum : a₁ + a₁ + b = a₂ + b + b := by omega
  have hm := hA.eq_of_sum_three_eq ha₁ ha₁ hb ha₂ hb hb hsum
  have ha₁_mem : a₁ ∈ ({a₂, b, b} : Multiset ℕ) := by rw [← hm]; simp
  have ha₂_mem : a₂ ∈ ({a₁, a₁, b} : Multiset ℕ) := by rw [hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem ha₂_mem
  rcases ha₁_mem with h1 | h1 | h1 <;> rcases ha₂_mem with h2 | h2 | h2 <;> omega

lemma IsBSet.s21_ne_twoASubA {A : Finset ℕ} (hA : IsBSet 3 A)
    {N a₁ a₂ a₃ b₁ b₂ : ℕ}
    (ha : (a₁, a₂, a₃) ∈ s21InIcc A N) (hb : (b₁, b₂) ∈ twoASubAInIcc A N) :
    a₁ + a₂ - a₃ ≠ 2 * b₁ - b₂ := by
  intro heq
  rw [mem_s21InIcc, mem_s21Triples] at ha
  rw [mem_twoASubAInIcc] at hb
  rcases ha with ⟨⟨ha₁, ha₂, ha₃, ha12, ha31, ha32⟩, hlo_a, _⟩
  rcases hb with ⟨hb₁, hb₂, hne_b, hlo_b, _⟩
  have hsum : a₁ + a₂ + b₂ = b₁ + b₁ + a₃ := by omega
  have hm := hA.eq_of_sum_three_eq ha₁ ha₂ hb₂ hb₁ hb₁ ha₃ hsum
  have ha₁_mem : a₁ ∈ ({b₁, b₁, a₃} : Multiset ℕ) := by rw [← hm]; simp
  have ha₂_mem : a₂ ∈ ({b₁, b₁, a₃} : Multiset ℕ) := by rw [← hm]; simp
  have hb₂_mem : b₂ ∈ ({b₁, b₁, a₃} : Multiset ℕ) := by rw [← hm]; simp
  have ha₃_mem : a₃ ∈ ({a₁, a₂, b₂} : Multiset ℕ) := by rw [hm]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem ha₂_mem hb₂_mem ha₃_mem
  rcases ha₁_mem with h1 | h1 | h1 <;> rcases ha₂_mem with h2 | h2 | h2 <;>
    rcases hb₂_mem with h3 | h3 | h3 <;> rcases ha₃_mem with h4 | h4 | h4 <;> omega

/-- The images of `s21InIcc A N`, `twoASubAInIcc A N`, and `A` inside `Icc 1 N` are pairwise
disjoint, yielding `(s21InIcc A N).card + (twoASubAInIcc A N).card + A.card ≤ N`. -/
theorem IsBSet.card_s21InIcc_add_card_twoASubAInIcc_add_card_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    (s21InIcc A N).card + (twoASubAInIcc A N).card + A.card ≤ N := by
  let I_s21 := (s21InIcc A N).image (fun t ↦ t.1 + t.2.1 - t.2.2)
  let I_2a := (twoASubAInIcc A N).image (fun p ↦ 2 * p.1 - p.2)
  have h_card_s21 : I_s21.card = (s21InIcc A N).card := by
    apply Finset.card_image_of_injOn
    intro ⟨a₁, a₂, a₃⟩ ht ⟨b₁, b₂, b₃⟩ hs heq
    rw [Finset.mem_coe, mem_s21InIcc] at ht hs
    dsimp only at heq
    have h := hA.s21_injective ht.1 hs.1 (by omega)
    ext <;> simp [h.1, h.2.1, h.2.2]
  have h_card_2a : I_2a.card = (twoASubAInIcc A N).card := by
    apply Finset.card_image_of_injOn
    intro ⟨a₁, a₂⟩ hp ⟨b₁, b₂⟩ hq heq
    rw [Finset.mem_coe] at hp hq
    dsimp only at heq
    have h := hA.twoASubA_injective hp hq heq
    ext <;> simp [h.1, h.2]
  have h_disj_s21_2a : Disjoint I_s21 I_2a := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨⟨a₁, a₂, a₃⟩, ht, rfl⟩
    rcases hx₂ with ⟨⟨b₁, b₂⟩, hp, heq⟩
    exact hA.s21_ne_twoASubA ht hp heq.symm
  have h_sub : I_s21 ∪ I_2a ⊆ (Icc 1 N) \ A := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rw [Finset.mem_sdiff, Finset.mem_Icc]
    rcases hx with ⟨⟨a₁, a₂, a₃⟩, ht, rfl⟩ | ⟨⟨b₁, b₂⟩, hp, rfl⟩
    · rw [mem_s21InIcc] at ht
      rcases ht with ⟨ht_s21, hlo, hhi⟩
      dsimp only
      refine ⟨⟨by omega, by omega⟩, fun hmem ↦ hA.s21_not_mem ht_s21 hmem (by omega)⟩
    · have hp' := mem_twoASubAInIcc.mp hp
      rcases hp' with ⟨_, _, _, hlo, hhi⟩
      dsimp only
      refine ⟨⟨by omega, by omega⟩, fun hmem ↦ hA.twoASubA_not_mem hp hmem rfl⟩
  have h_union_le : I_s21.card + I_2a.card ≤ ((Icc 1 N) \ A).card := by
    rw [← Finset.card_union_of_disjoint h_disj_s21_2a]
    exact Finset.card_le_card h_sub
  have hsdiff : ((Icc 1 N) \ A).card + A.card = (Icc 1 N).card :=
    Finset.card_sdiff_add_card_eq_card hAN
  rw [Nat.card_Icc] at hsdiff
  omega

/-- Every ordered triple `(a₁, a₂, a₃) ∈ orderedTriples A` maps injectively into
`(twoASubAInIcc A N) ×ˢ A` according to whether `a₂ - a₁ < a₃ - a₂` or `a₃ - a₂ < a₂ - a₁`,
yielding `(#A).choose 3 ≤ #(twoASubAInIcc A N) * #A`. -/
theorem IsBSet.choose_three_le_card_twoASubAInIcc_mul_card {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    A.card.choose 3 ≤ (twoASubAInIcc A N).card * A.card := by
  rw [← card_orderedTriples, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun t ↦
    if t.2.1 - t.1 < t.2.2 - t.2.1 then ((t.2.1, t.1), t.2.2)
    else ((t.2.1, t.2.2), t.1))
  · intro ⟨a₁, a₂, a₃⟩ ht
    rw [Finset.mem_coe, mem_orderedTriples] at ht
    rcases ht with ⟨ha₁, ha₂, ha₃, h12, h23⟩
    have h1 := Finset.mem_Icc.mp (hAN ha₁)
    have h3 := Finset.mem_Icc.mp (hAN ha₃)
    rw [Finset.mem_coe, Finset.mem_product, mem_twoASubAInIcc]
    dsimp only
    split_ifs with hlt
    · exact ⟨⟨ha₂, ha₁, by omega, by omega, by omega⟩, ha₃⟩
    · have hne : a₂ - a₁ ≠ a₃ - a₂ := by
        intro heq
        have h := hA.diff_injective ha₁ ha₂ ha₂ ha₃ h12 h23 heq
        omega
      exact ⟨⟨ha₂, ha₃, by omega, by omega, by omega⟩, ha₁⟩
  · intro ⟨a₁, a₂, a₃⟩ ht ⟨b₁, b₂, b₃⟩ hs heq
    rw [Finset.mem_coe, mem_orderedTriples] at ht hs
    rcases ht with ⟨ha₁, ha₂, ha₃, ha12, ha23⟩
    rcases hs with ⟨hb₁, hb₂, hb₃, hb12, hb23⟩
    dsimp only at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
      (ext <;> simp <;> omega)

/-- Combining `S_mid`, `S_low^+ ⊔ S_high^-`, `twoASubAInIcc A N`, and `A` inside `Icc 1 N`
yields `#A * (#A).choose 3 + (#A).choose 4 + (#A).choose 3 + #A * #A ≤ #A * N`. -/
theorem IsBSet.card_mul_choose_three_add_choose_four_add_choose_three_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    A.card * A.card.choose 3 + A.card.choose 4 + A.card.choose 3 + A.card * A.card ≤
      A.card * N := by
  let S_mid := (s21InIcc A N).filter (fun t ↦ t.1 < t.2.2 ∧ t.2.2 < t.2.1)
  let S_ext := (s21InIcc A N) \ S_mid
  have h_part : S_ext.card + S_mid.card = (s21InIcc A N).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have h_mid : A.card.choose 3 ≤ S_mid.card := by
    rw [← card_orderedTriples]
    apply Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.2, t.2.1))
    · intro ⟨a₁, a₂, a₃⟩ ht
      rw [Finset.mem_coe, mem_orderedTriples] at ht
      rcases ht with ⟨ha₁, ha₂, ha₃, h12, h23⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h3 := Finset.mem_Icc.mp (hAN ha₃)
      rw [Finset.mem_coe, Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
      dsimp only
      refine ⟨⟨⟨ha₁, ha₃, ha₂, by omega, by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
    · intro ⟨a₁, a₂, a₃⟩ _ ⟨b₁, b₂, b₃⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> simp [heq]
  have h_ext : A.card.choose 4 ≤ S_ext.card * A.card := by
    rw [← card_orderedQuadruples, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun q ↦
      if q.2.1 - q.1 < q.2.2.2 - q.2.2.1 then ((q.2.1, q.2.2.1, q.1), q.2.2.2)
      else ((q.2.1, q.2.2.1, q.2.2.2), q.1))
    · intro ⟨a₁, a₂, a₃, a₄⟩ hq
      rw [Finset.mem_coe, mem_orderedQuadruples] at hq
      rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h4 := Finset.mem_Icc.mp (hAN ha₄)
      rw [Finset.mem_coe, Finset.mem_product]
      dsimp only
      split_ifs with hlt
      · refine ⟨?_, ha₄⟩
        rw [Finset.mem_sdiff, Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
        dsimp only
        refine ⟨⟨⟨ha₂, ha₃, ha₁, h23, by omega, by omega⟩, by omega, by omega⟩, by omega⟩
      · have hgt : a₄ - a₃ < a₂ - a₁ := by
          have hne := hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ ha₁ ha₁ h12 h23 h34
          omega
        refine ⟨?_, ha₁⟩
        rw [Finset.mem_sdiff, Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
        dsimp only
        refine ⟨⟨⟨ha₂, ha₃, ha₄, h23, by omega, by omega⟩, by omega, by omega⟩, by omega⟩
    · intro ⟨a₁, a₂, a₃, a₄⟩ hq ⟨b₁, b₂, b₃, b₄⟩ hp heq
      rw [Finset.mem_coe, mem_orderedQuadruples] at hq hp
      rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, ha12, ha23, ha34⟩
      rcases hp with ⟨hb₁, hb₂, hb₃, hb₄, hb12, hb23, hb34⟩
      dsimp only at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
        (ext <;> simp <;> omega)
  have h_2a := hA.choose_three_le_card_twoASubAInIcc_mul_card hAN
  have h_tot := hA.card_s21InIcc_add_card_twoASubAInIcc_add_card_le hAN
  have h_mul : A.card * ((s21InIcc A N).card + (twoASubAInIcc A N).card + A.card) ≤ A.card * N :=
    Nat.mul_le_mul_left A.card h_tot
  nlinarith

theorem maxBSetCard_mul_choose_three_add_choose_four_add_choose_three_le (N : ℕ) :
    maxBSetCard N 3 * (maxBSetCard N 3).choose 3 + (maxBSetCard N 3).choose 4 +
      (maxBSetCard N 3).choose 3 + maxBSetCard N 3 * maxBSetCard N 3 ≤
      maxBSetCard N 3 * N := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_eq_maxBSetCard N (by decide : 0 < 3)
  rw [← hcard]
  exact hA.card_mul_choose_three_add_choose_four_add_choose_three_le hAN

lemma filter_le_add_filter_gt_card (A : Finset ℕ) (c : ℕ) :
    (A.filter (· ≤ c)).card + (A.filter (c < ·)).card = A.card := by
  have h_disj : Disjoint (A.filter (· ≤ c)) (A.filter (c < ·)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  have h_union : A.filter (· ≤ c) ∪ A.filter (c < ·) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (le_or_gt x c).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
  rw [← Finset.card_union_of_disjoint h_disj, h_union]

lemma exists_cut_mem_card_eq : ∀ n (A : Finset ℕ) {r : ℕ},
    A.card = n → 0 < r → r ≤ n →
    ∃ c ∈ A, (A.filter (· ≤ c)).card = r ∧ (A.filter (c < ·)).card = n - r
  | 0, _, _, _, hr0, hr => by omega
  | n + 1, A, r, hcard, hr0, hr => by
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    rcases eq_or_lt_of_le hr with rfl | hlt
    · refine ⟨A.max' hne, A.max'_mem hne, ?_, ?_⟩
      · have h_eq : A.filter (· ≤ A.max' hne) = A :=
          Finset.filter_eq_self.mpr (fun x hx ↦ A.le_max' x hx)
        rw [h_eq, hcard]
      · have h_sum := filter_le_add_filter_gt_card A (A.max' hne)
        have h_eq : A.filter (· ≤ A.max' hne) = A :=
          Finset.filter_eq_self.mpr (fun x hx ↦ A.le_max' x hx)
        rw [h_eq, hcard] at h_sum
        omega
    · let m := A.max' hne
      have hm : m ∈ A := A.max'_mem hne
      let A' := A.erase m
      have hcard' : A'.card = n := by
        rw [Finset.card_erase_of_mem hm, hcard]
        rfl
      obtain ⟨c, hcA', hle', _⟩ :=
        exists_cut_mem_card_eq n A' hcard' hr0 (by omega)
      have hc_ne : c ≠ m := (Finset.mem_erase.mp hcA').1
      have hcA : c ∈ A := (Finset.mem_erase.mp hcA').2
      have hcm : c < m := lt_of_le_of_ne (A.le_max' c hcA) hc_ne
      have h_filt : A.filter (· ≤ c) = A'.filter (· ≤ c) := by
        ext x
        simp only [A', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxA, hxc⟩
          exact ⟨⟨by omega, hxA⟩, hxc⟩
        · rintro ⟨⟨_, hxA⟩, hxc⟩
          exact ⟨hxA, hxc⟩
      have h_sum := filter_le_add_filter_gt_card A c
      refine ⟨c, hcA, ?_, ?_⟩
      · rw [h_filt, hle']
      · rw [h_filt, hle', hcard] at h_sum
        omega

lemma exists_cut_card_eq {N : ℕ} {A : Finset ℕ} (hAN : A ⊆ Icc 1 N)
    {r : ℕ} (hr : r ≤ A.card) :
    ∃ c, (A.filter (· ≤ c)).card = r ∧ (A.filter (c < ·)).card = A.card - r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · refine ⟨0, ?_, ?_⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      have := (Finset.mem_Icc.mp (hAN hx)).1
      omega
    · have h_sum := filter_le_add_filter_gt_card A 0
      have h0 : (A.filter (· ≤ 0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        have := (Finset.mem_Icc.mp (hAN hx)).1
        omega
      omega
  · obtain ⟨c, _, h1, h2⟩ := exists_cut_mem_card_eq A.card A rfl (by omega) hr
    exact ⟨c, h1, h2⟩

theorem IsBSet.split_choose_four_le {N r : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) (hr : r ≤ A.card) :
    let m := max r (A.card - r)
    A.card.choose 4 + m * A.card.choose 3 + m * A.card ≤
      r.choose 4 + (A.card - r).choose 4 + m * N := by
  obtain ⟨c, hL, hR⟩ := exists_cut_card_eq hAN hr
  have h := hA.cut_s21InIcc_choose_four_le (c := c) hAN
  dsimp only at h ⊢
  rw [hL, hR] at h
  exact h

theorem maxBSetCard_split_choose_four_le (N r : ℕ) (hr : r ≤ maxBSetCard N 3) :
    let k := maxBSetCard N 3
    let m := max r (k - r)
    k.choose 4 + m * k.choose 3 + m * k ≤
      r.choose 4 + (k - r).choose 4 + m * N := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_eq_maxBSetCard N (by decide : 0 < 3)
  dsimp only
  rw [← hcard] at hr ⊢
  exact hA.split_choose_four_le hAN hr

theorem maxBSetCard_half_split_choose_four_le (N : ℕ) :
    let k := maxBSetCard N 3
    let r := k / 2
    let m := k - r
    k.choose 4 + m * k.choose 3 + m * k ≤
      r.choose 4 + m.choose 4 + m * N := by
  dsimp only
  have h := maxBSetCard_split_choose_four_le N (maxBSetCard N 3 / 2) (Nat.div_le_self _ _)
  dsimp only at h
  have hmax : max (maxBSetCard N 3 / 2) (maxBSetCard N 3 - maxBSetCard N 3 / 2) =
      maxBSetCard N 3 - maxBSetCard N 3 / 2 := by
    apply max_eq_right
    omega
  rw [hmax] at h
  exact h

lemma eight_mul_half_choose_four_le (k : ℕ) :
    8 * ((k / 2).choose 4 + (k - k / 2).choose 4) ≤ k.choose 4 := by
  let r := k / 2
  let m := k - k / 2
  have hr4 := twenty_four_mul_choose_four r
  have hm4 := twenty_four_mul_choose_four m
  have hk4 := twenty_four_mul_choose_four k
  have hr_le : 8 * (24 * r.choose 4) ≤ r * (k - 1) * (k - 2) * (k - 3) := by
    calc 8 * (24 * r.choose 4)
      _ = r * (2 * (r - 1)) * (2 * (r - 2)) * (2 * (r - 3)) := by linarith
      _ ≤ r * (k - 1) * (k - 2) * (k - 3) := by
          apply Nat.mul_le_mul
          · apply Nat.mul_le_mul
            · exact Nat.mul_le_mul_left r (by omega)
            · omega
          · omega
  have hm_le : 8 * (24 * m.choose 4) ≤ m * (k - 1) * (k - 2) * (k - 3) := by
    calc 8 * (24 * m.choose 4)
      _ = m * (2 * (m - 1)) * (2 * (m - 2)) * (2 * (m - 3)) := by linarith
      _ ≤ m * (k - 1) * (k - 2) * (k - 3) := by
          apply Nat.mul_le_mul
          · apply Nat.mul_le_mul
            · exact Nat.mul_le_mul_left m (by omega)
            · omega
          · omega
  have hrm : r + m = k := by omega
  have h_sum : 8 * (24 * r.choose 4) + 8 * (24 * m.choose 4) ≤ 24 * k.choose 4 := by
    calc 8 * (24 * r.choose 4) + 8 * (24 * m.choose 4)
      _ ≤ r * (k - 1) * (k - 2) * (k - 3) + m * (k - 1) * (k - 2) * (k - 3) :=
          Nat.add_le_add hr_le hm_le
      _ = (r + m) * (k - 1) * (k - 2) * (k - 3) := by ring
      _ = 24 * k.choose 4 := by rw [hrm, ← hk4]
  linarith

lemma two_mul_half_sub_two_le (k : ℕ) :
    2 * (k - k / 2) * (k - 2) ≤ k * (k - 1) := by
  rcases (by omega : k < 2 ∨ 2 ≤ k) with hk | hk
  · interval_cases k <;> rfl
  · have hm : 2 * (k - k / 2) ≤ k + 1 := by omega
    have hk1 : 1 ≤ k := by omega
    calc 2 * (k - k / 2) * (k - 2)
      _ ≤ (k + 1) * (k - 2) := Nat.mul_le_mul_right (k - 2) hm
      _ ≤ k * (k - 1) := by
          zify [hk, hk1]
          nlinarith

theorem twenty_three_mul_maxBSetCard_cubic_le (N : ℕ) :
    let k := maxBSetCard N 3
    7 * (k - 2) * (k - 2) * (k - 3) +
      16 * k * (k - 1) * (k - 2) +
      96 * k ≤ 96 * N := by
  dsimp only
  set k := maxBSetCard N 3
  rcases eq_or_ne k 0 with hk0 | hk_pos
  · simp [hk0]
  · let r := k / 2
    let m := k - r
    have hm_pos : 0 < m := by omega
    have h_split : k.choose 4 + m * k.choose 3 + m * k ≤ r.choose 4 + m.choose 4 + m * N :=
      maxBSetCard_half_split_choose_four_le N
    have h_eight : 8 * (r.choose 4 + m.choose 4) ≤ k.choose 4 :=
      eight_mul_half_choose_four_le k
    have h_seven : 7 * k.choose 4 + 8 * m * k.choose 3 + 8 * m * k ≤ 8 * m * N := by
      linarith
    have h3 := six_mul_choose_three k
    have h4 := twenty_four_mul_choose_four k
    have h_low : 2 * m * (k - 2) * (k - 2) * (k - 3) ≤ 24 * k.choose 4 := by
      rw [h4]
      calc 2 * m * (k - 2) * (k - 2) * (k - 3)
        _ ≤ k * (k - 1) * (k - 2) * (k - 3) := by
            apply Nat.mul_le_mul_right (k - 3)
            exact Nat.mul_le_mul_right (k - 2) (two_mul_half_sub_two_le k)
    have h_mul : 2 * m * (7 * (k - 2) * (k - 2) * (k - 3) + 16 * k * (k - 1) * (k - 2) + 96 * k) ≤
        2 * m * (96 * N) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left h_mul (by omega)

/-- Two-cut refinement combining `s21InIcc A N` and `twoASubAInIcc A N`: for any two thresholds
`c₁, c₂ : ℕ`, cutting `Q₁` (`a₂ - a₁ < a₄ - a₃`) and `T₁` (`a₂ - a₁ < a₃ - a₂`) at `c₁` and
cutting `Q₂` (`a₄ - a₃ < a₂ - a₁`) and `T₂` (`a₃ - a₂ < a₂ - a₁`) at `c₂` yields
`(#A).choose 4 + (m + 1) * (#A).choose 3 + m * #A ≤ (#A_L1).choose 4 + (#A_R2).choose 4 + (#A_L1).choose 3 + (#A_R2).choose 3 + m * N`. -/
theorem IsBSet.two_cut_choose_four_le {N c₁ c₂ : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    let A_L1 := A.filter (· ≤ c₁)
    let A_R1 := A.filter (c₁ < ·)
    let A_L2 := A.filter (· ≤ c₂)
    let A_R2 := A.filter (c₂ < ·)
    let m := max A_R1.card A_L2.card
    A.card.choose 4 + (m + 1) * A.card.choose 3 + m * A.card ≤
      A_L1.card.choose 4 + A_R2.card.choose 4 +
        A_L1.card.choose 3 + A_R2.card.choose 3 + m * N := by
  intro A_L1 A_R1 A_L2 A_R2 m
  let S_mid := (s21InIcc A N).filter (fun t ↦ t.1 < t.2.2 ∧ t.2.2 < t.2.1)
  let S_high := (s21InIcc A N).filter (fun t ↦ t.2.2 < t.1 ∧ t.1 < t.2.1)
  let S_low := (s21InIcc A N).filter (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  have h_disj_mid_high : Disjoint S_mid S_high := by
    rw [Finset.disjoint_filter]; intro ⟨a₁, a₂, a₃⟩ _ h1 h2; omega
  have h_disj_mid_low : Disjoint S_mid S_low := by
    rw [Finset.disjoint_filter]; intro ⟨a₁, a₂, a₃⟩ _ h1 h2; omega
  have h_disj_high_low : Disjoint S_high S_low := by
    rw [Finset.disjoint_filter]; intro ⟨a₁, a₂, a₃⟩ _ h1 h2; omega
  have h_union_sub : (S_mid ∪ S_high) ∪ S_low ⊆ s21InIcc A N :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have h_three_parts : S_mid.card + S_high.card + S_low.card ≤ (s21InIcc A N).card := by
    have h1 := Finset.card_le_card h_union_sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h_disj_mid_low, h_disj_high_low⟩),
        Finset.card_union_of_disjoint h_disj_mid_high] at h1
    exact h1
  have h_mid : A.card.choose 3 ≤ S_mid.card := by
    rw [← card_orderedTriples]
    apply Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.2, t.2.1))
    · intro ⟨a₁, a₂, a₃⟩ ht
      rw [Finset.mem_coe, mem_orderedTriples] at ht
      rcases ht with ⟨ha₁, ha₂, ha₃, h12, h23⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h3 := Finset.mem_Icc.mp (hAN ha₃)
      rw [Finset.mem_coe, Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
      dsimp only
      refine ⟨⟨⟨ha₁, ha₃, ha₂, by omega, by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
    · intro ⟨a₁, a₂, a₃⟩ _ ⟨b₁, b₂, b₃⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> simp [heq]
  let Q_cross := (orderedQuadruples A).filter (fun q ↦
    (q.2.1 - q.1 < q.2.2.2 - q.2.2.1 ∧ c₁ < q.2.2.2) ∨
    (¬ (q.2.1 - q.1 < q.2.2.2 - q.2.2.1) ∧ q.1 ≤ c₂))
  have h_quad_union : orderedQuadruples A ⊆
      (orderedQuadruples A_L1 ∪ orderedQuadruples A_R2) ∪ Q_cross := by
    intro ⟨a₁, a₂, a₃, a₄⟩ hq
    rw [mem_orderedQuadruples] at hq
    rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩
    simp only [Q_cross, A_L1, A_R2, Finset.mem_union, Finset.mem_filter, mem_orderedQuadruples]
    by_cases hlt : a₂ - a₁ < a₄ - a₃
    · rcases le_or_gt a₄ c₁ with ha₄c | ha₄c
      · left; left
        exact ⟨⟨ha₁, by omega⟩, ⟨ha₂, by omega⟩, ⟨ha₃, by omega⟩, ⟨ha₄, ha₄c⟩, h12, h23, h34⟩
      · right
        exact ⟨⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩, Or.inl ⟨hlt, ha₄c⟩⟩
    · rcases le_or_gt a₁ c₂ with ha₁c | ha₁c
      · right
        exact ⟨⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩, Or.inr ⟨hlt, ha₁c⟩⟩
      · left; right
        exact ⟨⟨ha₁, ha₁c⟩, ⟨ha₂, by omega⟩, ⟨ha₃, by omega⟩, ⟨ha₄, by omega⟩, h12, h23, h34⟩
  have h_quad_card : A.card.choose 4 ≤ A_L1.card.choose 4 + A_R2.card.choose 4 + Q_cross.card := by
    rw [← card_orderedQuadruples A, ← card_orderedQuadruples A_L1, ← card_orderedQuadruples A_R2]
    calc (orderedQuadruples A).card
      _ ≤ ((orderedQuadruples A_L1 ∪ orderedQuadruples A_R2) ∪ Q_cross).card :=
          Finset.card_le_card h_quad_union
      _ ≤ (orderedQuadruples A_L1 ∪ orderedQuadruples A_R2).card + Q_cross.card :=
          Finset.card_union_le _ _
      _ ≤ (orderedQuadruples A_L1).card + (orderedQuadruples A_R2).card + Q_cross.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  have h_cross_le : Q_cross.card ≤ (S_high ×ˢ A_R1 ∪ S_low ×ˢ A_L2).card := by
    apply Finset.card_le_card_of_injOn (fun q ↦
      if q.2.1 - q.1 < q.2.2.2 - q.2.2.1 then ((q.2.1, q.2.2.1, q.1), q.2.2.2)
      else ((q.2.1, q.2.2.1, q.2.2.2), q.1))
    · intro ⟨a₁, a₂, a₃, a₄⟩ hq
      rw [Finset.mem_coe, Finset.mem_filter, mem_orderedQuadruples] at hq
      rcases hq with ⟨⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩, hcond⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h4 := Finset.mem_Icc.mp (hAN ha₄)
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_product]
      dsimp only
      split_ifs with hlt
      · rcases hcond with ⟨_, ha₄c⟩ | ⟨hnlt, _⟩
        · left
          refine ⟨?_, Finset.mem_filter.mpr ⟨ha₄, ha₄c⟩⟩
          rw [Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
          dsimp only
          refine ⟨⟨⟨ha₂, ha₃, ha₁, h23, by omega, by omega⟩, by omega, by omega⟩, by omega, h23⟩
        · exact False.elim (hnlt hlt)
      · rcases hcond with ⟨hlt', _⟩ | ⟨_, ha₁c⟩
        · exact False.elim (hlt hlt')
        · have hgt : a₄ - a₃ < a₂ - a₁ := by
            have hne := hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ ha₁ ha₁ h12 h23 h34
            omega
          right
          refine ⟨?_, Finset.mem_filter.mpr ⟨ha₁, ha₁c⟩⟩
          rw [Finset.mem_filter, mem_s21InIcc, mem_s21Triples]
          dsimp only
          refine ⟨⟨⟨ha₂, ha₃, ha₄, h23, by omega, by omega⟩, by omega, by omega⟩, h23, h34⟩
    · intro ⟨a₁, a₂, a₃, a₄⟩ hq ⟨b₁, b₂, b₃, b₄⟩ hp heq
      rw [Finset.mem_coe, Finset.mem_filter, mem_orderedQuadruples] at hq hp
      rcases hq with ⟨⟨ha₁, ha₂, ha₃, ha₄, ha12, ha23, ha34⟩, _⟩
      rcases hp with ⟨⟨hb₁, hb₂, hb₃, hb₄, hb12, hb23, hb34⟩, _⟩
      dsimp only at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
        (ext <;> simp <;> omega)
  have h_prod_card : (S_high ×ˢ A_R1 ∪ S_low ×ˢ A_L2).card ≤ (S_high.card + S_low.card) * m := by
    have hR1 : A_R1.card ≤ m := le_max_left _ _
    have hL2 : A_L2.card ≤ m := le_max_right _ _
    calc (S_high ×ˢ A_R1 ∪ S_low ×ˢ A_L2).card
      _ ≤ (S_high ×ˢ A_R1).card + (S_low ×ˢ A_L2).card := Finset.card_union_le _ _
      _ = S_high.card * A_R1.card + S_low.card * A_L2.card := by
          rw [Finset.card_product, Finset.card_product]
      _ ≤ S_high.card * m + S_low.card * m :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hR1) (Nat.mul_le_mul_left _ hL2)
      _ = (S_high.card + S_low.card) * m := by rw [add_mul]
  let P_gt := (twoASubAInIcc A N).filter (fun p ↦ p.2 < p.1)
  let P_lt := (twoASubAInIcc A N).filter (fun p ↦ p.1 < p.2)
  have h_disj_P : Disjoint P_gt P_lt := by
    rw [Finset.disjoint_filter]; intro ⟨a₁, a₂⟩ _ h1 h2; omega
  have h_P_parts : P_gt.card + P_lt.card ≤ (twoASubAInIcc A N).card := by
    rw [← Finset.card_union_of_disjoint h_disj_P]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  let T_cross := (orderedTriples A).filter (fun t ↦
    (t.2.1 - t.1 < t.2.2 - t.2.1 ∧ c₁ < t.2.2) ∨
    (¬ (t.2.1 - t.1 < t.2.2 - t.2.1) ∧ t.1 ≤ c₂))
  have h_trip_union : orderedTriples A ⊆
      (orderedTriples A_L1 ∪ orderedTriples A_R2) ∪ T_cross := by
    intro ⟨a₁, a₂, a₃⟩ ht
    rw [mem_orderedTriples] at ht
    rcases ht with ⟨ha₁, ha₂, ha₃, h12, h23⟩
    simp only [T_cross, A_L1, A_R2, Finset.mem_union, Finset.mem_filter, mem_orderedTriples]
    by_cases hlt : a₂ - a₁ < a₃ - a₂
    · rcases le_or_gt a₃ c₁ with ha₃c | ha₃c
      · left; left
        exact ⟨⟨ha₁, by omega⟩, ⟨ha₂, by omega⟩, ⟨ha₃, ha₃c⟩, h12, h23⟩
      · right
        exact ⟨⟨ha₁, ha₂, ha₃, h12, h23⟩, Or.inl ⟨hlt, ha₃c⟩⟩
    · rcases le_or_gt a₁ c₂ with ha₁c | ha₁c
      · right
        exact ⟨⟨ha₁, ha₂, ha₃, h12, h23⟩, Or.inr ⟨hlt, ha₁c⟩⟩
      · left; right
        exact ⟨⟨ha₁, ha₁c⟩, ⟨ha₂, by omega⟩, ⟨ha₃, by omega⟩, h12, h23⟩
  have h_trip_card : A.card.choose 3 ≤ A_L1.card.choose 3 + A_R2.card.choose 3 + T_cross.card := by
    rw [← card_orderedTriples A, ← card_orderedTriples A_L1, ← card_orderedTriples A_R2]
    calc (orderedTriples A).card
      _ ≤ ((orderedTriples A_L1 ∪ orderedTriples A_R2) ∪ T_cross).card :=
          Finset.card_le_card h_trip_union
      _ ≤ (orderedTriples A_L1 ∪ orderedTriples A_R2).card + T_cross.card :=
          Finset.card_union_le _ _
      _ ≤ (orderedTriples A_L1).card + (orderedTriples A_R2).card + T_cross.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  have h_tcross_le : T_cross.card ≤ (P_gt ×ˢ A_R1 ∪ P_lt ×ˢ A_L2).card := by
    apply Finset.card_le_card_of_injOn (fun t ↦
      if t.2.1 - t.1 < t.2.2 - t.2.1 then ((t.2.1, t.1), t.2.2)
      else ((t.2.1, t.2.2), t.1))
    · intro ⟨a₁, a₂, a₃⟩ ht
      rw [Finset.mem_coe, Finset.mem_filter, mem_orderedTriples] at ht
      rcases ht with ⟨⟨ha₁, ha₂, ha₃, h12, h23⟩, hcond⟩
      have h1 := Finset.mem_Icc.mp (hAN ha₁)
      have h3 := Finset.mem_Icc.mp (hAN ha₃)
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_product]
      dsimp only
      split_ifs with hlt
      · rcases hcond with ⟨_, ha₃c⟩ | ⟨hnlt, _⟩
        · left
          refine ⟨?_, Finset.mem_filter.mpr ⟨ha₃, ha₃c⟩⟩
          rw [Finset.mem_filter, mem_twoASubAInIcc]
          exact ⟨⟨ha₂, ha₁, by omega, by omega, by omega⟩, h12⟩
        · exact False.elim (hnlt hlt)
      · rcases hcond with ⟨hlt', _⟩ | ⟨_, ha₁c⟩
        · exact False.elim (hlt hlt')
        · have hne : a₂ - a₁ ≠ a₃ - a₂ := by
            intro heq
            have h := hA.diff_injective ha₁ ha₂ ha₂ ha₃ h12 h23 heq
            omega
          right
          refine ⟨?_, Finset.mem_filter.mpr ⟨ha₁, ha₁c⟩⟩
          rw [Finset.mem_filter, mem_twoASubAInIcc]
          exact ⟨⟨ha₂, ha₃, by omega, by omega, by omega⟩, h23⟩
    · intro ⟨a₁, a₂, a₃⟩ ht ⟨b₁, b₂, b₃⟩ hs heq
      rw [Finset.mem_coe, Finset.mem_filter, mem_orderedTriples] at ht hs
      rcases ht with ⟨⟨ha₁, ha₂, ha₃, ha12, ha23⟩, _⟩
      rcases hs with ⟨⟨hb₁, hb₂, hb₃, hb12, hb23⟩, _⟩
      dsimp only at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
        (ext <;> simp <;> omega)
  have h_tprod_card : (P_gt ×ˢ A_R1 ∪ P_lt ×ˢ A_L2).card ≤ (P_gt.card + P_lt.card) * m := by
    have hR1 : A_R1.card ≤ m := le_max_left _ _
    have hL2 : A_L2.card ≤ m := le_max_right _ _
    calc (P_gt ×ˢ A_R1 ∪ P_lt ×ˢ A_L2).card
      _ ≤ (P_gt ×ˢ A_R1).card + (P_lt ×ˢ A_L2).card := Finset.card_union_le _ _
      _ = P_gt.card * A_R1.card + P_lt.card * A_L2.card := by
          rw [Finset.card_product, Finset.card_product]
      _ ≤ P_gt.card * m + P_lt.card * m :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hR1) (Nat.mul_le_mul_left _ hL2)
      _ = (P_gt.card + P_lt.card) * m := by rw [add_mul]
  have h_tot := hA.card_s21InIcc_add_card_twoASubAInIcc_add_card_le hAN
  have h_mul : ((s21InIcc A N).card + (twoASubAInIcc A N).card + A.card) * m ≤ N * m :=
    Nat.mul_le_mul_right m h_tot
  nlinarith

theorem IsBSet.asym_split_choose_four_le {N r : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) (hr : r ≤ A.card) :
    let m := A.card - r
    A.card.choose 4 + (m + 1) * A.card.choose 3 + m * A.card ≤
      2 * r.choose 4 + 2 * r.choose 3 + m * N := by
  obtain ⟨c₁, hL1, hR1⟩ := exists_cut_card_eq hAN hr
  obtain ⟨c₂, hL2, hR2⟩ := exists_cut_card_eq hAN (Nat.sub_le A.card r)
  have hR2' : A.card - (A.card - r) = r := by omega
  rw [hR2'] at hR2
  have h := hA.two_cut_choose_four_le (c₁ := c₁) (c₂ := c₂) hAN
  dsimp only at h ⊢
  rw [hL1, hR1, hL2, hR2, max_self] at h
  linarith

theorem maxBSetCard_asym_split_choose_four_le (N r : ℕ) (hr : r ≤ maxBSetCard N 3) :
    let k := maxBSetCard N 3
    let m := k - r
    k.choose 4 + (m + 1) * k.choose 3 + m * k ≤
      2 * r.choose 4 + 2 * r.choose 3 + m * N := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_eq_maxBSetCard N (by decide : 0 < 3)
  dsimp only
  rw [← hcard] at hr ⊢
  exact hA.asym_split_choose_four_le hAN hr

lemma three_fifths_choose_four_le (k : ℕ) :
    625 * ((3 * k) / 5).choose 4 ≤ 81 * k.choose 4 := by
  let r := (3 * k) / 5
  have hr4 := twenty_four_mul_choose_four r
  have hk4 := twenty_four_mul_choose_four k
  have h_le : 625 * (24 * r.choose 4) ≤ 81 * (24 * k.choose 4) := by
    calc 625 * (24 * r.choose 4)
      _ = (5 * r) * (5 * (r - 1)) * (5 * (r - 2)) * (5 * (r - 3)) := by linarith
      _ ≤ (3 * k) * (3 * (k - 1)) * (3 * (k - 2)) * (3 * (k - 3)) := by
          apply Nat.mul_le_mul
          · apply Nat.mul_le_mul
            · exact Nat.mul_le_mul (by omega) (by omega)
            · omega
          · omega
      _ = 81 * (24 * k.choose 4) := by linarith
  linarith

lemma three_fifths_choose_three_le (k : ℕ) :
    125 * ((3 * k) / 5).choose 3 ≤ 27 * k.choose 3 := by
  let r := (3 * k) / 5
  have hr3 := six_mul_choose_three r
  have hk3 := six_mul_choose_three k
  have h_le : 125 * (6 * r.choose 3) ≤ 27 * (6 * k.choose 3) := by
    calc 125 * (6 * r.choose 3)
      _ = (5 * r) * (5 * (r - 1)) * (5 * (r - 2)) := by linarith
      _ ≤ (3 * k) * (3 * (k - 1)) * (3 * (k - 2)) := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul (by omega) (by omega)
          · omega
      _ = 27 * (6 * k.choose 3) := by linarith
  linarith

lemma five_mul_two_fifths_sub_three_le (k : ℕ) :
    5 * (k - (3 * k) / 5) * (k - 3) ≤ 2 * k * (k - 1) := by
  rcases (by omega : k < 3 ∨ 3 ≤ k) with hk | hk
  · interval_cases k <;> decide
  · have hm : 5 * (k - (3 * k) / 5) ≤ 2 * k + 4 := by omega
    have hk1 : 1 ≤ k := by omega
    calc 5 * (k - (3 * k) / 5) * (k - 3)
      _ ≤ (2 * k + 4) * (k - 3) := Nat.mul_le_mul_right (k - 3) hm
      _ ≤ 2 * k * (k - 1) := by
          zify [hk, hk1]
          nlinarith

theorem thousand_four_hundred_sixty_three_mul_maxBSetCard_cubic_le (N : ℕ) :
    let k := maxBSetCard N 3
    463 * (k - 2) * (k - 3) * (k - 3) +
      1000 * k * (k - 1) * (k - 2) +
      6000 * k ≤ 6000 * N := by
  dsimp only
  set k := maxBSetCard N 3
  rcases eq_or_ne k 0 with hk0 | hk_pos
  · simp [hk0]
  · let r := (3 * k) / 5
    let m := k - r
    have hr_le : r ≤ k := by omega
    have hm_pos : 0 < m := by omega
    have h_split : k.choose 4 + (m + 1) * k.choose 3 + m * k ≤
        2 * r.choose 4 + 2 * r.choose 3 + m * N :=
      maxBSetCard_asym_split_choose_four_le N r hr_le
    have h4_bound : 625 * r.choose 4 ≤ 81 * k.choose 4 :=
      three_fifths_choose_four_le k
    have h3_bound : 125 * r.choose 3 ≤ 27 * k.choose 3 :=
      three_fifths_choose_three_le k
    have h_comb : 463 * k.choose 4 + (625 * m + 355) * k.choose 3 + 625 * m * k ≤ 625 * m * N := by
      linarith
    have h3 := six_mul_choose_three k
    have h4 := twenty_four_mul_choose_four k
    have h_low4 : 5 * m * (k - 2) * (k - 3) * (k - 3) ≤ 48 * k.choose 4 := by
      have h_step := Nat.mul_le_mul_right (k - 3)
        (Nat.mul_le_mul_right (k - 2) (five_mul_two_fifths_sub_three_le k))
      linarith
    have h_mul : 5 * m * (463 * (k - 2) * (k - 3) * (k - 3) +
        1000 * k * (k - 1) * (k - 2) + 6000 * k) ≤ 5 * m * (6000 * N) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left h_mul (by omega)

/-- Strengthening of `delta0_eq_of_share_coord`: for any two strictly ordered quadruples
`a₁ < a₂ < a₃ < a₄` and `b₁ < b₂ < b₃ < b₄` in a $B_3$ set `A` with the same `Δ₀`, if their
inner pairs `{a₂, a₃}` and `{b₂, b₃}` intersect OR their outer pairs `{a₁, a₄}` and `{b₁, b₄}`
intersect, then the two quadruples are equal. -/
theorem IsBSet.delta0_eq_of_share_inner_or_outer {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (hb₃ : b₃ ∈ A) (hb₄ : b₄ ∈ A)
    (ha12 : a₁ < a₂) (ha23 : a₂ < a₃) (ha34 : a₃ < a₄)
    (hb12 : b₁ < b₂) (hb23 : b₂ < b₃) (hb34 : b₃ < b₄)
    (heq : (a₄ : ℤ) - a₃ - (a₂ - a₁) = (b₄ : ℤ) - b₃ - (b₂ - b₁))
    (hshare : (a₂ = b₂ ∨ a₂ = b₃ ∨ a₃ = b₂ ∨ a₃ = b₃) ∨
              (a₁ = b₁ ∨ a₁ = b₄ ∨ a₄ = b₁ ∨ a₄ = b₄)) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  rcases hshare with (h | h | h | h) | (h | h | h | h)
  · exact hA.delta0_eq_of_share_coord ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
      ha12 ha23 ha34 hb12 hb23 hb34 heq (Or.inr (Or.inl h))
  · have hsum : a₁ + a₄ + b₂ = b₁ + b₄ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₁ ha₄ hb₂ hb₁ hb₄ ha₃ hsum
    have ha₃_mem : a₃ ∈ ({a₁, a₄, b₂} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₃_mem
    rcases ha₃_mem with h1 | h1 | h1 <;> omega
  · have hsum : b₁ + b₄ + a₂ = a₁ + a₄ + b₃ := by omega
    have hm := hA.eq_of_sum_three_eq hb₁ hb₄ ha₂ ha₁ ha₄ hb₃ hsum
    have hb₃_mem : b₃ ∈ ({b₁, b₄, a₂} : Multiset ℕ) := by rw [hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₃_mem
    rcases hb₃_mem with h1 | h1 | h1 <;> omega
  · exact hA.delta0_eq_of_share_coord ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
      ha12 ha23 ha34 hb12 hb23 hb34 heq (Or.inr (Or.inr (Or.inl h)))
  · exact hA.delta0_eq_of_share_coord ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
      ha12 ha23 ha34 hb12 hb23 hb34 heq (Or.inl h)
  · have hsum : a₄ + b₂ + b₃ = b₁ + a₂ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₄ hb₂ hb₃ hb₁ ha₂ ha₃ hsum
    have ha₄_mem : a₄ ∈ ({b₁, a₂, a₃} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₄_mem
    rcases ha₄_mem with h1 | h1 | h1 <;> omega
  · have hsum : b₄ + a₂ + a₃ = a₁ + b₂ + b₃ := by omega
    have hm := hA.eq_of_sum_three_eq hb₄ ha₂ ha₃ ha₁ hb₂ hb₃ hsum
    have hb₄_mem : b₄ ∈ ({a₁, b₂, b₃} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₄_mem
    rcases hb₄_mem with h1 | h1 | h1 <;> omega
  · exact hA.delta0_eq_of_share_coord ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
      ha12 ha23 ha34 hb12 hb23 hb34 heq (Or.inr (Or.inr (Or.inr h)))

/-- Strengthening of `delta1_eq_of_share_coord`: for any two strictly ordered quadruples
`a₁ < a₂ < a₃ < a₄` and `b₁ < b₂ < b₃ < b₄` in a $B_3$ set `A` with the same `Δ₁`, if their
odd-index pairs `{a₁, a₃}` and `{b₁, b₃}` intersect OR their even-index pairs `{a₂, a₄}` and
`{b₂, b₄}` intersect, then the two quadruples are equal. -/
theorem IsBSet.delta1_eq_of_share_odd_or_even {A : Finset ℕ} (hA : IsBSet 3 A)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A)
    (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (hb₃ : b₃ ∈ A) (hb₄ : b₄ ∈ A)
    (ha12 : a₁ < a₂) (ha23 : a₂ < a₃) (ha34 : a₃ < a₄)
    (hb12 : b₁ < b₂) (hb23 : b₂ < b₃) (hb34 : b₃ < b₄)
    (heq : (a₂ - a₁) + (a₄ - a₃) = (b₂ - b₁) + (b₄ - b₃))
    (hshare : (a₁ = b₁ ∨ a₁ = b₃ ∨ a₃ = b₁ ∨ a₃ = b₃) ∨
              (a₂ = b₂ ∨ a₂ = b₄ ∨ a₄ = b₂ ∨ a₄ = b₄)) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  rcases hshare with (h | h | h | h) | (h | h | h | h)
  · exact hA.delta1_eq_of_share_coord ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
      ha12 ha23 ha34 hb12 hb23 hb34 heq (Or.inl h)
  · have hsum : a₂ + a₄ + b₁ = b₂ + b₄ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₂ ha₄ hb₁ hb₂ hb₄ ha₃ hsum
    have hb₁_mem : b₁ ∈ ({b₂, b₄, a₃} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₁_mem
    rcases hb₁_mem with h1 | h1 | h1 <;> omega
  · have hsum : b₂ + b₄ + a₁ = a₂ + a₄ + b₃ := by omega
    have hm := hA.eq_of_sum_three_eq hb₂ hb₄ ha₁ ha₂ ha₄ hb₃ hsum
    have ha₁_mem : a₁ ∈ ({a₂, a₄, b₃} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem
    rcases ha₁_mem with h1 | h1 | h1 <;> omega
  · exact hA.delta1_eq_of_share_coord ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
      ha12 ha23 ha34 hb12 hb23 hb34 heq (Or.inr (Or.inr (Or.inl h)))
  · exact hA.delta1_eq_of_share_coord ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
      ha12 ha23 ha34 hb12 hb23 hb34 heq (Or.inr (Or.inl h))
  · have hsum : a₄ + b₁ + b₃ = b₂ + a₁ + a₃ := by omega
    have hm := hA.eq_of_sum_three_eq ha₄ hb₁ hb₃ hb₂ ha₁ ha₃ hsum
    have ha₄_mem : a₄ ∈ ({b₂, a₁, a₃} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₄_mem
    rcases ha₄_mem with h1 | h1 | h1 <;> omega
  · have hsum : b₄ + a₁ + a₃ = a₂ + b₁ + b₃ := by omega
    have hm := hA.eq_of_sum_three_eq hb₄ ha₁ ha₃ ha₂ hb₁ hb₃ hsum
    have hb₄_mem : b₄ ∈ ({a₂, b₁, b₃} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb₄_mem
    rcases hb₄_mem with h1 | h1 | h1 <;> omega
  · exact hA.delta1_eq_of_share_coord ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
      ha12 ha23 ha34 hb12 hb23 hb34 heq (Or.inr (Or.inr (Or.inr h)))

/-- Summing `weighted_card_pairDiffSet_le` over `S = (Icc 1 (N - 1)) \ posDiffSet A` and using
`Δ₁(q) + |Δ₀(q)| = 2 * max (a₂ - a₁) (a₄ - a₃)` for every quadruple `q ∈ orderedQuadruples A`
yields `(4 * (#A).choose 4 + #A * (#A).choose 2) * (N - 1) + 2 * ∑ q ∈ orderedQuadruples A, max (q.2.1 - q.1) (q.2.2.2 - q.2.2.1) ≤ #A * (N - 1) * (N - 1)`. -/
theorem IsBSet.weighted_four_mul_choose_four_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    (4 * A.card.choose 4 + A.card * A.card.choose 2) * (N - 1) +
      2 * ∑ q ∈ orderedQuadruples A, max (q.2.1 - q.1) (q.2.2.2 - q.2.2.1) ≤
      A.card * (N - 1) * (N - 1) := by
  let S := (Icc 1 (N - 1)) \ posDiffSet A
  let mapQuad (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ × ℕ × ℕ × ℕ :=
    let a₁ := p.1.1
    let a₂ := p.1.2.1
    let a₃ := p.1.2.2.1
    let a₄ := p.1.2.2.2
    if p.2 = 0 then (a₂, a₄, a₁, a₃)
    else if a₂ - a₁ < a₄ - a₃ then (a₁, a₄, a₂, a₃)
    else (a₂, a₃, a₁, a₄)
  let D := (orderedQuadruples A) ×ˢ (Iio 2)
  let B := S.biUnion (pairDiffSet A)
  let w (p : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 * (N - 1) + ((p.1 + p.2.1) - (p.2.2.1 + p.2.2.2))
  have h_sub : D.image mapQuad ⊆ B := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨⟨⟨a₁, a₂, a₃, a₄⟩, i⟩, hp, rfl⟩
    rw [Finset.mem_product, mem_orderedQuadruples, Finset.mem_Iio] at hp
    rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩, hi⟩
    have h1 := Finset.mem_Icc.mp (hAN ha₁)
    have h4 := Finset.mem_Icc.mp (hAN ha₄)
    rw [Finset.mem_biUnion]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨(a₂ - a₁) + (a₄ - a₃), ?_, ?_⟩
      · rw [Finset.mem_sdiff, Finset.mem_Icc, not_mem_posDiffSet_iff (by omega)]
        refine ⟨⟨by omega, by omega⟩, fun u hu v hv hvu ↦ ?_⟩
        exact hA.delta1_not_mem_diff ha₁ ha₂ ha₃ ha₄ hu hv h12 h23 h34 (by omega)
      · simp only [mapQuad, ↓reduceIte, mem_pairDiffSet]
        refine ⟨ha₂, ha₄, ha₁, ha₃, by omega, by omega, by omega⟩
    · by_cases hlt : a₂ - a₁ < a₄ - a₃
      · refine ⟨(a₄ - a₃) - (a₂ - a₁), ?_, ?_⟩
        · rw [Finset.mem_sdiff, Finset.mem_Icc, not_mem_posDiffSet_iff (by omega)]
          refine ⟨⟨by omega, by omega⟩, fun u hu v hv hvu ↦ ?_⟩
          exact hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ hu hv h12 h23 h34 (by omega)
        · simp only [mapQuad, Nat.one_ne_zero, ↓reduceIte, hlt, mem_pairDiffSet]
          refine ⟨ha₁, ha₄, ha₂, ha₃, by omega, by omega, by omega⟩
      · have hgt : a₄ - a₃ < a₂ - a₁ := by
          have hne := hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ ha₁ ha₁ h12 h23 h34
          omega
        refine ⟨(a₂ - a₁) - (a₄ - a₃), ?_, ?_⟩
        · rw [Finset.mem_sdiff, Finset.mem_Icc, not_mem_posDiffSet_iff (by omega)]
          refine ⟨⟨by omega, by omega⟩, fun u hu v hv hvu ↦ ?_⟩
          exact hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ hv hu h12 h23 h34 (by omega)
        · simp only [mapQuad, Nat.one_ne_zero, ↓reduceIte, hlt, mem_pairDiffSet]
          refine ⟨ha₂, ha₃, ha₁, ha₄, by omega, by omega, by omega⟩
  have h_inj : Set.InjOn mapQuad D := by
    intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp ⟨⟨b₁, b₂, b₃, b₄⟩, j⟩ hq heq
    rw [Finset.mem_coe, Finset.mem_product, mem_orderedQuadruples, Finset.mem_Iio] at hp hq
    rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, ha12, ha23, ha34⟩, hi⟩
    rcases hq with ⟨⟨hb₁, hb₂, hb₃, hb₄, hb12, hb23, hb34⟩, hj⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [mapQuad, ↓reduceIte, Prod.mk.injEq] at heq
      ext <;> simp [heq]
    · simp only [mapQuad, ↓reduceIte, Nat.one_ne_zero] at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega
    · simp only [mapQuad, ↓reduceIte, Nat.one_ne_zero] at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega
    · simp only [mapQuad, ↓reduceIte, Nat.one_ne_zero] at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
        (ext <;> simp <;> omega)
  have hIio2 : (Iio 2 : Finset ℕ) = {0, 1} := by decide
  have h_lhs : ∑ p ∈ D.image mapQuad, w p =
      4 * A.card.choose 4 * (N - 1) +
        2 * ∑ q ∈ orderedQuadruples A, max (q.2.1 - q.1) (q.2.2.2 - q.2.2.1) := by
    rw [Finset.sum_image h_inj, Finset.sum_product]
    have h_inner : ∀ q ∈ orderedQuadruples A,
        ∑ i ∈ Iio 2, w (mapQuad (q, i)) =
          4 * (N - 1) + 2 * max (q.2.1 - q.1) (q.2.2.2 - q.2.2.1) := by
      intro ⟨a₁, a₂, a₃, a₄⟩ hq
      rw [mem_orderedQuadruples] at hq
      rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩
      rw [hIio2, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [w, mapQuad, ↓reduceIte, Nat.one_ne_zero]
      by_cases hlt : a₂ - a₁ < a₄ - a₃ <;> simp only [hlt, ↓reduceIte] <;> omega
    rw [Finset.sum_congr rfl h_inner, Finset.sum_add_distrib, Finset.sum_const,
        card_orderedQuadruples, smul_eq_mul, ← Finset.mul_sum]
    ring
  have h_disj_B : (S : Set ℕ).PairwiseDisjoint (pairDiffSet A) := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨p₁, p₂, p₃, p₄⟩ hx hy
    have h1 := (mem_pairDiffSet.mp hx).2.2.2.2.2.2
    have h2 := (mem_pairDiffSet.mp hy).2.2.2.2.2.2
    omega
  have h_rhs : ∑ p ∈ B, w p ≤ S.card * ((N - 1) * A.card) := by
    calc ∑ p ∈ B, w p
      _ = ∑ x ∈ S, ∑ p ∈ pairDiffSet A x, w p := Finset.sum_biUnion h_disj_B
      _ ≤ ∑ _x ∈ S, (N - 1) * A.card := by
          apply Finset.sum_le_sum
          intro x hx
          have h_wx : ∀ p ∈ pairDiffSet A x, w p = 2 * (N - 1) + x := by
            intro ⟨p₁, p₂, p₃, p₄⟩ hp
            have h_eq := (mem_pairDiffSet.mp hp).2.2.2.2.2.2
            dsimp only [w]
            omega
          rw [Finset.sum_congr rfl h_wx, Finset.sum_const, smul_eq_mul]
          rw [Finset.mem_sdiff, Finset.mem_Icc] at hx
          have hx_pos : 0 < x := by omega
          rw [not_mem_posDiffSet_iff hx_pos] at hx
          have hw := hA.weighted_card_pairDiffSet_le hAN hx_pos hx.2
          linarith
      _ = S.card * ((N - 1) * A.card) := by simp
  have h_le : ∑ p ∈ D.image mapQuad, w p ≤ ∑ p ∈ B, w p :=
    Finset.sum_le_sum_of_subset h_sub
  have hS : S.card + A.card.choose 2 ≤ N - 1 := by
    rw [← hA.card_posDiffSet]
    have hsub := posDiffSet_subset_Icc hAN
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [Nat.card_Icc] at hcard
    change S.card + (posDiffSet A).card = N - 1 + 1 - 1 at hcard
    omega
  have hS_mul : (S.card + A.card.choose 2) * ((N - 1) * A.card) ≤
      (N - 1) * ((N - 1) * A.card) :=
    Nat.mul_le_mul_right _ hS
  nlinarith

theorem IsBSet.weighted_four_mul_choose_four_add_four_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    (4 * (N - 1) + 4) * A.card.choose 4 + A.card * A.card.choose 2 * (N - 1) ≤
      A.card * (N - 1) * (N - 1) := by
  have hw := hA.weighted_four_mul_choose_four_le hAN
  have h_sum_ge : 2 * A.card.choose 4 ≤
      ∑ q ∈ orderedQuadruples A, max (q.2.1 - q.1) (q.2.2.2 - q.2.2.1) := by
    rw [← card_orderedQuadruples, mul_comm 2]
    calc (orderedQuadruples A).card * 2
      _ = ∑ _q ∈ orderedQuadruples A, 2 := by simp
      _ ≤ ∑ q ∈ orderedQuadruples A, max (q.2.1 - q.1) (q.2.2.2 - q.2.2.1) := by
          apply Finset.sum_le_sum
          intro ⟨a₁, a₂, a₃, a₄⟩ hq
          rw [mem_orderedQuadruples] at hq
          rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩
          have hne := hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ ha₁ ha₁ h12 h23 h34
          dsimp only
          omega
  nlinarith

theorem weighted_four_mul_choose_four_add_four_maxBSetCard_le (N : ℕ) :
    let k := maxBSetCard N 3
    (4 * (N - 1) + 4) * k.choose 4 + k * k.choose 2 * (N - 1) ≤
      k * (N - 1) * (N - 1) := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_eq_maxBSetCard N (by decide : 0 < 3)
  dsimp only
  rw [← hcard]
  exact hA.weighted_four_mul_choose_four_add_four_le hAN

/-- Summing `sum_phi_pairDiffSet_le` over `S = (Icc 1 (N - 1)) \ posDiffSet A` for any monotone
weight `φ : ℕ → ℕ` bounded by `M` on `A` cancels the negative gap in `|Δ₀(q)|` against `Δ₁(q)`
for every quadruple `q ∈ orderedQuadruples A`. -/
theorem IsBSet.sum_phi_four_mul_choose_four_le {N M : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) (φ : ℕ → ℕ)
    (hφ_le : ∀ a ∈ A, φ a ≤ M)
    (hφ_mono : ∀ u ∈ A, ∀ v ∈ A, u < v → φ u ≤ φ v) :
    (4 * A.card.choose 4 + A.card * A.card.choose 2) * M +
      2 * ∑ q ∈ orderedQuadruples A,
        (if q.2.1 - q.1 < q.2.2.2 - q.2.2.1 then φ q.2.2.2 - φ q.2.2.1 else φ q.2.1 - φ q.1) ≤
      A.card * M * (N - 1) := by
  let S := (Icc 1 (N - 1)) \ posDiffSet A
  let mapQuad (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ × ℕ × ℕ × ℕ :=
    let a₁ := p.1.1
    let a₂ := p.1.2.1
    let a₃ := p.1.2.2.1
    let a₄ := p.1.2.2.2
    if p.2 = 0 then (a₂, a₄, a₁, a₃)
    else if a₂ - a₁ < a₄ - a₃ then (a₁, a₄, a₂, a₃)
    else (a₂, a₃, a₁, a₄)
  let D := (orderedQuadruples A) ×ˢ (Iio 2)
  let B := S.biUnion (pairDiffSet A)
  let w (p : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 * M + (φ p.1 + φ p.2.1) - (φ p.2.2.1 + φ p.2.2.2)
  have h_sub : D.image mapQuad ⊆ B := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨⟨⟨a₁, a₂, a₃, a₄⟩, i⟩, hp, rfl⟩
    rw [Finset.mem_product, mem_orderedQuadruples, Finset.mem_Iio] at hp
    rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩, hi⟩
    have h1 := Finset.mem_Icc.mp (hAN ha₁)
    have h4 := Finset.mem_Icc.mp (hAN ha₄)
    rw [Finset.mem_biUnion]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨(a₂ - a₁) + (a₄ - a₃), ?_, ?_⟩
      · rw [Finset.mem_sdiff, Finset.mem_Icc, not_mem_posDiffSet_iff (by omega)]
        refine ⟨⟨by omega, by omega⟩, fun u hu v hv hvu ↦ ?_⟩
        exact hA.delta1_not_mem_diff ha₁ ha₂ ha₃ ha₄ hu hv h12 h23 h34 (by omega)
      · simp only [mapQuad, ↓reduceIte, mem_pairDiffSet]
        refine ⟨ha₂, ha₄, ha₁, ha₃, by omega, by omega, by omega⟩
    · by_cases hlt : a₂ - a₁ < a₄ - a₃
      · refine ⟨(a₄ - a₃) - (a₂ - a₁), ?_, ?_⟩
        · rw [Finset.mem_sdiff, Finset.mem_Icc, not_mem_posDiffSet_iff (by omega)]
          refine ⟨⟨by omega, by omega⟩, fun u hu v hv hvu ↦ ?_⟩
          exact hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ hu hv h12 h23 h34 (by omega)
        · simp only [mapQuad, Nat.one_ne_zero, ↓reduceIte, hlt, mem_pairDiffSet]
          refine ⟨ha₁, ha₄, ha₂, ha₃, by omega, by omega, by omega⟩
      · have hgt : a₄ - a₃ < a₂ - a₁ := by
          have hne := hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ ha₁ ha₁ h12 h23 h34
          omega
        refine ⟨(a₂ - a₁) - (a₄ - a₃), ?_, ?_⟩
        · rw [Finset.mem_sdiff, Finset.mem_Icc, not_mem_posDiffSet_iff (by omega)]
          refine ⟨⟨by omega, by omega⟩, fun u hu v hv hvu ↦ ?_⟩
          exact hA.delta0_not_mem_diff ha₁ ha₂ ha₃ ha₄ hv hu h12 h23 h34 (by omega)
        · simp only [mapQuad, Nat.one_ne_zero, ↓reduceIte, hlt, mem_pairDiffSet]
          refine ⟨ha₂, ha₃, ha₁, ha₄, by omega, by omega, by omega⟩
  have h_inj : Set.InjOn mapQuad D := by
    intro ⟨⟨a₁, a₂, a₃, a₄⟩, i⟩ hp ⟨⟨b₁, b₂, b₃, b₄⟩, j⟩ hq heq
    rw [Finset.mem_coe, Finset.mem_product, mem_orderedQuadruples, Finset.mem_Iio] at hp hq
    rcases hp with ⟨⟨ha₁, ha₂, ha₃, ha₄, ha12, ha23, ha34⟩, hi⟩
    rcases hq with ⟨⟨hb₁, hb₂, hb₃, hb₄, hb12, hb23, hb34⟩, hj⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [mapQuad, ↓reduceIte, Prod.mk.injEq] at heq
      ext <;> simp [heq]
    · simp only [mapQuad, ↓reduceIte, Nat.one_ne_zero] at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega
    · simp only [mapQuad, ↓reduceIte, Nat.one_ne_zero] at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega
    · simp only [mapQuad, ↓reduceIte, Nat.one_ne_zero] at heq
      split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
        (ext <;> simp <;> omega)
  have hIio2 : (Iio 2 : Finset ℕ) = {0, 1} := by decide
  have h_lhs : ∑ p ∈ D.image mapQuad, w p =
      4 * A.card.choose 4 * M +
        2 * ∑ q ∈ orderedQuadruples A,
          (if q.2.1 - q.1 < q.2.2.2 - q.2.2.1 then φ q.2.2.2 - φ q.2.2.1 else φ q.2.1 - φ q.1) := by
    rw [Finset.sum_image h_inj, Finset.sum_product]
    have h_inner : ∀ q ∈ orderedQuadruples A,
        ∑ i ∈ Iio 2, w (mapQuad (q, i)) =
          4 * M + 2 * (if q.2.1 - q.1 < q.2.2.2 - q.2.2.1 then φ q.2.2.2 - φ q.2.2.1 else φ q.2.1 - φ q.1) := by
      intro ⟨a₁, a₂, a₃, a₄⟩ hq
      rw [mem_orderedQuadruples] at hq
      rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩
      have hφ12 := hφ_mono a₁ ha₁ a₂ ha₂ h12
      have hφ23 := hφ_mono a₂ ha₂ a₃ ha₃ h23
      have hφ34 := hφ_mono a₃ ha₃ a₄ ha₄ h34
      have hφ1 := hφ_le a₁ ha₁
      have hφ2 := hφ_le a₂ ha₂
      have hφ3 := hφ_le a₃ ha₃
      have hφ4 := hφ_le a₄ ha₄
      rw [hIio2, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [w, mapQuad, ↓reduceIte, Nat.one_ne_zero]
      by_cases hlt : a₂ - a₁ < a₄ - a₃ <;> simp only [hlt, ↓reduceIte] <;> omega
    rw [Finset.sum_congr rfl h_inner, Finset.sum_add_distrib, Finset.sum_const,
        card_orderedQuadruples, smul_eq_mul, ← Finset.mul_sum]
    ring
  have h_disj_B : (S : Set ℕ).PairwiseDisjoint (pairDiffSet A) := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨p₁, p₂, p₃, p₄⟩ hx hy
    have h1 := (mem_pairDiffSet.mp hx).2.2.2.2.2.2
    have h2 := (mem_pairDiffSet.mp hy).2.2.2.2.2.2
    omega
  have h_rhs : ∑ p ∈ B, w p ≤ S.card * (A.card * M) := by
    calc ∑ p ∈ B, w p
      _ = ∑ x ∈ S, ∑ p ∈ pairDiffSet A x, w p := Finset.sum_biUnion h_disj_B
      _ ≤ ∑ _x ∈ S, A.card * M := by
          apply Finset.sum_le_sum
          intro x hx
          have h_add : ∀ p ∈ pairDiffSet A x,
              w p + (φ p.2.2.1 + φ p.2.2.2) = (φ p.1 + φ p.2.1) + 2 * M := by
            intro ⟨p₁, p₂, p₃, p₄⟩ hp
            rcases mem_pairDiffSet.mp hp with ⟨_, _, hp₃, hp₄, _⟩
            have h3 := hφ_le p₃ hp₃
            have h4 := hφ_le p₄ hp₄
            dsimp only [w]
            omega
          have h_sum_add : ∑ p ∈ pairDiffSet A x, w p +
              ∑ p ∈ pairDiffSet A x, (φ p.2.2.1 + φ p.2.2.2) =
              ∑ p ∈ pairDiffSet A x, (φ p.1 + φ p.2.1) + 2 * (pairDiffSet A x).card * M := by
            rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h_add, Finset.sum_add_distrib,
                Finset.sum_const, smul_eq_mul]
            ring
          rw [Finset.mem_sdiff, Finset.mem_Icc] at hx
          have hx_pos : 0 < x := by omega
          rw [not_mem_posDiffSet_iff hx_pos] at hx
          have hphi := hA.sum_phi_pairDiffSet_le hx_pos hx.2 φ hφ_le
          omega
      _ = S.card * (A.card * M) := by simp
  have h_le : ∑ p ∈ D.image mapQuad, w p ≤ ∑ p ∈ B, w p :=
    Finset.sum_le_sum_of_subset h_sub
  have hS : S.card + A.card.choose 2 ≤ N - 1 := by
    rw [← hA.card_posDiffSet]
    have hsub := posDiffSet_subset_Icc hAN
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [Nat.card_Icc] at hcard
    change S.card + (posDiffSet A).card = N - 1 + 1 - 1 at hcard
    omega
  have hS_mul : (S.card + A.card.choose 2) * (A.card * M) ≤
      (N - 1) * (A.card * M) :=
    Nat.mul_le_mul_right _ hS
  nlinarith

/-- Specializing `sum_phi_four_mul_choose_four_le` to the strict rank function
`φ(a) = (A.filter (· < a)).card` (with `M = A.card - 1`) yields
`(4 * #A - 2) * (#A).choose 4 + #A * (#A - 1) * (#A).choose 2 ≤ #A * (#A - 1) * (N - 1)`. -/
theorem IsBSet.four_mul_card_sub_two_choose_four_le {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBSet 3 A) :
    (4 * A.card - 2) * A.card.choose 4 + A.card * (A.card - 1) * A.card.choose 2 ≤
      A.card * (A.card - 1) * (N - 1) := by
  rcases (by omega : A.card < 4 ∨ 4 ≤ A.card) with hlt | hge
  · have h4 : A.card.choose 4 = 0 := Nat.choose_eq_zero_of_lt hlt
    rw [h4]
    simp only [mul_zero, zero_add]
    have hS : A.card.choose 2 ≤ N - 1 := by
      rw [← hA.card_posDiffSet]
      exact (Finset.card_le_card (posDiffSet_subset_Icc hAN)).trans (by rw [Nat.card_Icc]; omega)
    exact Nat.mul_le_mul_left _ hS
  · let φ (a : ℕ) : ℕ := (A.filter (· < a)).card
    have hφ_le : ∀ a ∈ A, φ a ≤ A.card - 1 := by
      intro a ha
      have hsub : A.filter (· < a) ⊆ A.erase a := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_erase]
        exact ⟨by omega, hx.1⟩
      have hcard := (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_erase_of_mem ha))
      exact hcard
    have hφ_strict : ∀ u ∈ A, ∀ v ∈ A, u < v → φ u + 1 ≤ φ v := by
      intro u hu v hv huv
      have hsub : insert u (A.filter (· < u)) ⊆ A.filter (· < v) := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_filter] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | ⟨hxA, hxu⟩
        · exact ⟨hu, huv⟩
        · exact ⟨hxA, by omega⟩
      have hnot : u ∉ A.filter (· < u) := by simp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hcard
      exact hcard
    have hφ_mono : ∀ u ∈ A, ∀ v ∈ A, u < v → φ u ≤ φ v :=
      fun u hu v hv huv ↦ le_of_lt (hφ_strict u hu v hv huv)
    have h_main := hA.sum_phi_four_mul_choose_four_le hAN φ hφ_le hφ_mono
    have h_sum_ge : A.card.choose 4 ≤ ∑ q ∈ orderedQuadruples A,
        (if q.2.1 - q.1 < q.2.2.2 - q.2.2.1 then φ q.2.2.2 - φ q.2.2.1 else φ q.2.1 - φ q.1) := by
      rw [← card_orderedQuadruples]
      calc (orderedQuadruples A).card
        _ = ∑ _q ∈ orderedQuadruples A, 1 := by simp
        _ ≤ ∑ q ∈ orderedQuadruples A,
              (if q.2.1 - q.1 < q.2.2.2 - q.2.2.1 then φ q.2.2.2 - φ q.2.2.1 else φ q.2.1 - φ q.1) := by
            apply Finset.sum_le_sum
            intro ⟨a₁, a₂, a₃, a₄⟩ hq
            rw [mem_orderedQuadruples] at hq
            rcases hq with ⟨ha₁, ha₂, ha₃, ha₄, h12, h23, h34⟩
            have h1 := hφ_strict a₁ ha₁ a₂ ha₂ h12
            have h2 := hφ_strict a₃ ha₃ a₄ ha₄ h34
            dsimp only
            split_ifs <;> omega
    have h_ident : 4 * A.card.choose 4 * (A.card - 1) + 2 * A.card.choose 4 =
        (4 * A.card - 2) * A.card.choose 4 := by
      have hk1 : 1 ≤ A.card := by omega
      have hk2 : 2 ≤ 4 * A.card := by omega
      zify [hk1, hk2]
      ring
    nlinarith

theorem four_mul_maxBSetCard_sub_two_choose_four_le (N : ℕ) :
    let k := maxBSetCard N 3
    (4 * k - 2) * k.choose 4 + k * (k - 1) * k.choose 2 ≤
      k * (k - 1) * (N - 1) := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_eq_maxBSetCard N (by decide : 0 < 3)
  dsimp only
  rw [← hcard]
  exact hA.four_mul_card_sub_two_choose_four_le hAN

theorem two_mul_maxBSetCard_sub_one_cubic_le (N : ℕ) :
    let k := maxBSetCard N 3
    (2 * k - 1) * (k - 2) * (k - 3) + 6 * k * (k - 1) ≤ 12 * (N - 1) := by
  dsimp only
  set k := maxBSetCard N 3
  rcases (by omega : k < 2 ∨ 2 ≤ k) with hk | hk
  · interval_cases k <;> simp
  · have h := four_mul_maxBSetCard_sub_two_choose_four_le N
    change (4 * k - 2) * k.choose 4 + k * (k - 1) * k.choose 2 ≤ k * (k - 1) * (N - 1) at h
    have h2 := two_mul_choose_two k
    have h4 := twenty_four_mul_choose_four k
    have hk_pos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
    have h_ident : 12 * ((4 * k - 2) * k.choose 4) =
        k * (k - 1) * ((2 * k - 1) * (k - 2) * (k - 3)) := by
      have h_two : 4 * k - 2 = 2 * (2 * k - 1) := by omega
      calc 12 * ((4 * k - 2) * k.choose 4)
        _ = (2 * k - 1) * (24 * k.choose 4) := by rw [h_two]; ring
        _ = (2 * k - 1) * (k * (k - 1) * (k - 2) * (k - 3)) := by rw [h4]
        _ = k * (k - 1) * ((2 * k - 1) * (k - 2) * (k - 3)) := by ring
    have h_mul : k * (k - 1) * ((2 * k - 1) * (k - 2) * (k - 3) + 6 * k * (k - 1)) ≤
        k * (k - 1) * (12 * (N - 1)) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left h_mul hk_pos

end Erdos241
