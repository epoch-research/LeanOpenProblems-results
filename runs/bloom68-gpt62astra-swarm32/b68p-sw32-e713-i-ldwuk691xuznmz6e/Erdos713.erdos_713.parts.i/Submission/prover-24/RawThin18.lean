import Submission.W6Table

/-! Thinning raw W6 rows to a table with injective coordinate pairs and distinct supports. -/

set_option autoImplicit false

namespace Erdos713.Raw18

open Finset Function
open scoped Classical

/-- A support followed by the three coordinates of a row. -/
abbrev Row (U V : Type*) := V × U × U × U

/-- The three coordinates in their frame order. -/
def coord {U V : Type*} (r : Row U V) : Fin 3 → U := ![r.2.1, r.2.2.1, r.2.2.2]

private abbrev axisPair {U V : Type*} (i j : Fin 3) (r : Row U V) : U × U :=
  (coord r i, coord r j)

private lemma row_ext {U V : Type*} {r s : Row U V} (hl : r.1 = s.1)
    (hc : ∀ i, coord r i = coord s i) : r = s :=
  Prod.ext hl (Prod.ext (hc 0) (Prod.ext (hc 1) (hc 2)))

section FiberBounds

variable {U V : Type*} {P : Finset (Row U V)} {N : U → Finset V} {M : V → Finset U}
  {a : Fin 3 → V} {k h : ℕ}

/-- In an occupied pair fiber there are at most `h` supports. Once the support is
fixed, the remaining coordinate determines the row and has at most `k` choices. -/
private lemma pair_fiber
    (steps : ∀ r ∈ P, ∀ i, r.1 ∈ N (coord r i) ∧ coord r i ∈ M (a i) ∩ M r.1)
    (small : ∀ r ∈ P, ∀ i, (M (a i) ∩ M r.1).card ≤ k)
    (cap : ∀ r ∈ P, ∀ i j : Fin 3, i ≠ j → (N (coord r i) ∩ N (coord r j)).card ≤ h)
    (i j : Fin 3) (hij : i ≠ j) (p : U × U) :
    (P.filter fun r ↦ axisPair i j r = p).card ≤ h * k := by
  classical
  let F := P.filter fun r ↦ axisPair i j r = p
  change F.card ≤ h * k
  rcases F.eq_empty_or_nonempty with hF | ⟨r₀, hr₀⟩
  · simp [hF]
  have spec {r : Row U V} (hr : r ∈ F) :
      r ∈ P ∧ coord r i = p.1 ∧ coord r j = p.2 := by
    obtain ⟨hrP, he⟩ := mem_filter.mp hr
    exact ⟨hrP, congrArg Prod.fst he, congrArg Prod.snd he⟩
  have hcap := cap r₀ (spec hr₀).1 i j hij
  rw [(spec hr₀).2.1, (spec hr₀).2.2] at hcap
  have supports : F.image Prod.fst ⊆ N p.1 ∩ N p.2 := by
    refine image_subset_iff.mpr ?_
    intro r hr
    obtain ⟨hrP, hi, hj⟩ := spec hr
    exact mem_inter.mpr ⟨hi ▸ (steps r hrP i).1, hj ▸ (steps r hrP j).1⟩
  obtain ⟨t, covers⟩ := (show ∀ i j : Fin 3, i ≠ j →
      ∃ t : Fin 3, ∀ n, n = i ∨ n = j ∨ n = t from by decide) i j hij
  calc
    F.card ≤ k * (F.image Prod.fst).card := by
      apply card_le_mul_card_image
      intro l hl
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hl
      refine (card_le_card_of_injOn (fun s : Row U V ↦ coord s t) ?_ ?_).trans
        (small r (spec hr).1 t)
      · intro s hs
        obtain ⟨hsF, hsl⟩ := mem_filter.mp hs
        exact hsl ▸ (steps s (spec hsF).1 t).2
      · intro s hs v hv he
        obtain ⟨hsF, hsl⟩ := mem_filter.mp hs
        obtain ⟨hvF, hvl⟩ := mem_filter.mp hv
        apply row_ext (hsl.trans hvl.symm)
        intro n
        rcases covers n with hni | hnj | hnt
        · simpa only [hni] using (spec hsF).2.1.trans (spec hvF).2.1.symm
        · simpa only [hnj] using (spec hsF).2.2.trans (spec hvF).2.2.symm
        · simpa only [hnt] using he
    _ ≤ k * h := Nat.mul_le_mul_left k ((card_le_card supports).trans hcap)
    _ = h * k := Nat.mul_comm ..

/-- At a fixed occupied support, the tail of the row embeds in the product of
its three axis intersections. -/
private lemma support_fiber
    (steps : ∀ r ∈ P, ∀ i, r.1 ∈ N (coord r i) ∧ coord r i ∈ M (a i) ∩ M r.1)
    (small : ∀ r ∈ P, ∀ i, (M (a i) ∩ M r.1).card ≤ k) (l : V) :
    (P.filter fun r ↦ r.1 = l).card ≤ k ^ 3 := by
  classical
  let F := P.filter fun r ↦ r.1 = l
  let S (i : Fin 3) := M (a i) ∩ M l
  change F.card ≤ k ^ 3
  rcases F.eq_empty_or_nonempty with hF | ⟨r₀, hr₀⟩
  · simp [hF]
  obtain ⟨hr₀P, hr₀l⟩ := mem_filter.mp hr₀
  have bound (i : Fin 3) : (S i).card ≤ k := by
    simpa only [S, hr₀l] using small r₀ hr₀P i
  calc
    F.card ≤ (S 0 ×ˢ (S 1 ×ˢ S 2)).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro r hr
        obtain ⟨hrP, hrl⟩ := mem_filter.mp hr
        have hc (i : Fin 3) : coord r i ∈ S i := by
          simpa only [S, hrl] using (steps r hrP i).2
        exact mem_product.mpr ⟨hc 0, mem_product.mpr ⟨hc 1, hc 2⟩⟩
      · intro r hr s hs he
        exact Prod.ext ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm) he
    _ = (S 0).card * ((S 1).card * (S 2).card) := by rw [card_product, card_product]
    _ ≤ k * (k * k) := Nat.mul_le_mul (bound 0) (Nat.mul_le_mul (bound 1) (bound 2))
    _ = k ^ 3 := by ring

end FiberBounds

private lemma axisPair_rev {U V : Type*} {Q : Set (Row U V)} {i j : Fin 3}
    (hinj : Set.InjOn (axisPair i j) Q) : Set.InjOn (axisPair j i) Q := by
  intro r hr s hs he
  exact hinj hr hs (congrArg Prod.swap he)

/-- Thin the raw rows so each support and each ordered pair of distinct coordinate
projections identifies at most one surviving row. -/
theorem thin_rows {U V : Type*} [Fintype U] [Fintype V] (P : Finset (Row U V))
    (N : U → Finset V) (M : V → Finset U) (a : Fin 3 → V) (k h : ℕ)
    (steps : ∀ r ∈ P, ∀ i, r.1 ∈ N (coord r i) ∧ coord r i ∈ M (a i) ∩ M r.1)
    (small : ∀ r ∈ P, ∀ i, (M (a i) ∩ M r.1).card ≤ k)
    (cap : ∀ r ∈ P, ∀ i j : Fin 3, i ≠ j → (N (coord r i) ∩ N (coord r j)).card ≤ h) :
    ∃ Q ⊆ P, P.card ≤ ((h * k) ^ 3 * k ^ 3) * Q.card ∧
      (∀ i j : Fin 3, i ≠ j → Set.InjOn (fun r : Row U V ↦ (coord r i, coord r j)) Q) ∧
      Set.InjOn (fun r : Row U V ↦ r.1) Q := by
  classical
  let b := h * k
  obtain ⟨P₁, h₁, c₁, I₁⟩ := W6Table.thin_one P P Subset.rfl (axisPair 0 1) b
    (pair_fiber steps small cap 0 1 (by decide))
  obtain ⟨P₂, h₂, c₂, I₂⟩ := W6Table.thin_one P P₁ h₁ (axisPair 0 2) b
    (pair_fiber steps small cap 0 2 (by decide))
  obtain ⟨P₃, h₃, c₃, I₃⟩ := W6Table.thin_one P P₂ (h₂.trans h₁) (axisPair 1 2) b
    (pair_fiber steps small cap 1 2 (by decide))
  obtain ⟨Q, hQ, c₄, I₄⟩ := W6Table.thin_one P P₃ (h₃.trans (h₂.trans h₁))
    Prod.fst (k ^ 3) (support_fiber steps small)
  have hQ₂ := hQ.trans h₃
  have hQ₁ := hQ₂.trans h₂
  refine ⟨Q, hQ₁.trans h₁, ?_, ?_, I₄⟩
  · calc
      P.card ≤ b * (b * (b * (k ^ 3 * Q.card))) := c₁.trans <|
        Nat.mul_le_mul_left _ <| c₂.trans <| Nat.mul_le_mul_left _ <|
        c₃.trans <| Nat.mul_le_mul_left _ c₄
      _ = _ := by dsimp [b]; ring
  · have inj₀₁ : Set.InjOn (axisPair 0 1) Q := Set.InjOn.mono (coe_subset.mpr hQ₁) I₁
    have inj₀₂ : Set.InjOn (axisPair 0 2) Q := Set.InjOn.mono (coe_subset.mpr hQ₂) I₂
    have inj₁₂ : Set.InjOn (axisPair 1 2) Q := Set.InjOn.mono (coe_subset.mpr hQ) I₃
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | assumption
      | apply axisPair_rev; assumption

end Erdos713.Raw18

#print axioms Erdos713.Raw18.thin_rows
