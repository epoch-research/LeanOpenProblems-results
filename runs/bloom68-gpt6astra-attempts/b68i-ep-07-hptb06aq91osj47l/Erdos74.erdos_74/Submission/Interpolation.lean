import Submission.Basic

/-! Three-color interpolation of separated binary phases. -/

namespace E74

open SimpleGraph
universe u v

/-- A proper binary coloring can be interpolated to prescribed boundary values if
opposite phases have no boundary-to-boundary path of length one or two.
The construction uses the radius-zero, one, and two neighborhoods of the flipped phase. -/
theorem three_color_interpolation {V : Type u} {C : Type v}
    (G : SimpleGraph V) (p rho : V → Bool) (T : Set V)
    (hp : ∀ ⦃x y⦄, G.Adj x y → p x ≠ p y)
    (hphase1 : ∀ ⦃x y⦄, x ∈ T → y ∈ T → G.Adj x y →
      (rho x = p x ↔ rho y = p y))
    (hphase2 : ∀ ⦃x y z⦄, x ∈ T → z ∈ T → G.Adj x y → G.Adj y z →
      (rho x = p x ↔ rho z = p z))
    (c : Bool → C) (hc : Function.Injective c) (c₂ : C)
    (h₂₀ : c₂ ≠ c false) (h₂₁ : c₂ ≠ c true) :
    ∃ f : G.Coloring C, ∀ x ∈ T, f x = c (rho x) := by
  classical
  let S : Set V := {x | x ∈ T ∧ rho x ≠ p x}
  let R₁ : Set V := {x | x ∈ S ∨ ∃ y, y ∈ S ∧ G.Adj y x}
  let R₂ : Set V := {x | x ∈ R₁ ∨ ∃ y, y ∈ R₁ ∧ G.Adj y x}
  have h01 {x y : V} (h : G.Adj x y) (hx : x ∈ S) : y ∈ R₁ :=
    Or.inr ⟨x, hx, h⟩
  have h12 {x y : V} (h : G.Adj x y) (hx : x ∈ R₁) : y ∈ R₂ :=
    Or.inr ⟨x, hx, h⟩
  have hc01 : c false ≠ c true := fun h => Bool.false_ne_true (hc h)
  let q : V → C := fun x =>
    if p x then (if x ∈ R₁ then c false else c true)
    else (if x ∈ S then c true else if x ∈ R₂ then c₂ else c false)
  have hq {x y : V} (hxy : G.Adj x y) (hx : p x = false) (hy : p y = true) :
      q x ≠ q y := by
    by_cases hs : x ∈ S
    · have h₁ := h01 hxy hs
      simpa [q, hx, hy, hs, h₁] using hc01.symm
    · by_cases h₂ : x ∈ R₂
      · by_cases h₁ : y ∈ R₁
        · simpa [q, hx, hy, hs, h₂, h₁] using h₂₀
        · simpa [q, hx, hy, hs, h₂, h₁] using h₂₁
      · have h₁ : y ∉ R₁ := fun hy => h₂ (h12 hxy.symm hy)
        simpa [q, hx, hy, hs, h₂, h₁] using hc01
  have hvalid : ∀ ⦃x y⦄, G.Adj x y → q x ≠ q y := by
    intro x y hxy
    have hne := hp hxy
    cases hx : p x <;> cases hy : p y
    · exact False.elim (hne (hx.trans hy.symm))
    · exact hq hxy hx hy
    · exact (hq hxy.symm hy hx).symm
    · exact False.elim (hne (hx.trans hy.symm))
  refine ⟨Coloring.mk q (fun h => hvalid h), ?_⟩
  intro x hx
  change q x = c (rho x)
  by_cases he : rho x = p x
  · have hn₁ : x ∉ R₁ := by
      rintro (hs | ⟨y, hy, hyx⟩)
      · exact hs.2 he
      · exact hy.2 ((hphase1 hy.1 hx hyx).mpr he)
    have hn₂ : x ∉ R₂ := by
      rintro (h₁ | ⟨y, hy, hyx⟩)
      · exact hn₁ h₁
      · rcases hy with hs | ⟨z, hz, hzy⟩
        · exact hs.2 ((hphase1 hs.1 hx hyx).mpr he)
        · exact hz.2 ((hphase2 hz.1 hx hzy hyx).mpr he)
    have hn₀ : x ∉ S := fun hs => hs.2 he
    cases hp' : p x <;> simp [q, hp', he, hn₀, hn₁, hn₂]
  · have hs : x ∈ S := ⟨hx, he⟩
    have h₁ : x ∈ R₁ := Or.inl hs
    cases hp' : p x <;> cases hr : rho x <;> simp_all [q]

/-- Two different colors in `Fin 3` leave a third color available. -/
lemma fin_three_third (c₀ c₁ : Fin 3) (h : c₀ ≠ c₁) :
    ∃ c₂ : Fin 3, c₂ ≠ c₀ ∧ c₂ ≠ c₁ := by
  fin_cases c₀ <;> fin_cases c₁ <;> first | contradiction | decide

end E74
