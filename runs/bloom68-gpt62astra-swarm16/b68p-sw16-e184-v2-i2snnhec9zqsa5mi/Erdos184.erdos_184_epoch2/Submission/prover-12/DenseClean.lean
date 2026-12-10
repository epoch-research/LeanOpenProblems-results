import FormalConjecturesUtil

/-! # Cleaning up omitted edges of a dense-block contraction -/

namespace EGDenseClean
open SimpleGraph

variable {V : Type*}

def cross (C X : Finset V) (a b : V) : Prop := (a ∈ C ∧ b ∈ X) ∨ (b ∈ C ∧ a ∈ X)

def reservoir (C U : Finset V) (a b : V) : Prop := a ∈ C ∧ b ∈ C ∧ (a ∈ U ∨ b ∈ U)

private theorem split_off {P : SimpleGraph V → ℕ → Prop}
    (add : ∀ {A B : SimpleGraph V} {a b}, Disjoint A B → P A a → P B b → P (A ⊔ B) (a+b))
    {G H : SimpleGraph V} {a b : ℕ} (hle : H ≤ G) (hh : P H a) (hr : P (G \ H) b) : P G (a+b) := by
  simpa only [sup_sdiff_self, sup_of_le_right hle] using add disjoint_sdiff_self_right hh hr

/-- The already-paid graph `H` covers everything except links between `C` and
`X ∪ Z`, and internal `C`-edges touching reservoir `U`. Cleanup costs only on
these supports, regardless of graph order and of any partial use of such links. -/
theorem cleanup (P : SimpleGraph V → ℕ → Prop)
    (mono : ∀ {K n m}, P K n → n ≤ m → P K m)
    (add : ∀ {A B : SimpleGraph V} {a b}, Disjoint A B → P A a → P B b → P (A ⊔ B) (a+b))
    (bip : ∀ (K : SimpleGraph V) (s : Finset V), K.support ⊆ s →
      ∀ χ : V → Bool, (∀ a b, K.Adj a b → χ a ≠ χ b) → P K (2*s.card))
    (weak : ∀ (K : SimpleGraph V) (s : Finset V), K.support ⊆ s →
      P K (2*s.card*(s.card.log2+1)))
    (G H : SimpleGraph V) (C X Z U : Finset V) {k : ℕ} (hHG : H ≤ G) (hk : P H k)
    (hX : Disjoint C X) (hZ : Disjoint C Z) (_hU : U ⊆ C)
    (cov : ∀ a b, G.Adj a b → ¬ cross C X a b → ¬ cross C Z a b →
      ¬ reservoir C U a b → H.Adj a b) :
    P G (k + 2*(C.card+X.card+Z.card) + 2*C.card + 2*U.card*(U.card.log2+1)) := by
  classical
  let R := G \ H
  let F := R.between C ((X ∪ Z : Finset V) : Set V)
  let R' := R \ F
  let F' := R'.between U ((C \ U : Finset V) : Set V)
  have hFR : F ≤ R := between_le
  have hFR' : F' ≤ R' := between_le
  have hcross : ∀ a b, F.Adj a b → cross C X a b ∨ cross C Z a b := by
    intro a b h; rcases h.2 with h|h <;> simp only [SetLike.mem_coe,Finset.mem_union] at h <;> simp only [cross] <;> tauto
  have h1 (a b : V) (hab : R'.Adj a b) : reservoir C U a b := by
    by_contra hnot
    rcases hab with ⟨hR,hF⟩
    apply hR.2 (cov _ _ hR.1 ?_ ?_ hnot)
    · intro hit; apply hF ⟨hR,?_⟩; rcases hit with ⟨h,h'⟩|⟨h,h'⟩
      · exact Or.inl ⟨h,Finset.mem_union_left _ h'⟩
      · exact Or.inr ⟨Finset.mem_union_left _ h',h⟩
    · intro hit; apply hF ⟨hR,?_⟩; rcases hit with ⟨h,h'⟩|⟨h,h'⟩
      · exact Or.inl ⟨h,Finset.mem_union_right _ h'⟩
      · exact Or.inr ⟨Finset.mem_union_right _ h',h⟩
  have hb1 : P F (2*(C.card+X.card+Z.card)) := by
    apply mono (n:=2*(C ∪ (X ∪ Z)).card) (bip F _ ?_ (fun v ↦ decide (v ∈ C)) ?_) ?_
    · rintro a ⟨b,hab⟩; have := hcross a b hab
      simp only [Finset.mem_coe,Finset.mem_union,cross] at *; tauto
    · intro a b hab; have hh := hcross _ _ hab
      have hx := Finset.disjoint_left.mp hX; have hz := Finset.disjoint_left.mp hZ
      simp only [cross] at hh; by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp [ha,hb] <;> tauto
    · have h := Finset.card_union_le C (X ∪ Z); have h' := Finset.card_union_le X Z; omega
  have hb2 : P F' (2*C.card) := by
    apply bip F' C ?_ (fun v ↦ decide (v ∈ U)) ?_
    · rintro a ⟨b,hab⟩; exact (h1 a b (hFR' hab)).1
    · intro a b hab; rcases hab.2 with h|h <;>
        simp only [Finset.mem_coe,Finset.mem_sdiff] at h <;> simp [h.1,h.2]
  have hl : (R' \ F').support ⊆ U := by
    rintro a ⟨b,h',hF'⟩
    have ⟨hac,hbc,hcase⟩ := h1 a b h'
    by_contra! hau
    exact hF' ⟨h', Or.inr ⟨Finset.mem_sdiff.mpr ⟨hac,hau⟩, hcase.resolve_left hau⟩⟩
  have htot := split_off add hHG hk (split_off add hFR hb1 (split_off add hFR' hb2 (weak _ _ hl)))
  simpa only [Nat.add_assoc] using htot

end EGDenseClean