import Submission.Basic

/-! The two-vertex cap, its reference coloring, and its defect count. -/

namespace E74

open SimpleGraph
universe u
variable {V : Type u}

/-- The capped prefix: the two Boolean vertices lie just beyond the prefix. -/
abbrev CapVertex (lev : V → ℕ) (r : ℕ) := {v : V // lev v ≤ r} ⊕ Bool

def capGraph (G : SimpleGraph V) (rho : V → Bool) (lev : V → ℕ) (r : ℕ) :
    SimpleGraph (CapVertex lev r) where
  Adj x y := match x, y with
    | .inl v, .inl w => G.Adj v.val w.val
    | .inl v, .inr b => lev v.val = r ∧ rho v.val ≠ b
    | .inr b, .inl v => lev v.val = r ∧ rho v.val ≠ b
    | .inr b, .inr c => b ≠ c
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact G.irrefl h
    · exact h rfl⟩

def capRho (rho : V → Bool) (lev : V → ℕ) (r : ℕ) : CapVertex lev r → Bool :=
  Sum.elim (fun v => rho v.val) id

def capLevel (lev : V → ℕ) (r : ℕ) : CapVertex lev r → ℕ :=
  Sum.elim (fun v => lev v.val) (fun _ => r + 1)

lemma capLevel_lip (G : SimpleGraph V) (rho : V → Bool) (lev : V → ℕ) (r : ℕ)
    (hlip : ∀ ⦃x y⦄, G.Adj x y → lev x ≤ lev y + 1) :
    ∀ ⦃x y⦄, (capGraph G rho lev r).Adj x y →
      capLevel lev r x ≤ capLevel lev r y + 1 := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact hlip h
    | inr b =>
      change lev x.val ≤ r + 1 + 1
      exact x.property.trans (by omega)
  | inr b =>
    cases y with
    | inl y =>
      change r + 1 ≤ lev y.val + 1
      change lev y.val = r ∧ _ at h
      omega
    | inr c => change r + 1 ≤ r + 1 + 1; omega

lemma cap_defect_low (G : SimpleGraph V) (rho : V → Bool) (lev : V → ℕ)
    (a r D : ℕ) (hrD : r ≤ D)
    (hcollar : ∀ ⦃x y⦄, G.Adj x y → lev x ≤ D → lev y ≤ D →
      rho x = rho y → lev x < a ∨ r + 2 < lev x) :
    ∀ ⦃x y⦄, (capGraph G rho lev r).Adj x y →
      capRho rho lev r x = capRho rho lev r y → capLevel lev r x < a := by
  intro x y h he
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have hh := hcollar h (x.property.trans hrD) (y.property.trans hrD) he
      change lev x.val < a
      have := x.property
      omega
    | inr b => exact False.elim (h.2 he)
  | inr b =>
    cases y with
    | inl y => exact False.elim (h.2 he.symm)
    | inr c => exact False.elim (h he)

/-- All added cap edges are proper under the extended reference coloring. -/
lemma cap_cost [Finite V] (G : SimpleGraph V) (rho : V → Bool) (lev : V → ℕ) (r : ℕ) :
    cost (capGraph G rho lev r) (capRho rho lev r) =
      cost (G.induce {v | lev v ≤ r}) (rho ∘ Subtype.val) := by
  let F : ({v : V // lev v ≤ r} × {v : V // lev v ≤ r}) →
      (CapVertex lev r × CapVertex lev r) := fun e => (.inl e.1, .inl e.2)
  have hF : Function.Injective F := by
    intro x y h
    exact Prod.ext (Sum.inl_injective (congrArg Prod.fst h))
      (Sum.inl_injective (congrArg Prod.snd h))
  have heq : defects (capGraph G rho lev r) (capRho rho lev r) =
      F '' defects (G.induce {v | lev v ≤ r}) (rho ∘ Subtype.val) := by
    apply Set.Subset.antisymm
    · rintro ⟨x, y⟩ h
      cases x with
      | inl x =>
        cases y with
        | inl y => exact ⟨(x, y), h, rfl⟩
        | inr b => exact False.elim (h.1.2 h.2)
      | inr b =>
        cases y with
        | inl y => exact False.elim (h.1.2 h.2.symm)
        | inr c => exact False.elim (h.1 h.2)
    · rintro e ⟨⟨x, y⟩, h, rfl⟩
      exact h
  unfold cost
  rw [heq, Set.ncard_image_of_injective _ hF]
  rfl

lemma cap_beta_le [Finite V] (G : SimpleGraph V) (rho : V → Bool) (lev : V → ℕ)
    (r D : ℕ) (hrD : r ≤ D) :
    beta (capGraph G rho lev r) ≤
      cost (G.induce {v | lev v ≤ D}) (rho ∘ Subtype.val) := by
  refine (beta_le_cost _ (capRho rho lev r)).trans ?_
  rw [cap_cost]
  let f : {v : V // lev v ≤ r} → {v : V // lev v ≤ D} :=
    fun v => ⟨v.val, v.property.trans hrD⟩
  exact cost_pull_le _ _ f
    (fun _ _ h => Subtype.ext (congrArg (fun z : {v : V // lev v ≤ D} => z.val) h))
    (fun {_ _} h => h) (rho ∘ Subtype.val)

/-- A separated portion with a proper reference coloring contributes no cut budget. -/
lemma beta_le_induce_of_separated [Finite V] (G : SimpleGraph V) (S : Set V)
    (rho : V → Bool)
    (hsep : ∀ ⦃x y⦄, G.Adj x y → (x ∈ S ↔ y ∈ S))
    (hout : ∀ ⦃x y⦄, G.Adj x y → x ∉ S → rho x ≠ rho y) :
    beta G ≤ beta (G.induce S) := by
  classical
  obtain ⟨p, hp⟩ := exists_optimal (G.induce S)
  let q : V → Bool := fun v => if h : v ∈ S then p ⟨v, h⟩ else rho v
  have hcost : cost G q ≤ cost (G.induce S) p := by
    let F : (S × S) → (V × V) := fun e => (e.1.val, e.2.val)
    have hF : Function.Injective F := by
      intro x y h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h))
    unfold cost
    rw [← Set.ncard_image_of_injective (defects (G.induce S) p) hF]
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rintro ⟨x, y⟩ ⟨hxy, he⟩
    by_cases hx : x ∈ S
    · have hy : y ∈ S := (hsep hxy).mp hx
      refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ⟨hxy, ?_⟩, rfl⟩
      simpa [q, hx, hy] using he
    · have hy : y ∉ S := fun hy => hx ((hsep hxy).mpr hy)
      exact False.elim (hout hxy hx (by simpa [q, hx, hy] using he))
  exact (beta_le_cost G q).trans (hcost.trans_eq hp)

end E74
