import Submission.Proof713.Twins713.Common

/-!
# The full-block quotient of a graph by paired vertices

A representative is the smaller vertex of a nontrivial orbit of an involution.
Only complete `2 × 2` blocks are edges of the quotient. Thus doubling the
quotient gives a (not necessarily induced) copy in the original graph.
-/

namespace Erdos713.Twins
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [LinearOrder V]

/-- One representative of each two-element orbit; fixed vertices are omitted. -/
abbrev Rep (f : V → V) := {v : V // v < f v}

/-- Lift the zero copy of `a` to `a`, and the one copy to its partner. -/
def lift (f : V → V) (p : Rep f × Fin 2) : V :=
  if p.2 = 0 then p.1.val else f p.1.val

@[simp] theorem lift_zero (f : V → V) (a : Rep f) : lift f (a, 0) = a := rfl
@[simp] theorem lift_one (f : V → V) (a : Rep f) : lift f (a, 1) = f a := rfl

private theorem rep_ne_partner (f : V → V) (hf : Function.Involutive f) (a b : Rep f) :
    a.val ≠ f b.val := by
  intro h
  have h' : f a.val = b.val := (congrArg f h).trans (hf _)
  have ha := a.property
  rw [h', h] at ha
  exact ha.not_gt b.property

theorem lift_injective (f : V → V) (hf : Function.Involutive f) :
    Function.Injective (lift f) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  fin_cases i <;> fin_cases j
  · exact Prod.ext (Subtype.ext h) rfl
  · exact (rep_ne_partner f hf a b h).elim
  · exact (rep_ne_partner f hf b a h.symm).elim
  · exact Prod.ext (Subtype.ext (hf.injective h)) rfl

/-- The two lifts of a representative are exactly a vertex and its partner. -/
theorem lift_eq_or_partner (f : V → V) (hf : Function.Involutive f)
    (a : Rep f) (i k : Fin 2) :
    lift f (a,k) = lift f (a,i) ∨ lift f (a,k) = f (lift f (a,i)) := by
  by_cases hi : i = 0 <;> by_cases hk : k = 0 <;> simp [lift, hi, hk, hf _]

theorem exists_lift_iff (f : V → V) (hf : Function.Involutive f) (x : V) :
    (∃ p, lift f p = x) ↔ f x ≠ x := by
  constructor
  · rintro ⟨⟨a,i⟩, rfl⟩
    by_cases hi : i = 0
    · simpa only [hi, lift_zero] using a.property.ne'
    · simpa [lift, hi, hf _] using a.property.ne
  · intro hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨(⟨f x, by rwa [hf x]⟩, 1), hf x⟩
    · exact ⟨(⟨x, h⟩, 0), rfl⟩

/-- The full-double graph on representatives: edges are complete blocks. -/
def quotientGraph (G : SimpleGraph V) (f : V → V) : SimpleGraph (Rep f) where
  Adj a b := a ≠ b ∧ ∀ i j : Fin 2, G.Adj (lift f (a,i)) (lift f (b,j))
  symm.symm _ _ h := ⟨h.1.symm, fun i j ↦ (h.2 j i).symm⟩
  loopless.irrefl _ h := h.1 rfl

theorem quotientGraph_adj {G : SimpleGraph V} {f : V → V} {a b : Rep f} :
    (quotientGraph G f).Adj a b ↔
      a ≠ b ∧ ∀ i j : Fin 2, G.Adj (lift f (a,i)) (lift f (b,j)) := Iff.rfl

instance (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V) :
    DecidableRel (quotientGraph G f).Adj := fun a b ↦
  inferInstanceAs (Decidable (a ≠ b ∧ ∀ i j : Fin 2, G.Adj (lift f (a,i)) (lift f (b,j))))

/-- The doubled quotient lifts injectively and preserves all its adjacencies. -/
def quotientCopy (G : SimpleGraph V) (f : V → V) (hf : Function.Involutive f) :
    ((quotientGraph G f).comap (Prod.fst : Rep f × Fin 2 → Rep f)).Copy G :=
  ⟨⟨lift f, fun {p q} h ↦ h.2 p.2 q.2⟩, lift_injective f hf⟩

@[simp] theorem quotientCopy_apply (G : SimpleGraph V) (f : V → V)
    (hf : Function.Involutive f) (p : Rep f × Fin 2) : quotientCopy G f hf p = lift f p := rfl

variable [Fintype V]

/-- The finite vertex partition into doubletons and fixed points. -/
theorem card_eq_twice_card_rep_add_fixed (f : V → V) (hf : Function.Involutive f) :
    Fintype.card V = 2 * Fintype.card (Rep f) + #(fixedPoints f) := by
  classical
  have him : univ.filter (fun x ↦ f x ≠ x) = univ.image (lift f) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact (exists_lift_iff f hf x).symm
  have h := card_filter_add_card_filter_not (s := univ) (fun x ↦ f x = x)
  rw [him, card_image_of_injective _ (lift_injective f hf)] at h
  have hfix : univ.filter (fun x ↦ f x = x) = fixedPoints f := by ext; simp [fixedPoints]
  rw [hfix] at h
  simpa only [card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm, add_comm]
    using h.symm

/-- Every common neighbor downstairs contributes two different common neighbors
upstairs, for *any* choice of the lifts of the endpoints. -/
theorem two_mul_cg_quotient_le_lift (G : SimpleGraph V) (f : V → V)
    (hf : Function.Involutive f) (a b : Rep f) (i j : Fin 2) :
    2 * cg (quotientGraph G f) a b ≤ cg G (lift f (a,i)) (lift f (b,j)) := by
  classical
  let S := cn (quotientGraph G f) a b ×ˢ (univ : Finset (Fin 2))
  have hm : Set.MapsTo (lift f) (↑S) (↑(cn G (lift f (a,i)) (lift f (b,j)))) := by
    rintro ⟨c,k⟩ hp
    obtain ⟨hac, hbc⟩ := mem_cn.mp (mem_product.mp hp).1
    exact mem_cn.mpr ⟨hac.2 i k, hbc.2 j k⟩
  simpa only [S, cg, card_product, card_univ, Fintype.card_fin, mul_comm]
    using card_le_card_of_injOn (lift f) hm (lift_injective f hf).injOn

theorem two_mul_cg_quotient_le (G : SimpleGraph V) (f : V → V)
    (hf : Function.Involutive f) (a b : Rep f) :
    2 * cg (quotientGraph G f) a b ≤ cg G a.val b.val :=
  two_mul_cg_quotient_le_lift G f hf a b 0 0

theorem cg_self_eq_degree {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (x : W) : cg G x x = G.degree x := by
  classical
  have h : cn G x x = G.neighborFinset x := by ext; simp
  rw [cg, h, card_neighborFinset_eq_degree]

theorem two_mul_degree_quotient_le (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V)
    (hf : Function.Involutive f) (a : Rep f) :
    2 * (quotientGraph G f).degree a ≤ G.degree a.val := by
  simpa only [cg_self_eq_degree] using two_mul_cg_quotient_le G f hf a a

theorem quotient_maxDegree_le (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V)
    (hf : Function.Involutive f) (D : ℕ) (hd : ∀ x, G.degree x ≤ D) :
    (quotientGraph G f).maxDegree ≤ D := by
  apply (quotientGraph G f).maxDegree_le_of_forall_degree_le
  intro a
  have h := (two_mul_degree_quotient_le G f hf a).trans (hd a.val)
  omega

/-- Only the ordered pairs of representatives are needed to pay for the excess. -/
theorem quotient_excess_le (G : SimpleGraph V) (f : V → V) (hf : Function.Involutive f) :
    excess (quotientGraph G f) 1 ≤ excess G 2 := by
  classical
  let e₁ : Rep f ↪ V := Function.Embedding.subtype _
  let e := e₁.prodMap e₁
  let g (p : V × V) := if p.1 ≠ p.2 then cg G p.1 p.2 - 2 else 0
  calc
    excess (quotientGraph G f) 1 ≤ ∑ p : Rep f × Rep f, g (e p) := by
      apply sum_le_sum
      rintro ⟨a,b⟩ _
      by_cases h : a = b
      · subst b; simp [g, e, e₁]
      · have h' : a.val ≠ b.val := fun h₁ ↦ h (Subtype.ext h₁)
        calc
          _ = cg (quotientGraph G f) a b - 1 := if_pos h
          _ ≤ cg G a.val b.val - 2 := by
            have hcg := two_mul_cg_quotient_le G f hf a b
            omega
          _ = _ := (if_pos h').symm
    _ = ∑ p ∈ univ.map e, g p := (sum_map _ _ _).symm
    _ ≤ ∑ p, g p := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = excess G 2 := by
      apply sum_congr rfl
      intro p _
      by_cases h : p.1 ≠ p.2 <;> simp [g, h]

end
end Erdos713.Twins
