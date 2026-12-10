import Submission.Support.ReplicationEdges

/-!
# Filling every order with complete and partial replicated blocks

A final partial block gives arbitrary large orders. No assertion that adding
isolated vertices preserves forbidden-graph freeness is needed.
-/

namespace Erdos713
namespace BoundaryReplication

open SimpleGraph
open scoped Classical

noncomputable section

/-- Complete blocks, with an additional partially filled block. -/
abbrev FillVertex {W : Type*} (S D : Finset W) (k t : ℕ) :=
  S ⊕ ((Fin k × Remainder S D) ⊕ Fin t)

def fillMap {W : Type*} {S D : Finset W} {k t : ℕ}
    (e : Fin t ↪ Remainder S D) : FillVertex S D k t → RepVertex S D ℕ
  | .inl s => .inl s
  | .inr (.inl (i, r)) => .inr (i.val, r)
  | .inr (.inr j) => .inr (k, e j)

lemma fillMap_injective {W : Type*} {S D : Finset W} {k t : ℕ}
    (e : Fin t ↪ Remainder S D) : Function.Injective (fillMap (k := k) e) := by
  intro x y h
  cases x with
  | inl s =>
    cases y with
    | inl t => simpa [fillMap] using h
    | inr y => cases y <;> simp_all [fillMap]
  | inr x =>
    cases y with
    | inl s => cases x <;> simp_all [fillMap]
    | inr y =>
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          simp only [fillMap, Sum.inr.injEq, Prod.mk.injEq] at h
          exact congrArg (fun z => Sum.inr (Sum.inl z)) (Prod.ext (Fin.ext h.1) h.2)
        | inr y =>
          have hi : x.1.val = k := (Prod.mk.inj (Sum.inr.inj h)).1
          exact (x.1.isLt.ne hi).elim
      | inr x =>
        cases y with
        | inl y =>
          have hi : k = y.1.val := (Prod.mk.inj (Sum.inr.inj h)).1
          exact (y.1.isLt.ne hi.symm).elim
        | inr y =>
          have hxy : e x = e y := (Prod.mk.inj (Sum.inr.inj h)).2
          exact congrArg (fun z => Sum.inr (Sum.inr z)) (e.injective hxy)

def fillGraph {W : Type*} (G : SimpleGraph W) {S D : Finset W} {k t : ℕ}
    (e : Fin t ↪ Remainder S D) : SimpleGraph (FillVertex S D k t) :=
  (graph G S D ℕ).comap (fillMap e)

lemma free_fillGraph {V W : Type*} [Fintype V]
    {F : SimpleGraph V} {G : SimpleGraph W} {S D : Finset W} {k t : ℕ}
    (e : Fin t ↪ Remainder S D) (hfree : F.Free G) (hrob : Robust F G S D) :
    F.Free (fillGraph G (k := k) e) := by
  intro hc
  apply free_graph hfree hrob
  apply hc.trans
  exact ⟨{ toHom := { toFun := fillMap e, map_rel' := fun h => h }
           injective' := fillMap_injective e }⟩

/-- The complete blocks sit inside the partially filled host. -/
def completeCopy {W : Type*} (G : SimpleGraph W) {S D : Finset W} {k t : ℕ}
    (e : Fin t ↪ Remainder S D) : Copy (graph G S D (Fin k)) (fillGraph G (k := k) e) where
  toHom :=
    { toFun := fun x => match x with
        | .inl s => .inl s
        | .inr r => .inr (.inl r)
      map_rel' := by
        intro x y h
        cases x with
        | inl s =>
          cases y <;> simpa [fillGraph, fillMap, graph, project, tag] using h
        | inr r =>
          cases y with
          | inl s => simpa [fillGraph, fillMap, graph, project, tag] using h
          | inr q =>
            simp only [graph, project, tag, Option.some.injEq] at h
            change G.Adj r.2.val q.2.val ∧ _
            refine ⟨h.1, ?_⟩
            intro i j hi hj
            simp only [fillMap, tag, Option.some.injEq] at hi hj
            exact hi.symm.trans ((congrArg Fin.val (h.2 r.1 q.1 rfl rfl)).trans hj) }
  injective' := by
    intro x y h
    cases x <;> cases y <;> simp_all

lemma copy_card_edges_le {A B : Type*} [Fintype A] [Fintype B]
    {H : SimpleGraph A} {K : SimpleGraph B} (f : Copy H K) :
    H.edgeFinset.card ≤ K.edgeFinset.card := by
  simpa only [card_edgeSet] using Fintype.card_le_of_embedding f.mapEdgeSet

/-- At every order `m ≥ |S|`, the complete blocks in the quotient-remainder
construction supply the expected lower bound. -/
theorem quotient_mul_kept_le_extremalNumber {V W : Type*} [Fintype V] [Fintype W]
    {F : SimpleGraph V} {G : SimpleGraph W} {S D : Finset W}
    (hfree : F.Free G) (hrob : Robust F G S D)
    (hr : 0 < Fintype.card (Remainder S D)) (m : ℕ) (hm : S.card ≤ m) :
    ((m - S.card) / Fintype.card (Remainder S D)) *
      (keptGraph G S D).edgeFinset.card ≤ extremalNumber m F := by
  let r := Fintype.card (Remainder S D)
  let k := (m - S.card) / r
  let t := (m - S.card) % r
  have ht : Fintype.card (Fin t) ≤ Fintype.card (Remainder S D) := by
    simpa only [Fintype.card_fin] using (Nat.mod_lt (m - S.card) hr).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ht
  have hcard : Fintype.card (FillVertex S D k t) = m := by
    simp only [FillVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    change S.card + (k * r + t) = m
    dsimp [k, t]
    rw [Nat.mul_comm, Nat.div_add_mod]
    omega
  have hlow := mul_card_kept_le (I := Fin k) G S D
  rw [Fintype.card_fin] at hlow
  exact hlow.trans ((copy_card_edges_le (completeCopy G (k := k) e)).trans
    (by simpa only [hcard] using card_edgeFinset_le_extremalNumber (free_fillGraph (k := k) e hfree hrob)))

/-- If there is no remainder vertex, there are no kept edges. -/
lemma kept_eq_bot_of_remainder_card_zero {W : Type*} [Fintype W]
    (G : SimpleGraph W) (S D : Finset W)
    (hr : Fintype.card (Remainder S D) = 0) : keptGraph G S D = ⊥ := by
  have hempty : IsEmpty (Remainder S D) := Fintype.card_eq_zero_iff.mp hr
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  rcases huv.2.2.2 with hu | hv
  · exact hempty.false ⟨u, hu, huv.2.1⟩
  · exact hempty.false ⟨v, hv, huv.2.2.1⟩


/-- Every robust cleaned block supplies an affine lower bound, with slope
measured against the original host order (which can only decrease the slope). -/
theorem exists_affine_lower {V W : Type*} [Fintype V] [Fintype W]
    {F : SimpleGraph V} {G : SimpleGraph W} {S D : Finset W}
    (hfree : F.Free G) (hrob : Robust F G S D) (hn : 0 < Fintype.card W) :
    ∃ b : ℝ, ∀ m : ℕ,
      ((keptGraph G S D).edgeFinset.card : ℝ) / (Fintype.card W : ℝ) * (m : ℝ) - b ≤
        (extremalNumber m F : ℝ) := by
  let E := (keptGraph G S D).edgeFinset.card
  let n := Fintype.card W
  let r := Fintype.card (Remainder S D)
  by_cases hr : r = 0
  · have he : E = 0 := by
      simp [E, kept_eq_bot_of_remainder_card_zero G S D hr]
    refine ⟨0, ?_⟩
    intro m
    change (E : ℝ) / (n : ℝ) * (m : ℝ) - 0 ≤ _
    simp [he]
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  have hrn : r ≤ n := Fintype.card_le_of_injective
    (fun v : Remainder S D => (v : W)) Subtype.val_injective
  let ρ : ℝ := (E : ℝ) / (n : ℝ)
  have hρ : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg E) (Nat.cast_nonneg n)
  have hcancel : ρ * (n : ℝ) = (E : ℝ) := div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'
  refine ⟨ρ * ((S.card : ℝ) + (n : ℝ)), ?_⟩
  intro m
  change ρ * (m : ℝ) - ρ * ((S.card : ℝ) + (n : ℝ)) ≤ _
  by_cases hm : S.card ≤ m
  · let k := (m - S.card) / r
    have hkn : m ≤ S.card + (k + 1) * n := by
      have hmod := Nat.mod_lt (m - S.card) hrpos
      have hdiv := Nat.div_add_mod (m - S.card) r
      have hmul := Nat.mul_le_mul_left (k + 1) hrn
      dsimp [k] at *
      nlinarith [Nat.sub_add_cancel hm]
    have hkn' : (m : ℝ) ≤ (S.card : ℝ) + ((k : ℝ) + 1) * (n : ℝ) := by
      exact_mod_cast hkn
    have hlow : (k : ℝ) * (E : ℝ) ≤ (extremalNumber m F : ℝ) := by
      exact_mod_cast quotient_mul_kept_le_extremalNumber hfree hrob hrpos m hm
    calc
      ρ * (m : ℝ) - ρ * ((S.card : ℝ) + (n : ℝ)) ≤
          ρ * ((S.card : ℝ) + ((k : ℝ) + 1) * (n : ℝ)) -
            ρ * ((S.card : ℝ) + (n : ℝ)) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hkn' hρ) _
      _ = (k : ℝ) * (ρ * (n : ℝ)) := by ring
      _ = (k : ℝ) * (E : ℝ) := by rw [hcancel]
      _ ≤ (extremalNumber m F : ℝ) := hlow
  · have hm' : (m : ℝ) ≤ (S.card : ℝ) + (n : ℝ) := by exact_mod_cast (show m ≤ S.card + n by omega)
    have := mul_le_mul_of_nonneg_left hm' hρ
    have := Nat.cast_nonneg (α := ℝ) (extremalNumber m F)
    linarith

end
end BoundaryReplication
end Erdos713
