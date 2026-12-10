import FormalConjecturesUtil

/-! Common-neighborhood and nested double-counting API for the link stability argument. -/
open Finset SimpleGraph
open scoped BigOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Lac713
namespace Stability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Common neighbors (the diagonal is the full neighborhood). -/
def cn (G : SimpleGraph V) [DecidableRel G.Adj] (x z : V) : Finset V :=
  G.neighborFinset x ∩ G.neighborFinset z

def degSum (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := ∑ y, (G.degree y : ℝ)

/-- `tube y x` consists of the close partners of `y` in `N(x)`, including `y` when adjacent.
Only the four listed properties matter; in particular restriction to subgraphs is allowed. -/
structure Profile (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) where
  clean : V → V → Prop
  symm : ∀ x z, clean x z → clean z x
  tube : V → V → Finset V
  in_nbr : ∀ y x, tube y x ⊆ G.neighborFinset x
  capture : ∀ x z, clean x z → ∀ y ∈ cn G x z, cn G x z ⊆ tube y x
  high : ∀ y x v, v ∈ G.neighborFinset x → L ≤ (cn G y v).card → v ∈ tube y x

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ}

noncomputable def badMass (G : SimpleGraph V) [DecidableRel G.Adj] (ok : V → V → Prop) : ℝ :=
  open scoped Classical in ∑ x, ∑ z, if ok x z then 0 else ((cn G x z).card : ℝ)

/-- Swap ordered edge endpoints. -/
lemma edge_swap (f : V → V → ℝ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, f x y) = ∑ y, ∑ x ∈ G.neighborFinset y, f x y := by
  simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [G.adj_comm]

/-- Count walks grouped by ordered endpoint pair or by midpoint. -/
lemma cn_swap (f : V → V → V → ℝ) :
    (∑ x, ∑ z, ∑ y ∈ cn G x z, f x y z) =
      ∑ y, ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y, f x y z := by
  classical
  have hcn (x z : V) : cn G x z = univ.filter fun y => G.Adj y x ∧ G.Adj y z := by
    ext y; simp only [cn, mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
    exact and_congr (G.adj_comm _ _) (G.adj_comm _ _)
  simp_rw [hcn, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  have hite (x y z : V) : (if G.Adj y x then (if G.Adj y z then f x y z else 0) else 0) =
      if G.Adj y x ∧ G.Adj y z then f x y z else 0 := by split_ifs <;> aesop
  have hdist (x y : V) : (if G.Adj y x then ∑ z, if G.Adj y z then f x y z else 0 else 0) =
      ∑ z, if G.Adj y x ∧ G.Adj y z then f x y z else 0 := by
    by_cases hx : G.Adj y x <;> simp [hx]
  simp_rw [hdist]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma total_cn : (∑ x, ∑ z, ((cn G x z).card : ℝ)) = ∑ y, (G.degree y : ℝ)^2 := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree, ← sq]
    using cn_swap (G := G) (fun _ _ _ => 1)

/-- The edge budget controls total Tube size without midpoint-degree weighting. -/
lemma total_tube_le (P : Profile G L) {B : ℝ}
    (hb : ∀ y x, G.Adj y x → (P.tube y x).card + ((P.tube x y).card : ℝ) ≤ 2*B) :
    (∑ y, ∑ x ∈ G.neighborFinset y, ((P.tube y x).card : ℝ)) ≤ B*degSum G := by
  have H := Finset.sum_le_sum (s := (univ : Finset V)) fun y _ =>
    Finset.sum_le_sum (s := G.neighborFinset y) fun x hx => hb y x ((G.mem_neighborFinset _ _).mp hx)
  simp only [Finset.sum_add_distrib, Finset.sum_const, card_neighborFinset_eq_degree,
    nsmul_eq_mul, degSum] at H ⊢
  rw [edge_swap (G := G) (fun x y => ((P.tube y x).card : ℝ)), ← Finset.sum_mul] at H
  linarith

lemma cn_mono {H : SimpleGraph V} [DecidableRel H.Adj] (h : H ≤ G) (x z : V) :
    cn H x z ⊆ cn G x z := fun y hy => by
  simp only [cn, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy ⊢
  exact ⟨h hy.1, h hy.2⟩

/-- Restrict a profile, keeping the clean test and the old heavy pairs. -/
def Profile.restrict (P : Profile G L) {H : SimpleGraph V} [DecidableRel H.Adj] (h : H ≤ G) :
    Profile H L where
  clean := P.clean
  symm := P.symm
  tube y x := P.tube y x ∩ H.neighborFinset x
  in_nbr _ _ := Finset.inter_subset_right
  capture x z hgood y hy v hv := Finset.mem_inter.mpr
    ⟨P.capture x z hgood y (cn_mono h _ _ hy) (cn_mono h _ _ hv), (Finset.mem_inter.mp hv).1⟩
  high y x v hv hc := Finset.mem_inter.mpr ⟨P.high _ _ _ ((G.mem_neighborFinset _ _).mpr (h
      ((H.mem_neighborFinset _ _).mp hv))) (hc.trans (Finset.card_le_card (cn_mono h _ _))), hv⟩

lemma Profile.restrict_budget (P : Profile G L) {H : SimpleGraph V} [DecidableRel H.Adj]
    (h : H ≤ G) {B : ℝ}
    (hb : ∀ y x, G.Adj y x → (P.tube y x).card + ((P.tube x y).card : ℝ) ≤ 2*B)
    (y x : V) (hy : H.Adj y x) :
    ((P.restrict h).tube y x).card + (((P.restrict h).tube x y).card : ℝ) ≤ 2*B := by
  exact (add_le_add (by exact_mod_cast Finset.card_le_card (inter_subset_left :
    (P.restrict h).tube y x ⊆ P.tube y x)) (by exact_mod_cast Finset.card_le_card (inter_subset_left :
    (P.restrict h).tube x y ⊆ P.tube x y))).trans (hb y x (h hy))

lemma badMass_mono {H : SimpleGraph V} [DecidableRel H.Adj] (h : H ≤ G) (ok : V → V → Prop) :
    badMass H ok ≤ badMass G ok := by
  classical
  apply Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
  by_cases hp : ok x z
  · simp only [hp, ↓reduceIte, le_refl]
  · simpa only [hp, ↓reduceIte, Nat.cast_le] using Finset.card_le_card (cn_mono h x z)

end Stability
end Lac713
