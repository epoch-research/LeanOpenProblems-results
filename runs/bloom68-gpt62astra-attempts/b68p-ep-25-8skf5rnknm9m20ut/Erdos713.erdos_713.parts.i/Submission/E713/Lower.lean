import Submission.E713.Basic

/-!
# A ternary lower bound for the double-square graph

The vertices are pairs `(x,A)` with `x` in a field of characteristic three and `A`
in its additive quotient by the prime field. Adjacency means `[xy] = A + B`,
with loops deleted.
-/

namespace E713
namespace Ternary

variable (K : Type*) [Field K] [Algebra (ZMod 3) K]

/-- The embedded copy of the additive group of the prime field. -/
def constants : AddSubgroup K := (algebraMap (ZMod 3) K).toAddMonoidHom.range

abbrev Height := K ⧸ constants K
abbrev Vertex := K × Height K
abbrev proj : K →+ Height K := QuotientAddGroup.mk' (constants K)

def graph : SimpleGraph (Vertex K) where
  Adj u v := u ≠ v ∧ proj K (u.1 * v.1) = u.2 + v.2
  symm.symm := by
    intro u v h
    exact ⟨h.1.symm, by rw [mul_comm v.1 u.1, add_comm v.2 u.2]; exact h.2⟩
  loopless.irrefl := fun _ h ↦ h.1 rfl

lemma card_constants : Nat.card (constants K) = 3 := by
  change Nat.card (Set.range (algebraMap (ZMod 3) K)) = 3
  rw [Nat.card_range_of_injective (algebraMap (ZMod 3) K).injective,
    Nat.card_eq_fintype_card, ZMod.card]

abbrev F (k : ℕ) := GaloisField 3 (k + 1)

lemma card_field (k : ℕ) : Nat.card (F k) = 3 ^ (k + 1) :=
  GaloisField.card 3 (k + 1) (Nat.succ_ne_zero k)

lemma card_vertex (k : ℕ) : Nat.card (Vertex (F k)) = 3 ^ (2 * k + 1) := by
  have h := (constants (F k)).card_eq_card_quotient_mul_card_addSubgroup
  rw [card_field, card_constants, pow_succ] at h
  change 3 ^ k * 3 = Nat.card (Height (F k)) * 3 at h
  have hh : Nat.card (Height (F k)) = 3 ^ k := by omega
  rw [Nat.card_prod, card_field, hh, ← pow_add, show k + 1 + k = 2 * k + 1 by omega]

/-- All first coordinates other than the one of `u` give distinct neighbors. -/
lemma degree_lower [Fintype K] [Fintype (Height K)] [DecidableRel (graph K).Adj]
    (u : Vertex K) : Fintype.card K - 1 ≤ (graph K).degree u := by
  classical
  let f (x : K) : Vertex K := (x, proj K (u.1 * x) - u.2)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    Fintype.card K - 1 = (Finset.univ.erase u.1).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn f (by
      intro x hx
      apply ((graph K).mem_neighborFinset u (f x)).mpr
      exact ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (congrArg Prod.fst h).symm,
        by dsimp [f]; abel⟩) (fun _ _ _ _ h ↦ congrArg Prod.fst h)

/-- The common neighbors of a pair have distinct first coordinates. -/
private lemma fst_ne {a b p : Vertex K} (ha : (graph K).Adj a p) (hb : (graph K).Adj b p)
    (hne : a ≠ b) : a.1 ≠ b.1 := by
  intro h
  apply hne
  refine Prod.ext h (add_right_cancel (b := p.2) ?_)
  calc a.2 + p.2 = proj K (a.1 * p.1) := ha.2.symm
       _ = proj K (b.1 * p.1) := by rw [h]
       _ = b.2 + p.2 := hb.2

/-- Subtracting the four incidence equations of a rectangle in the quotient. -/
private lemma rectangle {a b p r : Vertex K}
    (hap : (graph K).Adj a p) (har : (graph K).Adj a r)
    (hbp : (graph K).Adj b p) (hbr : (graph K).Adj b r) :
    (b.1 - a.1) * (p.1 - r.1) ∈ constants K := by
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change proj K ((b.1 - a.1) * (p.1 - r.1)) = 0
  simp only [sub_mul, mul_sub, map_sub, hap.2, har.2, hbp.2, hbr.2]
  abel

/-- The two distinct nonzero constants cancel. -/
private lemma sum_constants {s t : K} (hs : s ∈ constants K) (ht : t ∈ constants K)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hne : s ≠ t) : s + t = 0 := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := ht
  change algebraMap (ZMod 3) K i = s at hi
  change algebraMap (ZMod 3) K j = t at hj
  subst s t
  have ternary : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x ≠ y → x + y = 0 := by decide
  have hij := ternary i j (fun h ↦ hs0 (by simp [h])) (fun h ↦ ht0 (by simp [h]))
    (fun h ↦ hne (congrArg _ h))
  rw [← map_add, hij, map_zero]

variable [CharP K 3]

omit [Algebra (ZMod 3) K] in
private lemma field_three (x : K) : x + x + x = 0 := by
  calc x + x + x = 3 * x := by ring
       _ = 0 := by rw [show (3 : K) = 0 from CharP.cast_eq_zero K 3, zero_mul]

private lemma height_three (y : Height K) : y + y + y = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (constants K) y
  rw [← map_add, ← map_add, field_three, map_zero]

/-- Each `K_{3,2}` in the graph has a zero-sum triple on its three-vertex side. -/
lemma gate_sum {a b c p r : Vertex K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hpr : p ≠ r)
    (hap : (graph K).Adj a p) (har : (graph K).Adj a r)
    (hbp : (graph K).Adj b p) (hbr : (graph K).Adj b r)
    (hcp : (graph K).Adj c p) (hcr : (graph K).Adj c r) : a + b + c = 0 := by
  have hd := sub_ne_zero.mpr (fst_ne K hap.symm har.symm hpr)
  have hab' := fst_ne K hap hbp hab
  have hac' := fst_ne K hap hcp hac
  have hbc' := fst_ne K hbp hcp hbc
  have hsum := sum_constants K (rectangle K hap har hbp hbr) (rectangle K hap har hcp hcr)
    (mul_ne_zero (sub_ne_zero.mpr hab'.symm) hd) (mul_ne_zero (sub_ne_zero.mpr hac'.symm) hd)
    (fun h ↦ hbc' (sub_left_inj.mp (mul_right_cancel₀ hd h)))
  rw [← add_mul] at hsum
  have hbase := (mul_eq_zero.mp hsum).resolve_right hd
  have hfirst : a.1 + b.1 + c.1 = 0 := by
    linear_combination (norm := abel) hbase + field_three K a.1
  have hheight : proj K ((a.1 + b.1 + c.1) * p.1) = 0 := by rw [hfirst, zero_mul, map_zero]
  simp only [add_mul, map_add, hap.2, hbp.2, hcp.2] at hheight
  refine Prod.ext hfirst ?_
  change a.2 + b.2 + c.2 = 0
  linear_combination (norm := abel) hheight - height_three K p.2

private abbrev state (i : Fin 2) (j : Fin 4) : VJ := .inl (.inl (i, j))
private abbrev pigment (h : Fin 5) : VJ := .inl (.inr h)
private abbrev witness (g : Gate) (b : Fin 2) : VJ := .inr (g, b)

private lemma cycle_word {A : Type*} [AddCommGroup A] {a b c d h k l m : A}
    (e₀ : a + b + h = 0) (e₁ : b + c + k = 0) (e₂ : c + d + l = 0) (e₃ : d + a + m = 0) :
    m = h - k + l := by
  linear_combination (norm := abel) e₃ - e₂ + e₁ - e₀

/-- Both squares would have the same terminal color. -/
lemma free : J.Free (graph K) := by
  rintro ⟨f⟩
  have gate (i : Fin 2) (j : Fin 4) :
      f (state i j) + f (state i (j + 1)) + f (pigment (color (i, j))) = 0 := by
    have left (b : Fin 2) : (graph K).Adj (f (state i j)) (f (witness (i, j) b)) :=
      f.toHom.map_adj (show J.Adj (state i j) (witness (i, j) b) from Or.inl rfl)
    have right (b : Fin 2) : (graph K).Adj (f (state i (j + 1))) (f (witness (i, j) b)) :=
      f.toHom.map_adj (show J.Adj (state i (j + 1)) (witness (i, j) b) from Or.inr rfl)
    have colored (b : Fin 2) : (graph K).Adj (f (pigment (color (i, j)))) (f (witness (i, j) b)) :=
      f.toHom.map_adj (show J.Adj (pigment (color (i, j))) (witness (i, j) b) from rfl)
    refine gate_sum K ?_ ?_ ?_ ?_ (left 0) (left 1) (right 0) (right 1) (colored 0) (colored 1)
    · exact f.injective.ne ((by decide : ∀ x y, state x y ≠ state x (y + 1)) i j)
    · exact f.injective.ne (by simp [state, pigment])
    · exact f.injective.ne (by simp [state, pigment])
    · exact f.injective.ne (by simp [witness])
  have word (i : Fin 2) :
      f (pigment (color (i, 3))) = f (pigment 0) - f (pigment 1) + f (pigment 2) :=
    cycle_word (gate i 0) (gate i 1) (gate i 2) (gate i 3)
  exact (by decide : pigment 3 ≠ pigment 4) (f.injective ((word 0).trans (word 1).symm))

end Ternary

open Ternary in
/-- Lower bound from the ternary graph on `3^(2k+1)` vertices. -/
theorem lower (k : ℕ) :
    3 ^ (2 * k + 1) * (3 ^ (k + 1) - 1) ≤ 2 * SimpleGraph.extremalNumber (3 ^ (2 * k + 1)) J := by
  classical
  let : Fintype (F k) := Fintype.ofFinite _
  let : Fintype (Height (F k)) := Fintype.ofFinite _
  have hq : Fintype.card (F k) = 3 ^ (k + 1) := by rw [Fintype.card_eq_nat_card, card_field]
  have hn : Fintype.card (Vertex (F k)) = 3 ^ (2 * k + 1) := by
    rw [Fintype.card_eq_nat_card, card_vertex]
  let G := graph (F k)
  have hd (u : Vertex (F k)) : 3 ^ (k + 1) - 1 ≤ G.degree u := hq ▸ degree_lower (F k) u
  calc
    3 ^ (2 * k + 1) * (3 ^ (k + 1) - 1) = ∑ _ : Vertex (F k), (3 ^ (k + 1) - 1 : ℕ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hn]
    _ ≤ ∑ u : Vertex (F k), G.degree u := Finset.sum_le_sum fun u _ ↦ hd u
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    _ ≤ 2 * SimpleGraph.extremalNumber (3 ^ (2 * k + 1)) J := by
      rw [← hn]
      exact Nat.mul_le_mul_left 2 (SimpleGraph.card_edgeFinset_le_extremalNumber (free (F k)))

end E713
