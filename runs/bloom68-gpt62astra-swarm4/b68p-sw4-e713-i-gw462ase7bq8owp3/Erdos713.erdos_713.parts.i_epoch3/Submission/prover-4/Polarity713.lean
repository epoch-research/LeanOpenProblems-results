import FormalConjecturesUtil

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # A fifteen-vertex incidence graph and the affine polarity graphs

`H` is an ordinary simple graph: its vertices are the disjoint union of eight point labels
and seven line labels. Its adjacency relation is the symmetrized incidence matrix below.
-/

namespace Erdos713.Polarity

open Finset

inductive Point where
  | o | x1 | x2 | y1 | y2 | a | b | c
  deriving DecidableEq

inductive Line where
  | A | B | C | L11 | L12 | L21 | L22
  deriving DecidableEq

open Point Line

instance : Fintype Point := ⟨{o, x1, x2, y1, y2, a, b, c}, by rintro ⟨⟩ <;> decide⟩
instance : Fintype Line := ⟨{A, B, C, L11, L12, L21, L22}, by rintro ⟨⟩ <;> decide⟩

/-- The columns of the point-by-line incidence matrix, given by their supports. -/
def column : Line → Finset Point
  | A => {o, x1, x2}
  | B => {o, y1, y2}
  | C => {o, a, b, c}
  | L11 => {x1, y1, a}
  | L12 => {x1, y2, b}
  | L21 => {x2, y1, b}
  | L22 => {x2, y2, c}

abbrev Vertex := Point ⊕ Line

/-- The ordinary incidence graph of the matrix. -/
def H : SimpleGraph Vertex where
  Adj
    | .inl p, .inr l => p ∈ column l
    | .inr l, .inl p => p ∈ column l
    | _, _ => False
  symm := ⟨by rintro (p|l) (q|k) h <;> exact h⟩
  loopless := ⟨by rintro (p|l) <;> exact id⟩

instance : DecidableRel H.Adj := by
  rintro (p|l) (q|k) <;> unfold H <;> dsimp <;> infer_instance

theorem card_vertex : Fintype.card Vertex = 15 := by decide

theorem H_isBipartite : H.IsBipartite := by
  refine ⟨⟨Sum.elim (fun _ => 0) (fun _ => 1), ?_⟩⟩
  rintro (p|l) (q|k) h
  · cases h
  · exact (by decide : (0 : Fin 2) ≠ 1)
  · exact (by decide : (1 : Fin 2) ≠ 0)
  · cases h

theorem H_two_edges : 2 ≤ H.edgeFinset.card := by
  apply le_trans _ (H.degree_le_card_edgeFinset (.inl o))
  decide

/-- The affine polarity graph, with its loops removed. -/
def polarity (K : Type*) [Field K] : SimpleGraph (K × K) where
  Adj u v := u ≠ v ∧ u.2 + v.2 = u.1 * v.1
  symm := ⟨fun u v h => ⟨h.1.symm, by simpa only [add_comm, mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (K : Type*) [Field K] [DecidableEq K] : DecidableRel (polarity K).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ u.2 + v.2 = u.1 * v.1))

open scoped Classical in
/-- At `u`, each first coordinate other than `u.1` gives a different neighbor. -/
theorem polarity_degree {K : Type*} [Field K] [Fintype K] (u : K × K) :
    Fintype.card K - 1 ≤ (polarity K).degree u := by
  let f : K ↪ K × K := ⟨fun t => (t, u.1 * t - u.2), fun _ _ h => congrArg Prod.fst h⟩
  have hs : (univ.erase u.1).map f ⊆ (polarity K).neighborFinset u := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hv
    apply ((polarity K).mem_neighborFinset _ _).2
    refine ⟨fun he => (ne_of_mem_erase ht) (congrArg Prod.fst he.symm), ?_⟩
    change u.2 + (u.1 * t - u.2) = u.1 * t
    ring
  simpa only [card_map, card_erase_of_mem (mem_univ _), card_univ,
    SimpleGraph.card_neighborFinset_eq_degree] using card_le_card hs

open scoped Classical in
/-- Twice the edge count in a field of order `q` is at least `q²(q − 1)`. -/
theorem polarity_edges (K : Type*) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    q^2 * (q-1) ≤ 2 * (polarity K).edgeFinset.card := by
  subst q
  rw [← (polarity K).sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _ : K × K, (Fintype.card K - 1) := by simp [Fintype.card_prod, pow_two]
    _ ≤ _ := Finset.sum_le_sum fun u _ => polarity_degree u

variable {K : Type*} [Field K]

/-- Just the equation in the polarity adjacency relation, without the loop exclusion. -/
def Incident (p l : K × K) : Prop := p.2 + l.2 = p.1 * l.1

theorem Incident.symm {p l : K × K} (h : Incident p l) : Incident l p := by
  simpa only [Incident, add_comm, mul_comm] using h

/-- On any one of the affine lines the first coordinate determines the point. -/
theorem Incident.eq_of_fst_eq {p q l : K × K} (hp : Incident p l) (hq : Incident q l)
    (h : p.1 = q.1) : p = q := by
  apply Prod.ext h
  unfold Incident at hp hq
  rw [h] at hp
  exact add_right_cancel (hp.trans hq.symm)

theorem Incident.fst_ne {p q l : K × K} (hp : Incident p l) (hq : Incident q l)
    (h : p ≠ q) : p.1 ≠ q.1 := fun he => h (hp.eq_of_fst_eq hq he)

/-- The same quantity `L.1*O.1 - L.2 - O.2` is obtained on every ray of the pencil. -/
theorem transversal_product {O A X L : K × K}
    (hoA : Incident O A) (hxA : Incident X A) (hxL : Incident X L) :
    (X.1 - O.1) * (A.1 - L.1) = L.1 * O.1 - L.2 - O.2 := by
  unfold Incident at *
  linear_combination hoA - hxA + hxL

private lemma reciprocal_identity {a b c l u x y z : K}
    (hx : x * (a-l) = u) (hy : y * (b-l) = u) (hz : z * (c-l) = u) (hu : u ≠ 0) :
    (b-a)/z = (b-c)/x + (c-a)/y := by
  have scale (w d : K) (hw : w * (d-l) = u) (r : K) : r / w = r * (d-l) / u := by
    have hw0 : w ≠ 0 := fun he => hu (by simpa [he] using hw.symm)
    apply (div_eq_div_iff hw0 hu).2
    rw [← hw]
    ring
  rw [scale z c hz, scale x a hx, scale y b hy, ← add_div]
  congr 1
  ring

/-- The transversal identity, valid in *any* characteristic. Distinct points on `A`
force `X.1-O.1 ≠ 0`; distinct lines through `X` force `A.1-L.1 ≠ 0`. Thus their product
is nonzero, and so are the corresponding factors on `B` and `C`. -/
theorem transversal_identity {O A B C X Y Z L : K × K}
    (hoA : Incident O A) (hoB : Incident O B) (hoC : Incident O C)
    (hxA : Incident X A) (hyB : Incident Y B) (hzC : Incident Z C)
    (hxL : Incident X L) (hyL : Incident Y L) (hzL : Incident Z L)
    (hxo : X ≠ O) (hAL : A ≠ L) :
    (B.1-A.1)/(Z.1-O.1) = (B.1-C.1)/(X.1-O.1) + (C.1-A.1)/(Y.1-O.1) := by
  have hx := transversal_product hoA hxA hxL
  have hy := transversal_product hoB hyB hyL
  have hz := transversal_product hoC hzC hzL
  apply reciprocal_identity hx hy hz
  rw [← hx]
  exact mul_ne_zero (sub_ne_zero.mpr (hxA.fst_ne hoA hxo))
    (sub_ne_zero.mpr (hxA.symm.fst_ne hxL.symm hAL))

/-- In an additive rectangle with equal off-diagonal entries, characteristic two
forces the two diagonal entries to be equal as well. -/
private lemma charTwo_rectangle [CharP K 2] {x₁ x₂ y₁ y₂ d₁ m d₂ : K}
    (h11 : d₁ = x₁ + y₁) (h12 : m = x₁ + y₂) (h21 : m = x₂ + y₁) (h22 : d₂ = x₂ + y₂) :
    d₁ = d₂ := by
  linear_combination h11 - h22 - h12 + h21 + (y₁-y₂) * (CharTwo.two_eq_zero (R := K))

/-- The polarity graph has no copy of the incidence graph in characteristic two.
Only edges, not nonedges, are used from the hypothetical injective homomorphism. -/
theorem polarity_free (K : Type*) [Field K] [CharP K 2] : H.Free (polarity K) := by
  rintro ⟨f⟩
  let P : Point → K × K := fun p => f (.inl p)
  let Q : Line → K × K := fun l => f (.inr l)
  have pinj : Function.Injective P := fun _ _ h => Sum.inl.inj (f.injective h)
  have qinj : Function.Injective Q := fun _ _ h => Sum.inr.inj (f.injective h)
  have inc {p : Point} {l : Line} (h : p ∈ column l) : Incident (P p) (Q l) :=
    (f.toHom.map_rel (show H.Adj (.inl p) (.inr l) from h)).2
  have hoA := inc (p := o) (l := A) (by decide)
  have hoB := inc (p := o) (l := B) (by decide)
  have hoC := inc (p := o) (l := C) (by decide)
  let X := fun p => ((Q B).1 - (Q C).1) / ((P p).1 - (P o).1)
  let Y := fun p => ((Q C).1 - (Q A).1) / ((P p).1 - (P o).1)
  let Z := fun p => ((Q B).1 - (Q A).1) / ((P p).1 - (P o).1)
  have trans (x y z : Point) (l : Line)
      (h : x ≠ o ∧ A ≠ l ∧ x ∈ column A ∧ y ∈ column B ∧ z ∈ column C ∧
        x ∈ column l ∧ y ∈ column l ∧ z ∈ column l) : Z z = X x + Y y := by
    obtain ⟨hxo, hAl, hxA, hyB, hzC, hxl, hyl, hzl⟩ := h
    exact transversal_identity hoA hoB hoC (inc hxA) (inc hyB) (inc hzC)
      (inc hxl) (inc hyl) (inc hzl) (pinj.ne hxo) (qinj.ne hAl)
  have he : Z a = Z c := charTwo_rectangle
    (trans x1 y1 a L11 (by decide)) (trans x1 y2 b L12 (by decide))
    (trans x2 y1 b L21 (by decide)) (trans x2 y2 c L22 (by decide))
  have hBA : (Q B).1 - (Q A).1 ≠ 0 :=
    sub_ne_zero.mpr (hoB.symm.fst_ne hoA.symm (qinj.ne (by decide)))
  have hac : (P a).1 = (P c).1 := by
    simpa only [Z, div_eq_mul_inv, mul_right_inj' hBA, inv_inj, sub_left_inj] using he
  have hpa := inc (p := a) (l := C) (by decide)
  have hpc := inc (p := c) (l := C) (by decide)
  exact (by decide : a ≠ c) (pinj (hpa.eq_of_fst_eq hpc hac))

end Erdos713.Polarity
