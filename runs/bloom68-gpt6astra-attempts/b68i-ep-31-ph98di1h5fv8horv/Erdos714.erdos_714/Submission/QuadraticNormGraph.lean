import Submission.QuadraticNorm

/-!
# The bipartite quadratic norm graph

Each part consists of `K × Fˣ`, where `K/F` is a quadratic field. Adjacency is
`Norm(A+B)=ab`. Inversion about a third center reduces common neighbors to an
intersection of two norm circles, excluding `K₃,₃` in either orientation.

When `F` has `q` elements the graph has `2q²(q-1)` vertices, is regular of degree
`q²-1`, and has exactly `q²(q-1)(q²-1)` edges.
-/

namespace Erdos714BaseCase

open SimpleGraph

/-- Every three-by-three adjacency grid has a repetition in one of its parts. -/
def HasNoGridThree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c x y z : V⦄,
    G.Adj a x → G.Adj a y → G.Adj a z →
    G.Adj b x → G.Adj b y → G.Adj b z →
    G.Adj c x → G.Adj c y → G.Adj c z →
    a = b ∨ a = c ∨ b = c ∨ x = y ∨ x = z ∨ y = z

/-- The criterion excludes non-induced copies as well. -/
theorem HasNoGridThree.free {V : Type*} {G : SimpleGraph V}
    (h : HasNoGridThree G) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free G := by
  rintro ⟨f⟩
  have hf (i j : Fin 3) : G.Adj (f (.inl i)) (f (.inr j)) :=
    f.toHom.map_rel (by simp [completeBipartiteGraph])
  rcases h (hf 0 0) (hf 0 1) (hf 0 2)
      (hf 1 0) (hf 1 1) (hf 1 2) (hf 2 0) (hf 2 1) (hf 2 2) with
      h | h | h | h | h | h
  all_goals have := f.injective h; simp at this

end Erdos714BaseCase

namespace Erdos714BaseCase.QuadraticNormGraph

open SimpleGraph QuadraticNorm

variable {F : Type*} [Field F] {d : F}

abbrev Point (F : Type*) [Field F] (d : F) := Ext F d × Fˣ

/-- The symmetric relation used between the two parts. -/
def Rel (p q : Point F d) : Prop := norm (p.1 + q.1) = (p.2 : F) * (q.2 : F)

theorem rel_symm {p q : Point F d} (h : Rel p q) : Rel q p := by
  simpa only [Rel, add_comm, mul_comm] using h

/-- A common neighbor distinguishes vertices with the same first coordinate. -/
theorem eq_of_fst_eq {p q w : Point F d} (hp : Rel p w) (hq : Rel q w)
    (h : p.1 = q.1) : p = q := by
  apply Prod.ext h
  apply Units.ext
  apply mul_right_cancel₀ (Units.ne_zero w.2)
  change norm (p.1 + w.1) = (p.2 : F) * (w.2 : F) at hp
  change norm (q.1 + w.1) = (q.2 : F) * (w.2 : F) at hq
  rw [h] at hp
  exact hp.symm.trans hq

variable [Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]

omit [Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)] in
theorem sum_ne_zero {p w : Point F d} (hp : Rel p w) : p.1 + w.1 ≠ 0 := by
  intro h
  have h' : norm (p.1 + w.1) ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  exact h' (by rw [h, map_zero])

/-- Inversion about the third center turns each other adjacency into a norm circle. -/
theorem normalized_circle {p r w : Point F d} (hpr : p.1 ≠ r.1)
    (hp : Rel p w) (hr : Rel r w) :
    norm ((r.1 + w.1)⁻¹ + (p.1 - r.1)⁻¹) =
      ((p.2 : F) / (r.2 : F)) * norm (p.1 - r.1)⁻¹ := by
  have ht := sum_ne_zero hr
  have hs : p.1 - r.1 ≠ 0 := sub_ne_zero.mpr hpr
  have hid : (r.1 + w.1)⁻¹ + (p.1 - r.1)⁻¹ =
      (p.1 + w.1) * (r.1 + w.1)⁻¹ * (p.1 - r.1)⁻¹ := by
    field_simp
    ring
  rw [hid, map_mul, map_mul, map_inv₀, hp, hr]
  field_simp

/-- Three distinct centers have at most two common neighbors. -/
theorem three_common {p q r x y z : Point F d}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpx : Rel p x) (hpy : Rel p y) (hpz : Rel p z)
    (hqx : Rel q x) (hqy : Rel q y) (hqz : Rel q z)
    (hrx : Rel r x) (hry : Rel r y) (hrz : Rel r z) :
    x = y ∨ x = z ∨ y = z := by
  have hp : p.1 ≠ r.1 := fun h => hpr (eq_of_fst_eq hpx hrx h)
  have hq : q.1 ≠ r.1 := fun h => hqr (eq_of_fst_eq hqx hrx h)
  have hc : (p.1 - r.1)⁻¹ ≠ (q.1 - r.1)⁻¹ := by
    intro h
    exact hpq (eq_of_fst_eq hpx hqx (sub_left_injective (inv_injective h)))
  have h := two_circles hc
    ((normalized_circle hp hpx hrx).trans (normalized_circle hp hpy hry).symm)
    ((normalized_circle hp hpx hrx).trans (normalized_circle hp hpz hrz).symm)
    ((normalized_circle hq hqx hrx).trans (normalized_circle hq hqy hry).symm)
    ((normalized_circle hq hqx hrx).trans (normalized_circle hq hqz hrz).symm)
  rcases h with h | h | h
  · exact Or.inl (eq_of_fst_eq (rel_symm hrx) (rel_symm hry)
      (add_left_cancel (inv_injective h)))
  · exact Or.inr (Or.inl (eq_of_fst_eq (rel_symm hrx) (rel_symm hrz)
      (add_left_cancel (inv_injective h))))
  · exact Or.inr (Or.inr (eq_of_fst_eq (rel_symm hry) (rel_symm hrz)
      (add_left_cancel (inv_injective h))))

theorem rel_grid {a b c x y z : Point F d}
    (hax : Rel a x) (hay : Rel a y) (haz : Rel a z)
    (hbx : Rel b x) (hby : Rel b y) (hbz : Rel b z)
    (hcx : Rel c x) (hcy : Rel c y) (hcz : Rel c z) :
    a = b ∨ a = c ∨ b = c ∨ x = y ∨ x = z ∨ y = z := by
  by_cases hab : a = b
  · exact Or.inl hab
  by_cases hac : a = c
  · exact Or.inr (Or.inl hac)
  by_cases hbc : b = c
  · exact Or.inr (Or.inr (Or.inl hbc))
  exact Or.inr (Or.inr (Or.inr
    (three_common hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz)))

variable (F d)

abbrev Vertex := Point F d ⊕ Point F d

/-- The bipartite norm graph. -/
def graph : SimpleGraph (Vertex F d) where
  Adj v w := match v, w with
    | .inl p, .inr q => Rel p q
    | .inr p, .inl q => Rel q p
    | _, _ => False
  symm.symm := by rintro (p | p) (q | q) <;> simp
  loopless.irrefl := by rintro (p | p) <;> simp

instance [DecidableEq F] : DecidableRel (graph F d).Adj := by
  intro v w
  cases v <;> cases w <;> dsimp [graph, Rel] <;> infer_instance

/-- No orientation of the bipartition admits a three-by-three grid. -/
theorem noGridThree : HasNoGridThree (graph F d) := by
  intro a b c x y z hax hay haz hbx hby hbz hcx hcy hcz
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
  all_goals simp only [graph] at hax hay haz hbx hby hbz hcx hcy hcz
  · rcases rel_grid hax hay haz hbx hby hbz hcx hcy hcz with h | h | h | h | h | h
    all_goals simp [h]
  · rcases rel_grid (rel_symm hax) (rel_symm hay) (rel_symm haz)
        (rel_symm hbx) (rel_symm hby) (rel_symm hbz)
        (rel_symm hcx) (rel_symm hcy) (rel_symm hcz) with h | h | h | h | h | h
    all_goals simp [h]

theorem free : (completeBipartiteGraph (Fin 3) (Fin 3)).Free (graph F d) :=
  (noGridThree F d).free

/-- A neighbor is uniquely specified by the nonzero sum of its first coordinate
with that of the fixed vertex. -/
noncomputable def relNeighborsEquiv (p : Point F d) :
    {q : Point F d // Rel p q} ≃ (Ext F d)ˣ where
  toFun q := Units.mk0 (p.1 + q.1.1) (sum_ne_zero q.2)
  invFun s := ⟨((s : Ext F d) - p.1, (Units.map norm.toMonoidHom s) / p.2), by
    dsimp only [Rel]
    rw [Units.val_div_eq_div_val, Units.coe_map, ← add_sub_assoc, add_sub_cancel_left]
    change norm (s : Ext F d) = (p.2 : F) * (norm (s : Ext F d) / (p.2 : F))
    field_simp⟩
  left_inv := by
    intro q
    apply Subtype.ext
    apply Prod.ext
    · change p.1 + q.1.1 - p.1 = q.1.1
      abel
    · apply Units.ext
      dsimp only
      rw [Units.val_div_eq_div_val, Units.coe_map]
      change norm (p.1 + q.1.1) / (p.2 : F) = (q.1.2 : F)
      rw [q.2]
      field_simp
  right_inv := by
    intro s
    apply Units.ext
    change p.1 + ((s : Ext F d) - p.1) = (s : Ext F d)
    abel

/-- Neighbors on the right are parameterized by nonzero extension-field elements. -/
noncomputable def leftNeighborsEquiv (p : Point F d) :
    (graph F d).neighborSet (.inl p) ≃ (Ext F d)ˣ :=
  (show (graph F d).neighborSet (.inl p) ≃ {q : Point F d // Rel p q} from
    { toFun := fun v => match v with
        | ⟨.inl _, h⟩ => h.elim
        | ⟨.inr q, h⟩ => ⟨q, h⟩
      invFun := fun q => ⟨.inr q.1, q.2⟩
      left_inv := by rintro ⟨q | q, h⟩; exact h.elim; rfl
      right_inv := by intro q; rfl }).trans (relNeighborsEquiv F d p)

/-- Symmetry gives the same parameterization on the other side. -/
noncomputable def rightNeighborsEquiv (p : Point F d) :
    (graph F d).neighborSet (.inr p) ≃ (Ext F d)ˣ :=
  (show (graph F d).neighborSet (.inr p) ≃ {q : Point F d // Rel p q} from
    { toFun := fun v => match v with
        | ⟨.inl q, h⟩ => ⟨q, rel_symm h⟩
        | ⟨.inr _, h⟩ => h.elim
      invFun := fun q => ⟨.inl q.1, rel_symm q.2⟩
      left_inv := by rintro ⟨q | q, h⟩; rfl; exact h.elim
      right_inv := by intro q; rfl }).trans (relNeighborsEquiv F d p)

variable [Fintype F] [DecidableEq F]

omit [Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)] in
/-- There are two parts, each with `q²(q-1)` vertices. -/
theorem card_vertex : Fintype.card (Vertex F d) =
    2 * Fintype.card F ^ 2 * (Fintype.card F - 1) := by
  simp only [Vertex, Point, Fintype.card_sum, Fintype.card_prod,
    card_ext, Fintype.card_units]
  ring

/-- Every vertex has `q²-1` neighbors. -/
theorem degree_eq (v : Vertex F d) :
    (graph F d).degree v = Fintype.card F ^ 2 - 1 := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  cases v with
  | inl p => rw [Fintype.card_congr (leftNeighborsEquiv F d p), Fintype.card_units, card_ext]
  | inr p => rw [Fintype.card_congr (rightNeighborsEquiv F d p), Fintype.card_units, card_ext]

/-- Degree-sum gives the exact edge count `q²(q-1)(q²-1)`. -/
theorem card_edges : (graph F d).edgeFinset.card =
    Fintype.card F ^ 2 * (Fintype.card F - 1) * (Fintype.card F ^ 2 - 1) := by
  have h := (graph F d).sum_degrees_eq_twice_card_edges
  simp only [degree_eq, Finset.sum_const, Finset.card_univ, card_vertex,
    nsmul_eq_mul] at h
  nlinarith

end Erdos714BaseCase.QuadraticNormGraph
