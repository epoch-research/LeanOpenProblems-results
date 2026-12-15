import Mathlib

/-!
# An elementary girth-eight finite-field incidence graph

Points `(x,y,z)` and lines `(u,v,w)` are adjacent when
`y+v=x*u` and `z+w=x^2*u`. The two parts have size `q^3`, and every
vertex has degree `q`. Elementary Vandermonde elimination proves that
there are no 4- or 6-cycles, in every characteristic.
-/

open Finset
open scoped Classical

namespace E571Wenger

abbrev Triple (F : Type*) := F × F × F
abbrev Vertices (F : Type*) := Triple F ⊕ Triple F

/-- Point/line incidence in the degree-two Wenger graph. -/
def Incidence {F : Type*} [CommRing F] (p l : Triple F) : Prop :=
  p.2.1 + l.2.1 = p.1 * l.1 ∧ p.2.2 + l.2.2 = p.1 ^ 2 * l.1

/-- Two points on the same line are determined by their first coordinate. -/
lemma point_eq_of_x_eq {F : Type*} [CommRing F] (p q l : Triple F)
    (hp : Incidence p l) (hq : Incidence q l) (h : p.1 = q.1) : p = q := by
  rcases p with ⟨x, y, z⟩
  rcases q with ⟨x', y', z'⟩
  rcases l with ⟨u, v, w⟩
  dsimp [Incidence] at *
  subst x'
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · linear_combination hp.1 - hq.1
    · linear_combination hp.2 - hq.2

/-- Two lines through the same point are determined by their first coordinate. -/
lemma line_eq_of_u_eq {F : Type*} [CommRing F] (p l k : Triple F)
    (hl : Incidence p l) (hk : Incidence p k) (h : l.1 = k.1) : l = k := by
  rcases p with ⟨x, y, z⟩
  rcases l with ⟨u, v, w⟩
  rcases k with ⟨u', v', w'⟩
  dsimp [Incidence] at *
  subst u'
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · linear_combination hl.1 - hk.1
    · linear_combination hl.2 - hk.2

/-- There is no incidence rectangle over any field. -/
theorem no_rectangle {F : Type*} [Field F] (p q l k : Triple F)
    (hpq : p ≠ q) (hlk : l ≠ k)
    (hpl : Incidence p l) (hpk : Incidence p k)
    (hql : Incidence q l) (hqk : Incidence q k) : False := by
  have hx : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hpq (point_eq_of_x_eq p q l hpl hql h))
  have hu : l.1 - k.1 ≠ 0 := sub_ne_zero.mpr (fun h => hlk (line_eq_of_u_eq p l k hpl hpk h))
  have hz : (p.1 - q.1) * (l.1 - k.1) = 0 := by
    linear_combination -hpl.1 + hpk.1 + hql.1 - hqk.1
  exact mul_ne_zero hx hu hz

/-- There is no incidence hexagon. This is Vandermonde elimination, valid also
    in characteristic 2. -/
theorem no_hexagon {F : Type*} [Field F]
    (p₁ p₂ p₃ l₁ l₂ l₃ : Triple F)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hl12 : l₁ ≠ l₂)
    (h11 : Incidence p₁ l₁) (h12 : Incidence p₁ l₂)
    (h22 : Incidence p₂ l₂) (h23 : Incidence p₂ l₃)
    (h33 : Incidence p₃ l₃) (h31 : Incidence p₃ l₁) : False := by
  have hx12 : p₁.1 - p₂.1 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hp12 (point_eq_of_x_eq p₁ p₂ l₂ h12 h22 h))
  have hx13 : p₁.1 - p₃.1 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hp13 (point_eq_of_x_eq p₁ p₃ l₁ h11 h31 h))
  have hu12 : l₁.1 - l₂.1 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hl12 (line_eq_of_u_eq p₁ l₁ l₂ h11 h12 h))
  have hzero : (l₁.1-l₂.1) + (l₂.1-l₃.1) + (l₃.1-l₁.1) = 0 := by ring
  have hlinear : p₁.1*(l₁.1-l₂.1) + p₂.1*(l₂.1-l₃.1) +
      p₃.1*(l₃.1-l₁.1) = 0 := by
    linear_combination -h11.1 + h12.1 - h22.1 + h23.1 - h33.1 + h31.1
  have hquadratic : p₁.1^2*(l₁.1-l₂.1) + p₂.1^2*(l₂.1-l₃.1) +
      p₃.1^2*(l₃.1-l₁.1) = 0 := by
    linear_combination -h11.2 + h12.2 - h22.2 + h23.2 - h33.2 + h31.2
  have hz : (p₁.1-p₂.1)*(p₁.1-p₃.1)*(l₁.1-l₂.1) = 0 := by
    linear_combination hquadratic - (p₂.1+p₃.1)*hlinear + p₂.1*p₃.1*hzero
  exact mul_ne_zero (mul_ne_zero hx12 hx13) hu12 hz

/-- Symmetric bipartite relation with points and lines on separate tagged sides. -/
def incidenceRel {F : Type*} [CommRing F] : Vertices F → Vertices F → Prop
  | Sum.inl p, Sum.inr l => Incidence p l
  | Sum.inr l, Sum.inl p => Incidence p l
  | _, _ => False

def incidenceGraph (F : Type*) [CommRing F] : SimpleGraph (Vertices F) where
  Adj := incidenceRel
  symm.symm := by
    intro u v h
    cases u <;> cases v <;> exact h
  loopless.irrefl := by
    intro u
    cases u <;> simp [incidenceRel]

/-- The Wenger graph is C₄-free. -/
theorem incidenceGraph_square_free (F : Type*) [Field F] :
    (SimpleGraph.cycleGraph 4).Free (incidenceGraph F) := by
  rintro ⟨f⟩
  have h01 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
  have h12 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
  have h23 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
  have h30 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0)
  change (incidenceGraph F).Adj (f 0) (f 1) at h01
  change (incidenceGraph F).Adj (f 1) (f 2) at h12
  change (incidenceGraph F).Adj (f 2) (f 3) at h23
  change (incidenceGraph F).Adj (f 3) (f 0) at h30
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide : (0 : Fin 4) ≠ 2)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide : (1 : Fin 4) ≠ 3)
  cases h0 : f 0 with
  | inl p =>
    cases h1 : f 1 with
    | inl p' => rw [h0, h1] at h01; exact h01
    | inr l =>
      cases h2 : f 2 with
      | inr l' => rw [h1, h2] at h12; exact h12
      | inl q =>
        cases h3 : f 3 with
        | inl q' => rw [h2, h3] at h23; exact h23
        | inr k =>
          rw [h0, h1] at h01
          rw [h1, h2] at h12
          rw [h2, h3] at h23
          rw [h3, h0] at h30
          apply no_rectangle p q l k
          · simpa only [h0, h2, ne_eq, Sum.inl.injEq] using h02
          · simpa only [h1, h3, ne_eq, Sum.inr.injEq] using h13
          · exact h01
          · exact h30
          · exact h12
          · exact h23
  | inr l =>
    cases h1 : f 1 with
    | inr l' => rw [h0, h1] at h01; exact h01
    | inl p =>
      cases h2 : f 2 with
      | inl p' => rw [h1, h2] at h12; exact h12
      | inr k =>
        cases h3 : f 3 with
        | inr k' => rw [h2, h3] at h23; exact h23
        | inl q =>
          rw [h0, h1] at h01
          rw [h1, h2] at h12
          rw [h2, h3] at h23
          rw [h3, h0] at h30
          apply no_rectangle p q l k
          · simpa only [h1, h3, ne_eq, Sum.inl.injEq] using h13
          · simpa only [h0, h2, ne_eq, Sum.inr.injEq] using h02
          · exact h01
          · exact h12
          · exact h30
          · exact h23

/-- The Wenger graph is C₆-free, for every field. -/
theorem incidenceGraph_hexagon_free (F : Type*) [Field F] :
    (SimpleGraph.cycleGraph 6).Free (incidenceGraph F) := by
  rintro ⟨f⟩
  have h01 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
  have h12 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2)
  have h23 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3)
  have h34 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 6).Adj 3 4)
  have h45 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 6).Adj 4 5)
  have h50 := f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 6).Adj 5 0)
  change (incidenceGraph F).Adj (f 0) (f 1) at h01
  change (incidenceGraph F).Adj (f 1) (f 2) at h12
  change (incidenceGraph F).Adj (f 2) (f 3) at h23
  change (incidenceGraph F).Adj (f 3) (f 4) at h34
  change (incidenceGraph F).Adj (f 4) (f 5) at h45
  change (incidenceGraph F).Adj (f 5) (f 0) at h50
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide : (0 : Fin 6) ≠ 2)
  have h04 : f 0 ≠ f 4 := f.injective.ne (by decide : (0 : Fin 6) ≠ 4)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide : (1 : Fin 6) ≠ 3)
  have h15 : f 1 ≠ f 5 := f.injective.ne (by decide : (1 : Fin 6) ≠ 5)
  have h51 : f 5 ≠ f 1 := h15.symm
  cases h0 : f 0 with
  | inl p₁ =>
    cases h1 : f 1 with
    | inl p => rw [h0, h1] at h01; exact h01
    | inr l₂ =>
      cases h2 : f 2 with
      | inr l => rw [h1, h2] at h12; exact h12
      | inl p₂ =>
        cases h3 : f 3 with
        | inl p => rw [h2, h3] at h23; exact h23
        | inr l₃ =>
          cases h4 : f 4 with
          | inr l => rw [h3, h4] at h34; exact h34
          | inl p₃ =>
            cases h5 : f 5 with
            | inl p => rw [h4, h5] at h45; exact h45
            | inr l₁ =>
              rw [h0, h1] at h01
              rw [h1, h2] at h12
              rw [h2, h3] at h23
              rw [h3, h4] at h34
              rw [h4, h5] at h45
              rw [h5, h0] at h50
              apply no_hexagon p₁ p₂ p₃ l₁ l₂ l₃
              · simpa only [h0, h2, ne_eq, Sum.inl.injEq] using h02
              · simpa only [h0, h4, ne_eq, Sum.inl.injEq] using h04
              · simpa only [h5, h1, ne_eq, Sum.inr.injEq] using h51
              · exact h50
              · exact h01
              · exact h12
              · exact h23
              · exact h34
              · exact h45
  | inr l₁ =>
    cases h1 : f 1 with
    | inr l => rw [h0, h1] at h01; exact h01
    | inl p₁ =>
      cases h2 : f 2 with
      | inl p => rw [h1, h2] at h12; exact h12
      | inr l₂ =>
        cases h3 : f 3 with
        | inr l => rw [h2, h3] at h23; exact h23
        | inl p₂ =>
          cases h4 : f 4 with
          | inl p => rw [h3, h4] at h34; exact h34
          | inr l₃ =>
            cases h5 : f 5 with
            | inr l => rw [h4, h5] at h45; exact h45
            | inl p₃ =>
              rw [h0, h1] at h01
              rw [h1, h2] at h12
              rw [h2, h3] at h23
              rw [h3, h4] at h34
              rw [h4, h5] at h45
              rw [h5, h0] at h50
              apply no_hexagon p₁ p₂ p₃ l₁ l₂ l₃
              · simpa only [h1, h3, ne_eq, Sum.inl.injEq] using h13
              · simpa only [h1, h5, ne_eq, Sum.inl.injEq] using h15
              · simpa only [h0, h2, ne_eq, Sum.inr.injEq] using h02
              · exact h01
              · exact h12
              · exact h23
              · exact h34
              · exact h45
              · exact h50

/-- A bipartite graph without C₄ or C₆ has no cycle of length less than eight. -/
theorem no_cycle_shorter_than_eight {V : Type*} {G : SimpleGraph V}
    (hb : G.IsBipartite) (h4 : (SimpleGraph.cycleGraph 4).Free G)
    (h6 : (SimpleGraph.cycleGraph 6).Free G)
    (v : V) (w : G.Walk v v) (hw : w.IsCycle) : 8 ≤ w.length := by
  classical
  let c : G.Coloring Bool := hb.toColoring (by decide)
  have heven : Even w.length := (c.even_length_iff_congr w).mpr (by rfl)
  have hmin := hw.three_le_length
  by_contra hshort
  have hcases : w.length = 4 ∨ w.length = 6 := by
    obtain ⟨k, hk⟩ := heven
    omega
  rcases hcases with h | h
  · exact h4 ((SimpleGraph.cycleGraph_isContained_iff (by decide)).mpr ⟨v, w, hw, h⟩)
  · exact h6 ((SimpleGraph.cycleGraph_isContained_iff (by decide)).mpr ⟨v, w, hw, h⟩)

/-- In a bipartite C₄,C₆-free graph, any two simple paths of length at most
    three with the same ordered endpoints coincide. This includes overlapping
    paths, not only internally disjoint ones. -/
theorem short_path_unique {V : Type*} {G : SimpleGraph V}
    (hb : G.IsBipartite) (h4 : (SimpleGraph.cycleGraph 4).Free G)
    (h6 : (SimpleGraph.cycleGraph 6).Free G) {u v : V} (p q : G.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath) (hpl : p.length ≤ 3) (hql : q.length ≤ 3) : p = q := by
  by_contra hne
  obtain ⟨x, _, _, w, hw, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hmin := no_cycle_shorter_than_eight hb h4 h6 x w hw
  omega

/-- Each point is incident to exactly one line for each first line coordinate. -/
theorem degree_point {F : Type*} [Field F] [Fintype F] (p : Triple F) :
    (incidenceGraph F).degree (Sum.inl p) = Fintype.card F := by
  classical
  rw [← (incidenceGraph F).card_neighborFinset_eq_degree]
  have hset : (incidenceGraph F).neighborFinset (Sum.inl p) =
      Finset.univ.image (fun u : F =>
        (Sum.inr (u, p.1 * u - p.2.1, p.1 ^ 2 * u - p.2.2) : Vertices F)) := by
    ext vertex
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
    cases vertex with
    | inl q =>
      change False ↔ ∃ u : F, Sum.inr (u, p.1 * u - p.2.1, p.1 ^ 2 * u - p.2.2) = Sum.inl q
      simp
    | inr l =>
      rcases l with ⟨u, v, w⟩
      change Incidence p (u, v, w) ↔
        ∃ u' : F, Sum.inr (u', p.1 * u' - p.2.1, p.1 ^ 2 * u' - p.2.2) = Sum.inr (u, v, w)
      simp only [Incidence, Sum.inr.injEq, Prod.mk.injEq, exists_eq_left]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor
      · linear_combination -h₁
      · linear_combination -h₂
      · linear_combination -h₁
      · linear_combination -h₂
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.fst (Sum.inr.inj h)

/-- Each line is incident to exactly one point for each first point coordinate. -/
theorem degree_line {F : Type*} [Field F] [Fintype F] (l : Triple F) :
    (incidenceGraph F).degree (Sum.inr l) = Fintype.card F := by
  classical
  rw [← (incidenceGraph F).card_neighborFinset_eq_degree]
  have hset : (incidenceGraph F).neighborFinset (Sum.inr l) =
      Finset.univ.image (fun x : F =>
        (Sum.inl (x, x * l.1 - l.2.1, x ^ 2 * l.1 - l.2.2) : Vertices F)) := by
    ext vertex
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
    cases vertex with
    | inl p =>
      rcases p with ⟨x, y, z⟩
      change Incidence (x, y, z) l ↔
        ∃ x' : F, Sum.inl (x', x' * l.1 - l.2.1, x' ^ 2 * l.1 - l.2.2) = Sum.inl (x, y, z)
      simp only [Incidence, Sum.inl.injEq, Prod.mk.injEq, exists_eq_left]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor
      · linear_combination -h₁
      · linear_combination -h₂
      · linear_combination -h₁
      · linear_combination -h₂
    | inr k =>
      change False ↔ ∃ x : F, Sum.inl (x, x * l.1 - l.2.1, x ^ 2 * l.1 - l.2.2) = Sum.inr k
      simp
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.fst (Sum.inl.inj h)

/-- There are two parts of size q³. -/
theorem card_vertices (F : Type*) [Fintype F] :
    Fintype.card (Vertices F) = 2 * (Fintype.card F)^3 := by
  simp only [Vertices, Triple, Fintype.card_sum, Fintype.card_prod]
  ring

/-- There are exactly q⁴ edges. -/
theorem card_edges (F : Type*) [Field F] [Fintype F] :
    #((incidenceGraph F).edgeFinset) = (Fintype.card F)^4 := by
  classical
  have hdeg : ∀ v, (incidenceGraph F).degree v = Fintype.card F := by
    intro v
    cases v with
    | inl p => exact degree_point p
    | inr l => exact degree_line l
  have h : 2 * (Fintype.card F)^4 = 2 * #((incidenceGraph F).edgeFinset) := by
    calc
      2 * (Fintype.card F)^4 = Fintype.card (Vertices F) * Fintype.card F := by
        rw [card_vertices]; ring
      _ = ∑ v, (incidenceGraph F).degree v := by simp [hdeg]
      _ = 2 * #((incidenceGraph F).edgeFinset) :=
        (incidenceGraph F).sum_degrees_eq_twice_card_edges
  omega

theorem incidenceGraph_isBipartite (F : Type*) [CommRing F] :
    (incidenceGraph F).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => match v with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1) ?_⟩
  intro u v huv heq
  cases u <;> cases v <;> simp_all [incidenceGraph, incidenceRel]

/-- The exact finite-field construction in one theorem. -/
theorem finite_field_construction (F : Type*) [Field F] [Fintype F] :
    (incidenceGraph F).IsBipartite ∧
    (SimpleGraph.cycleGraph 4).Free (incidenceGraph F) ∧
    (SimpleGraph.cycleGraph 6).Free (incidenceGraph F) ∧
    Fintype.card (Vertices F) = 2 * (Fintype.card F)^3 ∧
    #((incidenceGraph F).edgeFinset) = (Fintype.card F)^4 :=
  ⟨incidenceGraph_isBipartite F, incidenceGraph_square_free F, incidenceGraph_hexagon_free F,
   card_vertices F, card_edges F⟩

/-! The same graph is not a universal construction for all balanced rooted
    trees of density 3/2. The subdivided three-star has unboundedly many rooted
    embeddings on a suitable fixed triple of roots. -/

def starRoot {F : Type*} [Zero F] (t : F) : Triple F := (0, t, t)
def starCenter {F : Type*} [One F] (y : F) : Triple F := (1, y, y)
def starMiddle {F : Type*} [Sub F] [Neg F] (t y : F) : Triple F := (y - t, -t, -t)

lemma starRoot_injective {F : Type*} [Zero F] : Function.Injective (starRoot (F := F)) := by
  intro t s h
  exact congrArg (fun v : Triple F => v.2.1) h

lemma starCenter_injective {F : Type*} [One F] : Function.Injective (starCenter (F := F)) := by
  intro y z h
  exact congrArg (fun v : Triple F => v.2.1) h

lemma starMiddle_injective {F : Type*} [AddGroup F] (y : F) :
    Function.Injective (fun t => starMiddle t y) := by
  intro t s h
  apply neg_injective
  exact congrArg (fun v : Triple F => v.2.1) h

lemma starCenter_ne_root {F : Type*} [Field F]
    (y t : F) : starCenter y ≠ starRoot t := by
  intro h
  have hh := congrArg (fun v : Triple F => v.1) h
  exact one_ne_zero hh

lemma starRoot_incidence {F : Type*} [CommRing F] (t y : F) :
    Incidence (starRoot t) (starMiddle t y) := by
  dsimp [Incidence, starRoot, starMiddle]
  constructor <;> ring

lemma starCenter_incidence {F : Type*} [CommRing F] (t y : F) :
    Incidence (starCenter y) (starMiddle t y) := by
  dsimp [Incidence, starCenter, starMiddle]
  constructor <;> ring

/-- For any three distinct roots of the form `(0,t,t)`, there are exactly q
    distinct displayed centers, each extending the roots to an injective
    subdivided-three-star embedding using three distinct line vertices. -/
theorem subdivided_star_many_centers (F : Type*) [Field F] [Fintype F]
    (roots : Fin 3 → F) (hroots : Function.Injective roots) :
    ∃ S : Finset (Triple F), S.card = Fintype.card F ∧
      ∀ c ∈ S, (∀ i, c ≠ starRoot (roots i)) ∧
        ∃ lines : Fin 3 → Triple F, Function.Injective lines ∧
          ∀ i, Incidence (starRoot (roots i)) (lines i) ∧ Incidence c (lines i) := by
  classical
  refine ⟨Finset.univ.image starCenter, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ starCenter_injective]
    simp
  · intro c hc
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨fun i => starCenter_ne_root y (roots i), ?_⟩
    refine ⟨fun i => starMiddle (roots i) y, ?_, ?_⟩
    · exact (starMiddle_injective y).comp hroots
    · intro i
      exact ⟨starRoot_incidence (roots i) y, starCenter_incidence (roots i) y⟩

end E571Wenger
