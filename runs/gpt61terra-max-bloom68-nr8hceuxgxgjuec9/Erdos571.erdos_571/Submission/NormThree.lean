import Mathlib

/-!
# An elementary quadratic norm graph for the three-leaf rooted star

The graph has two copies of `L × Fˣ` as vertex sets, where `L/F` is a
finite quadratic extension.  Adjacency is `norm (x+y) = a*b`.
The main theorems prove exact sizes and K₃,₃-freeness without Lang–Weil.
-/

open Finset Polynomial

namespace E571NormCore

variable {K : Type*} [Field K]

/-- The difference of two product equations is linear. -/
lemma eliminate (x y a₁ a₂ b₁ b₂ c₁ c₂ : K)
    (h₁ : (x + a₁) * (y + b₁) = c₁)
    (h₂ : (x + a₂) * (y + b₂) = c₂) :
    (a₁ - a₂)*y + (b₁ - b₂)*x + (a₁*b₁ - a₂*b₂ - c₁ + c₂) = 0 := by
  linear_combination h₁ - h₂

/-- Two translated-product equations have at most two simultaneous solutions when both
    coordinate shifts are different.  Valid over every field, in all characteristics. -/
theorem two_translated_products (a₁ a₂ b₁ b₂ c₁ c₂ : K)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (S : Finset (K × K))
    (hS : ∀ u ∈ S, (u.1 + a₁) * (u.2 + b₁) = c₁ ∧
                       (u.1 + a₂) * (u.2 + b₂) = c₂) :
    S.card ≤ 2 := by
  classical
  let A := a₁ - a₂
  let B := b₁ - b₂
  let D := a₁*b₁ - a₂*b₂ - c₁ + c₂
  have hA : A ≠ 0 := sub_ne_zero.mpr ha
  have hB : B ≠ 0 := sub_ne_zero.mpr hb
  have hlinear (u : K × K) (hu : u ∈ S) : A*u.2 + B*u.1 + D = 0 := by
    exact eliminate u.1 u.2 a₁ a₂ b₁ b₂ c₁ c₂ (hS u hu).1 (hS u hu).2
  have hinj : Set.InjOn Prod.fst (S : Set (K × K)) := by
    intro u hu v hv hx
    apply Prod.ext hx
    have he₁ := hlinear u hu
    have he₂ := hlinear v hv
    have hh : A * (u.2 - v.2) = 0 := by
      linear_combination he₁ - he₂ - B * hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hA)
  let P : K[X] := C (-B)*X^2 + C (A*b₁ - D - B*a₁)*X + C (a₁*(A*b₁ - D) - A*c₁)
  have hcoeff : P.coeff 2 = -B := by
    simp [P]
  have hP : P ≠ 0 := by
    intro heq
    have hz : P.coeff 2 = 0 := by rw [heq]; simp
    rw [hcoeff] at hz
    exact hB (neg_eq_zero.mp hz)
  have hdeg : P.natDegree ≤ 2 := by
    dsimp only [P]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact natDegree_C_mul_X_pow_le _ _
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C (a₁*(A*b₁ - D) - A*c₁)).le.trans (by decide)
  have heval : ∀ x ∈ S.image Prod.fst, P.eval x = 0 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have he₁ := (hS u hu).1
    have he₂ := hlinear u hu
    dsimp only [P]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination A * he₁ - (u.1 + a₁) * he₂
  have himage : (S.image Prod.fst).card ≤ 2 := by
    by_contra h
    have hp0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
      (S.image Prod.fst) heval (by omega)
    exact hP hp0
  rwa [card_image_of_injOn hinj] at himage

/-- A common neighbor for two norm equations yields one translated-product equation. -/
lemma norm_to_product (σ : K ≃+* K) (a₁ aᵢ x c₁ cᵢ t : K)
    (ha : aᵢ ≠ a₁) (hc : c₁ ≠ 0) (ht : t ≠ 0)
    (h₁ : (x + a₁) * σ (x + a₁) = c₁ * t)
    (hᵢ : (x + aᵢ) * σ (x + aᵢ) = cᵢ * t) :
    let z := (x + a₁)⁻¹
    let d := aᵢ - a₁
    (z + d⁻¹) * (σ z + (σ d)⁻¹) = cᵢ / (c₁ * (d * σ d)) := by
  have hd : aᵢ - a₁ ≠ 0 := sub_ne_zero.mpr ha
  have hσd : σ (aᵢ - a₁) ≠ 0 := by simpa using σ.injective.ne hd
  have hx : x + a₁ ≠ 0 := by
    intro hx0
    rw [hx0, map_zero, zero_mul] at h₁
    exact (mul_ne_zero hc ht) h₁.symm
  have hσx : σ (x + a₁) ≠ 0 := by simpa using σ.injective.ne hx
  dsimp only
  simp only [map_inv₀, map_add, map_sub] at h₁ hᵢ hσd hσx ⊢
  field_simp [hd, hx, hσd, hσx, hc]
  linear_combination c₁ * hᵢ - cᵢ * h₁

/-- A quadratic norm-type incidence relation over any field has at most two common
    neighbors of three distinct vertices, when all scale coordinates are nonzero.
    The automorphism need not be involutive for this incidence statement. -/
theorem quadratic_norm_common_neighbors (σ : K ≃+* K)
    (r₁ r₂ r₃ : K × K) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hc : r₁.2 ≠ 0) (S : Finset (K × K))
    (hscale : ∀ v ∈ S, v.2 ≠ 0)
    (hS : ∀ v ∈ S,
      (v.1 + r₁.1) * σ (v.1 + r₁.1) = r₁.2 * v.2 ∧
      (v.1 + r₂.1) * σ (v.1 + r₂.1) = r₂.2 * v.2 ∧
      (v.1 + r₃.1) * σ (v.1 + r₃.1) = r₃.2 * v.2) :
    S.card ≤ 2 := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hs
    have first_ne (u w : K × K) (huw : u ≠ w)
        (hu : (v₀.1 + u.1) * σ (v₀.1 + u.1) = u.2 * v₀.2)
        (hw : (v₀.1 + w.1) * σ (v₀.1 + w.1) = w.2 * v₀.2) : u.1 ≠ w.1 := by
      intro heq
      have hmul : u.2 * v₀.2 = w.2 * v₀.2 := by rw [← hu, ← hw, heq]
      exact huw (Prod.ext heq (mul_right_cancel₀ (hscale v₀ hv₀) hmul))
    have h12a : r₁.1 ≠ r₂.1 := first_ne r₁ r₂ h12 (hS v₀ hv₀).1 (hS v₀ hv₀).2.1
    have h13a : r₁.1 ≠ r₃.1 := first_ne r₁ r₃ h13 (hS v₀ hv₀).1 (hS v₀ hv₀).2.2
    have h23a : r₂.1 ≠ r₃.1 := first_ne r₂ r₃ h23 (hS v₀ hv₀).2.1 (hS v₀ hv₀).2.2
    let d₂ := r₂.1 - r₁.1
    let d₃ := r₃.1 - r₁.1
    have hd : d₂ ≠ d₃ := by
      intro heq
      exact h23a (sub_left_injective heq)
    have hA : d₂⁻¹ ≠ d₃⁻¹ := fun h ↦ hd (inv_injective h)
    have hB : (σ d₂)⁻¹ ≠ (σ d₃)⁻¹ := fun h ↦ hd (σ.injective (inv_injective h))
    let z (v : K × K) : K × K := (((v.1 + r₁.1)⁻¹), σ ((v.1 + r₁.1)⁻¹))
    have hinj : Set.InjOn z (S : Set (K × K)) := by
      intro v hv w hw heq
      have hproj : (v.1 + r₁.1)⁻¹ = (w.1 + r₁.1)⁻¹ := congrArg Prod.fst heq
      have hvw : v.1 = w.1 := add_right_cancel (inv_injective hproj)
      apply Prod.ext hvw
      have e₁ := (hS v hv).1
      have e₂ := (hS w hw).1
      have hmul : r₁.2 * v.2 = r₁.2 * w.2 := by rw [← e₁, ← e₂, hvw]
      exact mul_left_cancel₀ hc hmul
    have htranslated (u : K × K) (hu : u ∈ S.image z) :
        (u.1 + d₂⁻¹) * (u.2 + (σ d₂)⁻¹) = r₂.2 / (r₁.2 * (d₂ * σ d₂)) ∧
        (u.1 + d₃⁻¹) * (u.2 + (σ d₃)⁻¹) = r₃.2 / (r₁.2 * (d₃ * σ d₃)) := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      constructor
      · exact norm_to_product σ r₁.1 r₂.1 v.1 r₁.2 r₂.2 v.2 h12a.symm hc (hscale v hv)
          (hS v hv).1 (hS v hv).2.1
      · exact norm_to_product σ r₁.1 r₃.1 v.1 r₁.2 r₃.2 v.2 h13a.symm hc (hscale v hv)
          (hS v hv).1 (hS v hv).2.2
    have hcS := two_translated_products d₂⁻¹ d₃⁻¹ (σ d₂)⁻¹ (σ d₃)⁻¹
      (r₂.2 / (r₁.2 * (d₂ * σ d₂))) (r₃.2 / (r₁.2 * (d₃ * σ d₃)))
      hA hB (S.image z) htranslated
    rwa [card_image_of_injOn hinj] at hcS
  · have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [h0]

open scoped Classical

section FiniteFields

variable {F : Type*} [Field F] [Fintype F]
variable {L : Type*} [Field L] [Fintype L] [Algebra F L]

/-- Each part of a bipartite projective norm graph. -/
abbrev Vertex (F L : Type*) [Field F] := L × Fˣ

/-- The norm incidence relation. -/
noncomputable def normIncidence (u v : Vertex F L) : Prop :=
  Algebra.norm F (u.1 + v.1) = (u.2 : F) * (v.2 : F)

noncomputable def frob : L ≃+* L :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic F L).toRingEquiv

lemma norm_eq_prod_frob (hdim : Module.finrank F L = 2) (x : L) :
    algebraMap F L (Algebra.norm F x) = x * frob (F := F) (L := L) x := by
  have h := FiniteField.algebraMap_norm_eq_prod_pow F L x
  rw [hdim] at h
  simpa [frob, Finset.prod_range_succ, Nat.card_eq_fintype_card] using h

/-- Map a norm-graph vertex to an ambient field pair. -/
noncomputable def embedVertex (u : Vertex F L) : L × L :=
  (u.1, algebraMap F L (u.2 : F))

omit [Fintype F] [Fintype L] in
lemma embedVertex_injective : Function.Injective (embedVertex (F := F) (L := L)) := by
  intro u v he
  have h₁ : u.1 = v.1 := congrArg (fun p : L × L => p.1) he
  have h₂ : algebraMap F L (u.2 : F) = algebraMap F L (v.2 : F) := congrArg (fun p : L × L => p.2) he
  apply Prod.ext h₁
  apply Units.ext
  exact (algebraMap F L).injective h₂

omit [Fintype F] [Fintype L] in
lemma embedVertex_scale_ne_zero (u : Vertex F L) : (embedVertex u).2 ≠ 0 := by
  exact (map_ne_zero (algebraMap F L)).2 u.2.ne_zero

lemma incidence_to_product (hdim : Module.finrank F L = 2) (u v : Vertex F L)
    (h : normIncidence u v) :
    (v.1 + u.1) * frob (F := F) (L := L) (v.1 + u.1) =
      (embedVertex u).2 * (embedVertex v).2 := by
  have h' := congrArg (algebraMap F L) h
  rw [norm_eq_prod_frob hdim] at h'
  simpa [embedVertex, map_mul, add_comm] using h'

/-- Three distinct vertices have at most two common neighbors in the quadratic
    finite-field norm incidence relation. -/
theorem norm_incidence_common_neighbors (hdim : Module.finrank F L = 2)
    (r₁ r₂ r₃ : Vertex F L) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (S : Finset (Vertex F L))
    (hS : ∀ v ∈ S, normIncidence r₁ v ∧ normIncidence r₂ v ∧ normIncidence r₃ v) :
    S.card ≤ 2 := by
  classical
  have hc := quadratic_norm_common_neighbors (frob (F := F) (L := L))
    (embedVertex r₁) (embedVertex r₂) (embedVertex r₃)
    (embedVertex_injective.ne h12) (embedVertex_injective.ne h13) (embedVertex_injective.ne h23)
    (embedVertex_scale_ne_zero r₁) (S.image embedVertex)
    (by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact embedVertex_scale_ne_zero v)
    (by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact ⟨incidence_to_product hdim r₁ v (hS v hv).1,
             incidence_to_product hdim r₂ v (hS v hv).2.1,
             incidence_to_product hdim r₃ v (hS v hv).2.2⟩)
  rwa [card_image_of_injective _ embedVertex_injective] at hc

/-- Parameterize neighbors of `u` by their extension-field coordinate. -/
noncomputable def neighborParameter (u : Vertex F L) :
    {v : Vertex F L // normIncidence u v} → {x : L // x ≠ -u.1} := by
  intro v
  refine ⟨v.1.1, ?_⟩
  intro hx
  have hu := v.2
  have hz : (Algebra.norm F) (u.1 + v.1.1) = 0 := by
    rw [hx, add_neg_cancel]
    exact Algebra.norm_zero
  exact (mul_ne_zero u.2.ne_zero v.1.2.ne_zero) (hu.symm.trans hz)

omit [Fintype F] in
lemma neighborParameter_bijective (u : Vertex F L) :
    Function.Bijective (neighborParameter u) := by
  constructor
  · intro v w heq
    apply Subtype.ext
    have h₁ : v.1.1 = w.1.1 := congrArg Subtype.val heq
    apply Prod.ext h₁
    apply Units.ext
    have hv := v.2
    have hw := w.2
    have hmul : (u.2 : F) * (v.1.2 : F) = (u.2 : F) * (w.1.2 : F) := by
      change Algebra.norm F (u.1 + v.1.1) = (u.2 : F) * (v.1.2 : F) at hv
      change Algebra.norm F (u.1 + w.1.1) = (u.2 : F) * (w.1.2 : F) at hw
      rw [← hv, ← hw, h₁]
    exact mul_left_cancel₀ u.2.ne_zero hmul
  · intro x
    have hx : u.1 + x.1 ≠ 0 := by
      intro h
      exact x.2 (eq_neg_of_add_eq_zero_right h)
    let β : F := Algebra.norm F (u.1 + x.1) / (u.2 : F)
    have hβ : β ≠ 0 := div_ne_zero (Algebra.norm_ne_zero_iff.mpr hx) u.2.ne_zero
    refine ⟨⟨(x.1, Units.mk0 β hβ), ?_⟩, ?_⟩
    · change Algebra.norm F (u.1 + x.1) = (u.2 : F) * β
      dsimp [β]
      field_simp
    · apply Subtype.ext
      rfl

/-- Every vertex is incident to exactly `|L|-1` vertices. -/
theorem norm_incidence_degree (u : Vertex F L) :
    Fintype.card {v : Vertex F L // normIncidence u v} = Fintype.card L - 1 := by
  classical
  calc
    _ = Fintype.card {x : L // x ≠ -u.1} :=
      Fintype.card_congr (Equiv.ofBijective (neighborParameter u) (neighborParameter_bijective u))
    _ = Fintype.card L - 1 := by
      rw [Fintype.card_subtype_compl]
      simp

/-- Incidences as a sigma type of vertices and their neighbors. -/
noncomputable def incidenceEquiv :
    {e : Vertex F L × Vertex F L // normIncidence e.1 e.2} ≃
      (Σ u : Vertex F L, {v : Vertex F L // normIncidence u v}) where
  toFun e := ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
  invFun e := ⟨(e.1, e.2.1), e.2.2⟩
  left_inv := by rintro ⟨⟨u, v⟩, h⟩; rfl
  right_inv := by rintro ⟨u, ⟨v, h⟩⟩; rfl

/-- Exact number of edges in the bipartite incidence graph, counted once from the left. -/
theorem norm_incidence_edge_count :
    Fintype.card {e : Vertex F L × Vertex F L // normIncidence e.1 e.2} =
      (Fintype.card L * (Fintype.card F - 1)) * (Fintype.card L - 1) := by
  classical
  rw [Fintype.card_congr (incidenceEquiv (F := F) (L := L)), Fintype.card_sigma]
  simp [norm_incidence_degree, Vertex, Fintype.card_units]

omit [Fintype F] [Fintype L] in
lemma normIncidence_symm (u v : Vertex F L) : normIncidence u v ↔ normIncidence v u := by
  simp only [normIncidence, add_comm, mul_comm]

abbrev TaggedVertex (F L : Type*) [Field F] := Vertex F L ⊕ Vertex F L

noncomputable def normBipartiteRel : TaggedVertex F L → TaggedVertex F L → Prop
  | Sum.inl u, Sum.inr v => normIncidence u v
  | Sum.inr v, Sum.inl u => normIncidence u v
  | _, _ => False

noncomputable def normGraph : SimpleGraph (TaggedVertex F L) where
  Adj := normBipartiteRel
  symm.symm := by
    intro u v h
    cases u <;> cases v <;> exact h
  loopless.irrefl := by
    intro u
    cases u <;> simp [normBipartiteRel]

def tag (u : TaggedVertex F L) : Bool := Sum.elim (fun _ => false) (fun _ => true) u

def untag (u : TaggedVertex F L) : Vertex F L := Sum.elim id id u

omit [Fintype F] [Field L] [Fintype L] [Algebra F L] in
lemma tag_untag_injective (u v : TaggedVertex F L)
    (ht : tag u = tag v) (hu : untag u = untag v) : u = v := by
  cases u <;> cases v <;> simp_all [tag, untag]

omit [Fintype F] [Fintype L] in
lemma tag_eq_of_common_neighbor (u v w : TaggedVertex F L)
    (hu : (normGraph (F := F) (L := L)).Adj u w)
    (hv : (normGraph (F := F) (L := L)).Adj v w) : tag u = tag v := by
  cases u <;> cases v <;> cases w <;>
    simp_all [normGraph, normBipartiteRel, tag]

omit [Fintype F] [Fintype L] in
lemma incidence_of_adj (u v : TaggedVertex F L)
    (h : (normGraph (F := F) (L := L)).Adj u v) : normIncidence (untag u) (untag v) := by
  cases u <;> cases v <;> simp_all [normGraph, normBipartiteRel, untag, normIncidence_symm]

/-- The bipartite quadratic norm graph has no copy of K₃,₃. -/
theorem normGraph_K33_free (hdim : Module.finrank F L = 2) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free
      (normGraph (F := F) (L := L)) := by
  classical
  rintro ⟨f⟩
  let r (i : Fin 3) : Vertex F L := untag (f (Sum.inl i))
  let s (i : Fin 3) : Vertex F L := untag (f (Sum.inr i))
  have hadj (i j : Fin 3) :
      (normGraph (F := F) (L := L)).Adj (f (Sum.inl i)) (f (Sum.inr j)) :=
    f.toHom.map_adj (by simp)
  have r_inj : Function.Injective r := by
    intro i j hij
    apply Sum.inl.inj
    apply f.injective
    exact tag_untag_injective _ _ (tag_eq_of_common_neighbor _ _ _ (hadj i 0) (hadj j 0)) hij
  have s_inj : Function.Injective s := by
    intro i j hij
    apply Sum.inr.inj
    apply f.injective
    exact tag_untag_injective _ _
      (tag_eq_of_common_neighbor _ _ _ ((hadj 0 i).symm) ((hadj 0 j).symm)) hij
  have hS : ∀ v ∈ Finset.univ.image s,
      normIncidence (r 0) v ∧ normIncidence (r 1) v ∧ normIncidence (r 2) v := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact ⟨incidence_of_adj _ _ (hadj 0 j), incidence_of_adj _ _ (hadj 1 j),
      incidence_of_adj _ _ (hadj 2 j)⟩
  have hc := norm_incidence_common_neighbors hdim (r 0) (r 1) (r 2)
    (r_inj.ne (by decide)) (r_inj.ne (by decide)) (r_inj.ne (by decide))
    (Finset.univ.image s) hS
  rw [card_image_of_injective _ s_inj] at hc
  simp at hc

/-- Degree of each vertex on the left side. -/
theorem normGraph_degree_left (u : Vertex F L) :
    (normGraph (F := F) (L := L)).degree (Sum.inl u) = Fintype.card L - 1 := by
  classical
  rw [← (normGraph (F := F) (L := L)).card_neighborFinset_eq_degree]
  have hset : (normGraph (F := F) (L := L)).neighborFinset (Sum.inl u) =
      Finset.univ.image (fun v : {v : Vertex F L // normIncidence u v} =>
        (Sum.inr v.1 : TaggedVertex F L)) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
    cases w with
    | inl x =>
      change False ↔ ∃ v : {v : Vertex F L // normIncidence u v},
        (Sum.inr v.1 : TaggedVertex F L) = Sum.inl x
      simp
    | inr x =>
      change normIncidence u x ↔ ∃ v : {v : Vertex F L // normIncidence u v},
        (Sum.inr v.1 : TaggedVertex F L) = Sum.inr x
      simp
  rw [hset, card_image_of_injective]
  · simpa using norm_incidence_degree u
  · intro v w hvw
    apply Subtype.ext
    exact Sum.inr.inj hvw

/-- Degree of each vertex on the right side. -/
theorem normGraph_degree_right (u : Vertex F L) :
    (normGraph (F := F) (L := L)).degree (Sum.inr u) = Fintype.card L - 1 := by
  classical
  rw [← (normGraph (F := F) (L := L)).card_neighborFinset_eq_degree]
  have hset : (normGraph (F := F) (L := L)).neighborFinset (Sum.inr u) =
      Finset.univ.image (fun v : {v : Vertex F L // normIncidence u v} =>
        (Sum.inl v.1 : TaggedVertex F L)) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_univ, true_and]
    cases w with
    | inl x =>
      change normIncidence x u ↔ ∃ v : {v : Vertex F L // normIncidence u v},
        (Sum.inl v.1 : TaggedVertex F L) = Sum.inl x
      simp [normIncidence_symm]
    | inr x =>
      change False ↔ ∃ v : {v : Vertex F L // normIncidence u v},
        (Sum.inl v.1 : TaggedVertex F L) = Sum.inr x
      simp
  rw [hset, card_image_of_injective]
  · simpa using norm_incidence_degree u
  · intro v w hvw
    apply Subtype.ext
    exact Sum.inl.inj hvw

omit [Field L] [Algebra F L] in
theorem normGraph_card_vertices :
    Fintype.card (TaggedVertex F L) = 2 * (Fintype.card L * (Fintype.card F - 1)) := by
  classical
  simp only [TaggedVertex, Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_units]
  ring

/-- Exact edge count in the actual simple graph. -/
theorem normGraph_card_edges :
    #((normGraph (F := F) (L := L)).edgeFinset) =
      (Fintype.card L * (Fintype.card F - 1)) * (Fintype.card L - 1) := by
  classical
  have hdeg : ∀ v, (normGraph (F := F) (L := L)).degree v = Fintype.card L - 1 := by
    intro v
    cases v with
    | inl u => exact normGraph_degree_left u
    | inr u => exact normGraph_degree_right u
  have h : 2 * ((Fintype.card L * (Fintype.card F - 1)) * (Fintype.card L - 1)) =
      2 * #((normGraph (F := F) (L := L)).edgeFinset) := by
    calc
      _ = Fintype.card (TaggedVertex F L) * (Fintype.card L - 1) := by
        rw [normGraph_card_vertices]; ring
      _ = ∑ v, (normGraph (F := F) (L := L)).degree v := by simp [hdeg]
      _ = 2 * #((normGraph (F := F) (L := L)).edgeFinset) :=
        (normGraph (F := F) (L := L)).sum_degrees_eq_twice_card_edges
  omega

/-- Quadratic extension specialization of the graph's exact size. -/
theorem normGraph_quadratic_sizes (hdim : Module.finrank F L = 2) :
    Fintype.card (TaggedVertex F L) = 2 * (Fintype.card F ^ 2 * (Fintype.card F - 1)) ∧
    #((normGraph (F := F) (L := L)).edgeFinset) =
      (Fintype.card F ^ 2 * (Fintype.card F - 1)) * (Fintype.card F ^ 2 - 1) := by
  have hcard : Fintype.card L = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F), hdim]
  exact ⟨by rw [normGraph_card_vertices, hcard], by rw [normGraph_card_edges, hcard]⟩

omit [Fintype F] [Fintype L] in
theorem normGraph_isBipartite : (normGraph (F := F) (L := L)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => match v with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1) ?_⟩
  intro u v huv heq
  cases u <;> cases v <;> simp_all [normGraph, normBipartiteRel]

end FiniteFields

section PrimeField

variable (p : ℕ) [Fact p.Prime] [Fintype (GaloisField p 2)]
noncomputable local instance (priority := 2000) : DecidableEq (ZMod p) := Classical.decEq _

set_option maxHeartbeats 1200000 in
/-- A completely explicit, exact K₃,₃-free construction for every prime p.
    It has two parts of size p²(p−1), and p²(p−1)(p²−1) edges. -/
theorem prime_quadratic_norm_graph :
    (normGraph (F := ZMod p) (L := GaloisField p 2)).IsBipartite ∧
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free
      (normGraph (F := ZMod p) (L := GaloisField p 2)) ∧
    Fintype.card (TaggedVertex (ZMod p) (GaloisField p 2)) = 2 * (p^2 * (p - 1)) ∧
    #((normGraph (F := ZMod p) (L := GaloisField p 2)).edgeFinset) =
      (p^2 * (p - 1)) * (p^2 - 1) := by
  have hdim : Module.finrank (ZMod p) (GaloisField p 2) = 2 :=
    GaloisField.finrank p (by decide)
  have hc := normGraph_quadratic_sizes hdim
  exact ⟨normGraph_isBipartite, normGraph_K33_free hdim,
    by simpa only [ZMod.card] using hc.1,
    by simpa only [ZMod.card] using hc.2⟩

end PrimeField

end E571NormCore
