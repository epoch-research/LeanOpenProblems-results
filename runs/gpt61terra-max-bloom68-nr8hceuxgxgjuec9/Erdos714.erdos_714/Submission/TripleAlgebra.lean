import FormalConjecturesUtil

/-!
Algebraic part of the quadratic norm-graph construction for Erdős 714.
This file is independent of the admitted problem specification.
-/

open SimpleGraph

namespace Erdos714Triple

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The formal quadratic norm associated with a field endomorphism over `K`. -/
def twistedNorm (σ : L →ₐ[K] L) (z : L) : L := z * σ z

/-- The norm-incidence relation, with both labels nonzero. -/
def normInc (σ : L →ₐ[K] L) (u v : L × Kˣ) : Prop :=
  twistedNorm σ (u.1 + v.1) = algebraMap K L ((u.2 : K) * (v.2 : K))

lemma normInc_symm (σ : L →ₐ[K] L) {u v : L × Kˣ} (h : normInc σ u v) :
    normInc σ v u := by
  simpa only [normInc, add_comm, mul_comm] using h

lemma normInc_add_ne_zero (σ : L →ₐ[K] L) {u v : L × Kˣ} (h : normInc σ u v) :
    u.1 + v.1 ≠ 0 := by
  have hmul : (u.2 : K) * (v.2 : K) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hmap : algebraMap K L ((u.2 : K) * (v.2 : K)) ≠ 0 :=
    (map_ne_zero (algebraMap K L)).mpr hmul
  intro heq
  apply hmap
  rw [← h]
  simp [twistedNorm, heq]

/-- Two vertices with a common norm-neighbor have distinct first coordinates unless they coincide. -/
lemma normInc_fst_injective (σ : L →ₐ[K] L) {u u' v : L × Kˣ}
    (h : normInc σ u v) (h' : normInc σ u' v) (hx : u.1 = u'.1) : u = u' := by
  apply Prod.ext hx
  apply Units.ext
  apply (algebraMap K L).injective
  have hmap : algebraMap K L (v.2 : K) ≠ 0 :=
    (map_ne_zero (algebraMap K L)).mpr (Units.ne_zero _)
  apply mul_right_cancel₀ hmap
  have heq : algebraMap K L ((u.2 : K) * (v.2 : K)) =
      algebraMap K L ((u'.2 : K) * (v.2 : K)) := by
    rw [← h, ← h', hx]
  simpa only [map_mul] using heq

lemma twistedNorm_div (σ : L →ₐ[K] L) (x y : L) :
    twistedNorm σ (x / y) = twistedNorm σ x / twistedNorm σ y := by
  simp only [twistedNorm, map_div₀, div_mul_div_comm]

/-- Quotients of two norm incidences eliminate the common neighbor's label. -/
lemma normInc_ratio (σ : L →ₐ[K] L) {u u' v : L × Kˣ}
    (h : normInc σ u v) (h' : normInc σ u' v) :
    twistedNorm σ ((u'.1 + v.1) / (u.1 + v.1)) =
      algebraMap K L (u'.2 : K) / algebraMap K L (u.2 : K) := by
  rw [twistedNorm_div, h', h, map_mul, map_mul]
  have hb : algebraMap K L (v.2 : K) ≠ 0 :=
    (map_ne_zero (algebraMap K L)).mpr (Units.ne_zero _)
  have ha : algebraMap K L (u.2 : K) ≠ 0 :=
    (map_ne_zero (algebraMap K L)).mpr (Units.ne_zero _)
  field_simp

/-- The ratio coordinate is an affine expression in a second ratio coordinate. -/
lemma ratio_affine (x₀ x₁ x₂ y : L) (hx : x₁ - x₀ ≠ 0) (hy : x₀ + y ≠ 0) :
    (x₂ + y) / (x₀ + y) =
      ((x₂ - x₀) / (x₁ - x₀)) * ((x₁ + y) / (x₀ + y)) +
        (1 - (x₂ - x₀) / (x₁ - x₀)) := by
  field_simp
  ring

/-- The fractional-linear change of variable used in the intersection proof is injective. -/
lemma ratio_injective (x₀ x₁ y y' : L) (hx : x₁ ≠ x₀)
    (hy : x₀ + y ≠ 0) (hy' : x₀ + y' ≠ 0)
    (heq : (x₁+y)/(x₀+y) = (x₁+y')/(x₀+y')) : y = y' := by
  have hcross := (div_eq_div_iff hy hy').mp heq
  have hprod : (x₁-x₀)*(y-y') = 0 := by linear_combination -hcross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hx))

/-- Intersecting two norm equations gives one nonzero quadratic equation. -/
lemma norm_intersection_quadratic (σ : L →ₐ[K] L) (c t A B : L)
    (hA : twistedNorm σ t = A)
    (hB : twistedNorm σ (c*t + (1-c)) = B) :
    (c * σ (1-c))*t^2 -
        (B - (c * σ c)*A - (1-c)*σ (1-c))*t +
        ((1-c)*σ c)*A = 0 := by
  dsimp only [twistedNorm] at hA hB
  simp only [map_add, map_mul, map_sub, map_one] at hB
  have hl : (c * σ (1-c))*t + ((1-c)*σ c)*σ t =
      B - (c * σ c)*A - (1-c)*σ (1-c) := by
    simp only [map_sub, map_one]
    linear_combination hB - (c * σ c)*hA
  linear_combination t*hl - ((1-c)*σ c)*hA

/-- A nonzero quadratic over a field cannot have three distinct roots. -/
lemma quadratic_three_roots (a b c x y z : L) (ha : a ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (hx : a*x^2 + b*x + c = 0)
    (hy : a*y^2 + b*y + c = 0)
    (hz : a*z^2 + b*z + c = 0) : y = z := by
  have h₁ : (x-y)*(a*(x+y)+b) = 0 := by linear_combination hx - hy
  have h₂ : (x-z)*(a*(x+z)+b) = 0 := by linear_combination hx - hz
  have h₁' := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hxy)
  have h₂' := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hxz)
  have h₃ : a*(y-z) = 0 := by linear_combination h₁' - h₂'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left ha)

/-- No three distinct norm-vertices have three distinct common norm-neighbors.
    This holds over arbitrary fields and does not require finite fields. -/
theorem normInc_no_K33 (σ : L →ₐ[K] L) (U V : Fin 3 → L × Kˣ)
    (hU : Function.Injective U) (hV : Function.Injective V)
    (hinc : ∀ i j, normInc σ (U i) (V j)) : False := by
  have hUx : Function.Injective (fun i ↦ (U i).1) := by
    intro i j h
    apply hU
    exact normInc_fst_injective σ (hinc i 0) (hinc j 0) h
  have hVx : Function.Injective (fun j ↦ (V j).1) := by
    intro i j h
    apply hV
    exact normInc_fst_injective σ (normInc_symm σ (hinc 0 i))
      (normInc_symm σ (hinc 0 j)) h
  have h10 : (U 1).1 ≠ (U 0).1 := by
    intro h
    have := hUx h
    have hh := congrArg Fin.val this
    norm_num at hh
  have h20 : (U 2).1 ≠ (U 0).1 := by
    intro h
    have := hUx h
    have hh := congrArg Fin.val this
    norm_num at hh
  have h21 : (U 2).1 ≠ (U 1).1 := by
    intro h
    have := hUx h
    have hh := congrArg Fin.val this
    norm_num at hh
  let c : L := ((U 2).1 - (U 0).1) / ((U 1).1 - (U 0).1)
  let A : L := algebraMap K L ((U 1).2 : K) / algebraMap K L ((U 0).2 : K)
  let B : L := algebraMap K L ((U 2).2 : K) / algebraMap K L ((U 0).2 : K)
  let t : Fin 3 → L := fun j ↦ ((U 1).1 + (V j).1) / ((U 0).1 + (V j).1)
  have hden : (U 1).1 - (U 0).1 ≠ 0 := sub_ne_zero.mpr h10
  have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr h20) hden
  have hc1 : c ≠ 1 := by
    intro heq
    have heq' : (U 2).1 - (U 0).1 = (U 1).1 - (U 0).1 :=
      (div_eq_one_iff_eq hden).mp heq
    apply h21
    linear_combination heq'
  have hd : 1-c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hlead : c * σ (1-c) ≠ 0 := mul_ne_zero hc ((map_ne_zero σ).mpr hd)
  have htinj : Function.Injective t := by
    intro i j heq
    apply hVx
    exact ratio_injective (U 0).1 (U 1).1 (V i).1 (V j).1 h10
      (normInc_add_ne_zero σ (hinc 0 i)) (normInc_add_ne_zero σ (hinc 0 j)) heq
  have hquad (j : Fin 3) :
      (c * σ (1-c))*(t j)^2 +
        (-(B - (c * σ c)*A - (1-c)*σ (1-c)))*(t j) +
        ((1-c)*σ c)*A = 0 := by
    have hA : twistedNorm σ (t j) = A := normInc_ratio σ (hinc 0 j) (hinc 1 j)
    have hB : twistedNorm σ (c * t j + (1-c)) = B := by
      rw [← ratio_affine (U 0).1 (U 1).1 (U 2).1 (V j).1 hden
        (normInc_add_ne_zero σ (hinc 0 j))]
      exact normInc_ratio σ (hinc 0 j) (hinc 2 j)
    simpa only [neg_mul, sub_eq_add_neg] using norm_intersection_quadratic σ c (t j) A B hA hB
  have ht01 : t 0 ≠ t 1 := by
    intro h; have hh := congrArg Fin.val (htinj h); norm_num at hh
  have ht02 : t 0 ≠ t 2 := by
    intro h; have hh := congrArg Fin.val (htinj h); norm_num at hh
  have ht12 := quadratic_three_roots (c * σ (1-c))
    (-(B - (c * σ c)*A - (1-c)*σ (1-c))) (((1-c)*σ c)*A)
    (t 0) (t 1) (t 2) hlead ht01 ht02 (hquad 0) (hquad 1) (hquad 2)
  have h := htinj ht12
  have hh := congrArg Fin.val h
  norm_num at hh

/-- Bipartite double of the norm graph. Its two shores are disjoint copies. -/
def normBipartiteGraph (σ : L →ₐ[K] L) : SimpleGraph ((L × Kˣ) ⊕ (L × Kˣ)) where
  Adj u v := match u, v with
    | .inl a, .inr b => normInc σ a b
    | .inr a, .inl b => normInc σ a b
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp_all only
    all_goals exact normInc_symm σ h⟩
  loopless := ⟨by intro u; cases u <;> simp⟩

/-- Erase which of the two copies a vertex belongs to. -/
def underlying (v : (L × Kˣ) ⊕ (L × Kˣ)) : L × Kˣ := Sum.elim id id v

lemma normInc_of_adj (σ : L →ₐ[K] L) {u v : (L × Kˣ) ⊕ (L × Kˣ)}
    (h : (normBipartiteGraph σ).Adj u v) : normInc σ (underlying u) (underlying v) := by
  cases u <;> cases v <;> simp_all [normBipartiteGraph, underlying]

/-- Vertices in the same bipartite shore are distinguished by their underlying coordinates. -/
lemma underlying_eq_of_common_neighbor (σ : L →ₐ[K] L)
    {u v w : (L × Kˣ) ⊕ (L × Kˣ)}
    (hu : (normBipartiteGraph σ).Adj u w) (hv : (normBipartiteGraph σ).Adj v w)
    (he : underlying u = underlying v) : u = v := by
  cases u <;> cases v <;> cases w <;>
    simp_all [normBipartiteGraph, underlying]

/-- The bipartite double is `K₃,₃`-free in mathlib's (non-induced) sense. -/
theorem norm_graph_free (σ : L →ₐ[K] L) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free (normBipartiteGraph σ) := by
  intro h
  obtain ⟨f⟩ := h
  let U : Fin 3 → L × Kˣ := fun i ↦ underlying (f (.inl i))
  let V : Fin 3 → L × Kˣ := fun j ↦ underlying (f (.inr j))
  have hU : Function.Injective U := by
    intro i j he
    apply Sum.inl.inj
    apply f.injective
    apply underlying_eq_of_common_neighbor σ (w := f (.inr 0))
    · exact f.toHom.map_adj (by simp)
    · exact f.toHom.map_adj (by simp)
    · exact he
  have hV : Function.Injective V := by
    intro i j he
    apply Sum.inr.inj
    apply f.injective
    apply underlying_eq_of_common_neighbor σ (w := f (.inl 0))
    · exact f.toHom.map_adj (by simp)
    · exact f.toHom.map_adj (by simp)
    · exact he
  apply normInc_no_K33 σ U V hU hV
  intro i j
  apply normInc_of_adj σ
  exact f.toHom.map_adj (by simp)

/-- Each triple `(x,a,z)` with `a,z` nonzero yields a distinct graph edge.
    The hypothesis identifies the field norm with the twisted norm. -/
noncomputable def normEdgeEmbedding (σ : L →ₐ[K] L)
    (hnorm : ∀ z : L, twistedNorm σ z = algebraMap K L (Algebra.norm K z)) :
    (L × Kˣ × Lˣ) ↪ (normBipartiteGraph σ).edgeSet where
  toFun t := ⟨s(.inl (t.1, t.2.1),
      .inr ((t.2.2 : L) - t.1, Units.map (Algebra.norm K) t.2.2 * t.2.1⁻¹)), by
    rw [mem_edgeSet]
    change normInc σ (t.1, t.2.1)
      ((t.2.2 : L) - t.1, Units.map (Algebra.norm K) t.2.2 * t.2.1⁻¹)
    dsimp only [normInc]
    rw [show t.1 + ((t.2.2 : L) - t.1) = (t.2.2 : L) by ring, hnorm]
    congr 1
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    have ha : (t.2.1 : K) ≠ 0 := Units.ne_zero _
    field_simp
    rfl⟩
  inj' := by
    rintro ⟨x,a,z⟩ ⟨x',a',z'⟩ h
    have he := congrArg Subtype.val h
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, false_and, or_false, Prod.mk.injEq] at he
    rcases he with ⟨⟨hx,ha⟩, ⟨hz,_⟩⟩
    subst x'
    subst a'
    have hzz : (z : L) = (z' : L) := by linear_combination hz
    have hzz' : z = z' := Units.ext hzz
    subst z'
    rfl

/-- The norm graph supplies the exact finite-field cardinal lower bound, whenever
    the norm is represented by `σ`. -/
theorem norm_graph_lower [Fintype K] [Fintype L] (σ : L →ₐ[K] L)
    (hnorm : ∀ z : L, twistedNorm σ z = algebraMap K L (Algebra.norm K z)) :
    (Fintype.card L) * (Fintype.card K - 1) * (Fintype.card L - 1) ≤
      extremalNumber (2 * (Fintype.card L) * (Fintype.card K - 1))
        (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  have hc := Fintype.card_le_of_embedding (normEdgeEmbedding σ hnorm)
  rw [SimpleGraph.card_edgeSet] at hc
  have he := card_edgeFinset_le_extremalNumber (norm_graph_free σ)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_units] at hc he
  calc
    (Fintype.card L) * (Fintype.card K - 1) * (Fintype.card L - 1) =
        Fintype.card L * ((Fintype.card K - 1) * (Fintype.card L - 1)) := by ring
    _ ≤ (normBipartiteGraph σ).edgeFinset.card := hc
    _ ≤ extremalNumber (Fintype.card L * (Fintype.card K - 1) +
          Fintype.card L * (Fintype.card K - 1))
        (completeBipartiteGraph (Fin 3) (Fin 3)) := he
    _ = extremalNumber (2 * Fintype.card L * (Fintype.card K - 1))
        (completeBipartiteGraph (Fin 3) (Fin 3)) := by congr 1; ring

end Erdos714Triple
