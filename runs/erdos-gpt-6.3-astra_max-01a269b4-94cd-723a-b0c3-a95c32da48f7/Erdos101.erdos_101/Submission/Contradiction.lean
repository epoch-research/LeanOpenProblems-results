import Submission.Arithmetic

/-!
# Excluding positive density in the separated model

The contradiction involves two applications of the same additive obstruction (`rareLemma`).
Here is a guide to the proof, in the order in which the reductions are used.

* `Scene.baseLemma`: passing to stationary scenes and optimizing the event density per unit
  line cost, we can take a nonsplitting extreme law with a maximal family of linearly
  independent bounded affine labels. The line and crossing intensity formulas are in
  `Scene.Typical.law` and `Scene.product`.
* `Scene.secure`: large cores of typical scenes admit faithful projections of their lifts
  and satisfy an infinitesimal projective identity for every field derivation. The keys are
  the two-cohort core estimate (`Scene.cores`), the stationary extension identities
  (`Scene.balance`), the distributional rigidity argument (`gauge_ne`), and then the
  local inverse theorem applied to the finite incidence constraints.
* `Scene.diffuseLemma`: an edge with just one vertex in a fixed hyperplane gives a triple
  with an algebraic division ratio. Each fixed ratio has frequency zero by `rareLemma`.
  The resulting monochromaticity on edges rules out concentration on hyperplanes.
* `Scene.board`: finite projective frames have algebraic coordinates after normalization.
  Select a finite catalog of templates, and compare binary tests on different windows
  using counts of crossings of wires of different colors.
* `groundLemma` and `shield`: the tests propagate a common number-field chart and exact
  transport bounds away from finitely many places. At the remaining places, `shelter`
  uses a second, larger window scale to obtain bounded distortion after discarding few
  wires. `Scene.marketLemma` assembles these into arbitrarily large dense systems of triples.
* `stopLemma`: transporting representatives along short paths makes the triple
  coefficients have bounded height. Northcott finiteness and pigeonholing now yield
  the second contradiction to `rareLemma`.
-/

/- Focusing a dense family of edges at one first vertex. -/
namespace Four
noncomputable section
open Finset

/-- Weight each edge by the degree of its second vertex. Cauchy–Schwarz bounds
this total weight below, and on any one first fiber it counts covered edges
without multiplicity. -/
theorem focusLemma : FocusLemma := by
  classical
  intro δ hδ
  refine ⟨δ ^ 2, by positivity, ?_⟩
  intro ι κ _ _ p q hpq n hn hι hd
  have : Nonempty ι := by
    have hk : (0 : ℝ) < Fintype.card κ := lt_of_lt_of_le (by positivity) hd
    exact Nonempty.map p (Fintype.card_pos_iff.mp (Nat.cast_pos.mp hk))
  let deg (j : ι) : ℝ := ((univ.filter fun e => q e = j).card : ℝ)
  have hsum : ∑ j, deg j = (Fintype.card κ : ℝ) := by
    unfold deg
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter univ univ q]
    simp
  have hsq : ∑ j, deg j ^ 2 = ∑ e, deg (q e) := by
    simpa only [sum_const, nsmul_eq_mul, deg, pow_two] using sum_fiberwise' univ q deg
  have havg : Fintype.card ι • (δ ^ 2 * (n : ℝ) ^ 2) ≤ ∑ e, deg (q e) := by
    rw [nsmul_eq_mul, ← hsq]
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ ≤ (n : ℝ) * (n * (δ ^ 2 * (n : ℝ) ^ 2)) := by gcongr
      _ = (δ * (n : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (Fintype.card κ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
      _ = (∑ j, deg j) ^ 2 := by rw [hsum]
      _ ≤ (Fintype.card ι : ℝ) * ∑ j, deg j ^ 2 := by
        simpa only [card_univ] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := deg))
  obtain ⟨i, hi⟩ := Fintype.exists_le_sum_fiber_of_nsmul_le_sum p havg
  let S := univ.filter fun e => p e = i
  have hinj : Set.InjOn q (↑S) := by
    intro a ha b hb hab
    exact hpq (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab)
  refine ⟨i, univ.filter (fun e => q e ∈ S.image q), ?_, ?_⟩
  · rw [← sum_card_fiberwise_eq_card_filter, Nat.cast_sum, sum_image hinj]
    exact hi
  · intro e he
    obtain ⟨h, hh, hhq⟩ := mem_image.mp (mem_filter.mp he).2
    exact ⟨h, (mem_filter.mp hh).2, hhq⟩

end
end Four

/- Transport of vertex scalars along the short paths from a common vertex. -/
namespace Four
noncomputable section

variable {K : FieldR}

private lemma Compared.symm {D x y : ℝ} (h : Compared D x y) : Compared D y x :=
  ⟨h.2, h.1⟩

/-- Change the scalar at the start of an edge, carrying it to the other end. -/
private lemma Compared.weight {v : Abs K} {D x y : ℝ} {a : K}
    (h : Compared D x (v a * y)) (s : K) : Compared D (v s * x) (v (s * a) * y) := by
  rw [map_mul, mul_assoc]
  constructor
  · rw [mul_left_comm D]
    exact mul_le_mul_of_nonneg_left h.1 (v.nonneg s)
  · rw [mul_left_comm D]
    exact mul_le_mul_of_nonneg_left h.2 (v.nonneg s)

private lemma Compared.step {D x y z : ℝ} {n : ℕ}
    (h : Compared (D^n) x y) (k : Compared D y z) (hD : 0 ≤ D) :
    Compared (D^(n+1)) x z := by
  constructor
  · rw [pow_succ, mul_assoc]
    exact h.1.trans (mul_le_mul_of_nonneg_left k.1 (pow_nonneg hD _))
  · rw [pow_succ', mul_assoc]
    exact k.2.trans (mul_le_mul_of_nonneg_left h.2 hD)

/-- Two paths ending at the same vertex give a bound on the quotient of
   their scalars: cancel the positive weighted mass at the endpoint. -/
private lemma path_quotient {v : Abs K} {D Q m : ℝ} {s t : K} {n : ℕ}
    (hD : 1 ≤ D) (hm : 0 < m) (ht : t ≠ 0)
    (hs : Compared (D^3) Q (v s * m)) (hu : Compared (D^n) Q (v t * m)) (hn : n ≤ 3) :
    v (s / t) ≤ D^6 := by
  have htm := mul_pos (v.pos ht) hm
  apply (mul_le_mul_iff_left₀ htm).mp
  rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ ht]
  calc
    _ ≤ D^3 * (D^n * (v t * m)) :=
      hs.2.trans (mul_le_mul_of_nonneg_left hu.1 (pow_nonneg (zero_le_one.trans hD) _))
    _ ≤ D^6 * (v t * m) := by
      rw [← mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (Nat.add_le_add_left hn 3)) htm.le

/-- Select one nonzero scalar for each vertex reached by `f` on `L`.
The predicate can require all places simultaneously. -/
private lemma path_labels {ι κ : Type} (L : Finset κ) (f : κ → ι) (A : ι → K → Prop)
    (h : ∀ e ∈ L, ∃ c, c ≠ 0 ∧ A (f e) c) :
    ∃ X : ι → K, (∀ j, X j ≠ 0) ∧ ∀ e ∈ L, A (f e) (X (f e)) := by
  have aux (j : ι) : ∃ c : K, c ≠ 0 ∧ ((∃ e ∈ L, f e = j) → A j c) := by
    by_cases hj : ∃ e ∈ L, f e = j
    · obtain ⟨e, he, rfl⟩ := hj
      obtain ⟨c, hc, ha⟩ := h e he
      exact ⟨c, hc, fun _ => ha⟩
    · exact ⟨1, one_ne_zero, fun h' => (hj h').elim⟩
  choose X hn hX using aux
  exact ⟨X, hn, fun e he => hX _ ⟨e, he, rfl⟩⟩

theorem pathLemma : PathLemma := by
  intro K _ J ι κ _ _ S C hC P i L hL
  have one (v : Place K) : 1 ≤ rate S C v := by
    unfold rate
    split
    · exact hC
    · exact le_rfl
  have nn (v : Place K) : 0 ≤ rate S C v := zero_le_one.trans (one v)
  let Walk (n : ℕ) (j : ι) (c : K) := ∀ v : Place K,
    Compared ((rate S C v)^n) (mass (modulus v) (P.w i))
      (modulus v c * mass (modulus v) (P.w j))
  -- The initial edge from `i` need not itself belong to `L`.
  obtain ⟨Y, hY₀, hY⟩ := path_labels L P.q (Walk 1) (by
    intro e he
    obtain ⟨h, hp, hq⟩ := hL e he
    refine ⟨P.a h, (P.rel h).1, ?_⟩
    intro v
    rw [pow_one, ← hp, ← hq]
    exact (P.bounds h v).1)
  -- Traverse an `a`-edge backwards to reach the first vertices.
  obtain ⟨X, hX₀, hX⟩ := path_labels L P.p (Walk 2) (by
    intro e he
    refine ⟨Y (P.q e) / P.a e, div_ne_zero (hY₀ _) (P.rel e).1, ?_⟩
    intro v
    have edge := (P.bounds e v).1.weight (Y (P.q e) / P.a e)
    rw [div_mul_cancel₀ _ (P.rel e).1] at edge
    exact (hY e he v).step edge.symm (nn v))
  -- Finally follow a `b`-edge to the third vertices.
  obtain ⟨Z, hZ₀, hZ⟩ := path_labels L P.r (Walk 3) (by
    intro e he
    refine ⟨X (P.p e) * P.b e, mul_ne_zero (hX₀ _) (P.rel e).2.1, ?_⟩
    intro v
    exact (hX e he v).step ((P.bounds e v).2.weight _) (nn v))
  refine ⟨X, Y, Z, fun j => ⟨hX₀ j, hY₀ j, hZ₀ j⟩, ?_⟩
  intro e he v
  have hpow : rate S (C^6) v = (rate S C v)^6 := by
    by_cases hv : v ∈ S <;> simp [rate, hv]
  rw [hpow]
  have h := hX e he v
  exact ⟨path_quotient (one v) (mass_pos _ (P.nz _)) (hY₀ _)
      (h.step ((P.bounds e v).1.weight _) (nn v)) (hY e he v) (by decide),
    path_quotient (one v) (mass_pos _ (P.nz _)) (hZ₀ _)
      (h.step ((P.bounds e v).2.weight _) (nn v)) (hZ e he v) le_rfl⟩

end
end Four

/- A finite alphabet of transported coefficients rules out dense paid systems. -/
namespace Four
noncomputable section
open Finset

/-- Once the two transported coefficients are fixed, the three real scales
in an additive relation depend only on their respective vertices. -/
private lemma rare_fixed_pair (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {K : FieldR} [NumberField K] {J ι κ : Type} [Fintype J] [Nonempty J]
      [Fintype ι] {S : Finset (Place K)} {C : ℝ} (P : Paid K J ι κ S C) (n : ℕ),
      N ≤ n → Fintype.card ι ≤ n → ∀ X Y Z : ι → K,
      (∀ i, X i ≠ 0 ∧ Y i ≠ 0 ∧ Z i ≠ 0) → ∀ (L : Finset κ) (α β : K),
      (∀ e ∈ L, (X (P.p e) * P.a e / Y (P.q e), X (P.p e) * P.b e / Z (P.r e)) = (α, β)) →
      (L.card : ℝ) < ε * (n : ℝ)^2 := by
  obtain ⟨N, hN⟩ := rareLemma ε hε
  refine ⟨N, ?_⟩
  intro K _ J ι κ _ _ _ S C P n hn hι X Y Z hxyz L α β hL
  choose c hc0 hc using P.chart
  refine hN P.u P.honest n hn hι L P.p P.q P.r P.inj.injOn
    (fun i => -((X i : ℝ) * c i)) (fun i => ((α * Y i : K) : ℝ) * c i)
    (fun i => -(((β * Z i : K) : ℝ) * c i)) ?_
  intro e he
  obtain ⟨ha, hb⟩ := Prod.mk.inj (hL e he)
  rw [← (div_eq_iff (hxyz (P.q e)).2.1).mp ha, ← (div_eq_iff (hxyz (P.r e)).2.2).mp hb]
  obtain ⟨ha0, hb0, hw, -⟩ := P.rel e
  have hx := (hxyz (P.p e)).1
  have coe_ne {x : K} (h : x ≠ 0) : (x : ℝ) ≠ 0 := fun hz => h (Subtype.ext hz)
  refine ⟨neg_ne_zero.mpr (mul_ne_zero (coe_ne hx) (hc0 _)),
    mul_ne_zero (coe_ne (mul_ne_zero hx ha0)) (hc0 _),
    neg_ne_zero.mpr (mul_ne_zero (coe_ne (mul_ne_zero hx hb0)) (hc0 _)), ?_⟩
  apply P.T.injective
  simp only [map_add, map_neg, map_smul, neg_smul, IntermediateField.coe_mul, mul_smul, ← hc]
  rw [hw, castVec_add, castVec_smul, castVec_smul, smul_add, neg_add_rev, add_assoc,
    neg_add_cancel, add_zero]

/-- Focusing and short paths give a dense family whose transported coefficients
lie in a fixed finite set. One pair then occurs more often than rarity permits. -/
theorem stopLemma (hf : FocusLemma) (hp : PathLemma) : StopLemma := by
  intro d K _
  rintro ⟨S, C, δ, hC, hδ, hmarket⟩
  obtain ⟨σ, hσ, hfocus⟩ := hf δ hδ
  have hF := heightLemma S (C^6) (one_le_pow₀ hC)
  let D := hF.toFinset ×ˢ hF.toFinset
  let ε := σ / ((D.card : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : (D.card : ℝ) * ε < σ := calc
    _ < ((D.card : ℝ) + 1) * ε := mul_lt_mul_of_pos_right (lt_add_one _) hε
    _ = σ := mul_div_cancel₀ σ (by positivity)
  obtain ⟨N, hN⟩ := rare_fixed_pair ε hε
  obtain ⟨n, hn, ι, κ, _, _, hι, hd, ⟨P⟩⟩ := hmarket (max N 1)
  have hn0 : 0 < n := (le_max_right N 1).trans hn
  obtain ⟨i, L, hL, hpaths⟩ := hfocus P.p P.q P.inj n hn0 hι hd
  obtain ⟨X, Y, Z, hxyz, hbound⟩ := hp hC P i L hpaths
  let coeff (e : κ) := (X (P.p e) * P.a e / Y (P.q e), X (P.p e) * P.b e / Z (P.r e))
  have hcoeff : ∀ e ∈ L, coeff e ∈ D := by
    intro e he
    exact mem_product.mpr ⟨hF.mem_toFinset.mpr fun v => (hbound e he v).1,
      hF.mem_toFinset.mpr fun v => (hbound e he v).2⟩
  have hbudget : D.card • (ε * (n : ℝ)^2) < (L.card : ℝ) := by
    rw [nsmul_eq_mul, ← mul_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hsmall (by positivity)) hL
  obtain ⟨⟨α, β⟩, _, hlarge⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to hcoeff hbudget
  have hrare := hN P n ((le_max_left N 1).trans hn) hι X Y Z hxyz
    (L.filter fun e => coeff e = (α, β)) α β (fun _ he => (mem_filter.mp he).2)
  exact hrare.not_ge hlarge.le

end
end Four

namespace Four

/-- A positive-density family of uniformly separated events cannot exist. -/
theorem no_dense_spaced : ¬ DenseSpaced := by
  intro h
  obtain ⟨g, r, d, μ, hg, hr, hm, hf⟩ := Scene.baseLemma h
  have cloud : Scene.Cloud d μ := ⟨r, hg, hr, hm, hf⟩
  obtain ⟨K, hK, market⟩ := Scene.marketLemma Scene.pickLemma Scene.gatherLemma cloud
  exact stopLemma focusLemma pathLemma d K market

end Four
