import Submission.RoutingAPI
import Submission.HereditarySparse

/-!
# Forbidden balanced bicliques in the E184 edge model

We enumerate the forbidden edge sets directly in `Sym2 ℕ`, and derive a hereditary
Kővári–Sós–Turán bound by counting stars with `t` distinct leaves.
-/

namespace E184

/-- The unordered edges across the ordered pair of sides `(a,b)`. -/
def bicliqueEdges (a b : Nodes) : Edges :=
  (a ×ˢ b).image fun p => s(p.1, p.2)

theorem mem_bicliqueEdges {a b : Nodes} {q : Edge} :
    q ∈ bicliqueEdges a b ↔ ∃ x ∈ a, ∃ y ∈ b, q = s(x,y) := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact ⟨x, hx, y, hy, he.symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨(x,y), Finset.mk_mem_product hx hy, rfl⟩

/-- For disjoint sides, an unordered edge uniquely determines its ordered endpoints. -/
theorem card_bicliqueEdges {a b : Nodes} (hd : Disjoint a b) :
    (bicliqueEdges a b).card = a.card * b.card := by
  unfold bicliqueEdges
  rw [Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨x,y⟩ hp ⟨u,w⟩ hp' he
  rcases Sym2.eq_iff.mp he with h | h
  · exact Prod.ext h.1 h.2
  · exact (Finset.disjoint_left.mp hd (Finset.mem_product.mp hp).1
      (h.1 ▸ (Finset.mem_product.mp hp').2)).elim

/-- All `K_{t,t}` edge sets on `v`. Taking an image forgets any repeated descriptions. -/
def bicliqueFamily (v : Nodes) (t : ℕ) : Finset Edges :=
  (((v.powersetCard t) ×ˢ (v.powersetCard t)).filter fun p => Disjoint p.1 p.2).image
    fun p => bicliqueEdges p.1 p.2

theorem mem_bicliqueFamily {v : Nodes} {t : ℕ} {T : Edges} :
    T ∈ bicliqueFamily v t ↔ ∃ a ⊆ v, ∃ b ⊆ v,
      a.card = t ∧ b.card = t ∧ Disjoint a b ∧ T = bicliqueEdges a b := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hab, he⟩ := Finset.mem_image.mp h
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨has, hac⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨hbs, hbc⟩ := Finset.mem_powersetCard.mp hb
    exact ⟨a, has, b, hbs, hac, hbc, hd, he.symm⟩
  · rintro ⟨a, has, b, hbs, hac, hbc, hd, rfl⟩
    have hp := Finset.mk_mem_product (Finset.mem_powersetCard.mpr ⟨has, hac⟩)
      (Finset.mem_powersetCard.mpr ⟨hbs, hbc⟩)
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨hp, hd⟩, rfl⟩

/-- The family-size bound used in union bounds. -/
theorem card_bicliqueFamily_le (v : Nodes) (t : ℕ) :
    (bicliqueFamily v t).card ≤ v.card ^ (2 * t) := by
  calc
    _ ≤ ((v.powersetCard t) ×ˢ (v.powersetCard t)).card :=
      Finset.card_image_le.trans (Finset.card_filter_le ..)
    _ = (v.card.choose t) * (v.card.choose t) := by simp
    _ ≤ (v.card ^ t) * (v.card ^ t) :=
      Nat.mul_le_mul (Nat.choose_le_pow ..) (Nat.choose_le_pow ..)
    _ = _ := by rw [two_mul, pow_add]

/-- Each forbidden event requires exactly `t²` different edges. -/
theorem card_of_mem_bicliqueFamily {v : Nodes} {t : ℕ} {T : Edges} (h : T ∈ bicliqueFamily v t) :
    T.card = t ^ 2 := by
  obtain ⟨a, _, b, _, ha, hb, hd, rfl⟩ := mem_bicliqueFamily.mp h
  rw [card_bicliqueEdges hd, ha, hb, pow_two]

/-- Avoiding every forbidden edge set is precisely `NoBiclique`. -/
theorem noBiclique_iff_forall_missing {v : Nodes} {e : Edges} {t : ℕ} :
    NoBiclique v e t ↔ ∀ T ∈ bicliqueFamily v t, ∃ q ∈ T, q ∉ e := by
  constructor
  · intro hn T hT
    obtain ⟨a, has, b, hbs, ha, hb, hd, rfl⟩ := mem_bicliqueFamily.mp hT
    obtain ⟨x, hx, y, hy, hq⟩ := hn a has b hbs ha hb hd
    exact ⟨s(x,y), mem_bicliqueEdges.mpr ⟨x, hx, y, hy, rfl⟩, hq⟩
  · intro hm a has b hbs ha hb hd
    obtain ⟨q, hq, hqe⟩ := hm _ (mem_bicliqueFamily.mpr ⟨a, has, b, hbs, ha, hb, hd, rfl⟩)
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_bicliqueEdges.mp hq
    exact ⟨x, hx, y, hy, hqe⟩

/-- Count incidences between centers and `t`-subsets of their neighborhoods in `X`.
For any fixed leaf set `a`, fewer than `t` centers lie outside `a`. Allowing at most
`t` more inside `a` makes the estimate independent of a looplessness assumption. -/
theorem NoBiclique.sum_choose_degree_le {v X : Nodes} {e : Edges} {t : ℕ}
    (hn : NoBiclique v e t) (hX : X ⊆ v) :
    ∑ x ∈ X, (nbrs X e x).card.choose t ≤ X.card.choose t * (2 * t) := by
  classical
  let R := fun (x : ℕ) (a : Nodes) => a ⊆ nbrs X e x
  have row (x : ℕ) : (X.powersetCard t).bipartiteAbove R x = (nbrs X e x).powersetCard t := by
    ext a
    simp only [Finset.mem_bipartiteAbove, Finset.mem_powersetCard, R]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (Finset.filter_subset ..), h.2⟩, h.1⟩⟩
  have col (a : Nodes) (ha : a ∈ X.powersetCard t) :
      (X.bipartiteBelow R a).card ≤ 2 * t := by
    let B := X.bipartiteBelow R a
    obtain ⟨hax, hac⟩ := Finset.mem_powersetCard.mp ha
    have hsmall : (B \ a).card < t := by
      by_contra! hmany
      obtain ⟨b, hb, hbc⟩ := Finset.exists_subset_card_eq hmany
      have hbB : b ⊆ B := hb.trans Finset.sdiff_subset
      have hbx : b ⊆ X := fun _ hx => ((Finset.mem_bipartiteBelow R).mp (hbB hx)).1
      have hd : Disjoint b a :=
        Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp (hb hx)).2
      obtain ⟨x, hx, y, hy, hm⟩ := hn b (hbx.trans hX) a (hax.trans hX) hbc hac hd
      have haN : a ⊆ nbrs X e x := ((Finset.mem_bipartiteBelow R).mp (hbB hx)).2
      exact hm (Finset.mem_filter.mp (haN hy)).2
    have := Finset.card_le_card_sdiff_add_card (s := B) (t := a)
    change B.card ≤ 2 * t
    omega
  calc
    _ = ∑ x ∈ X, ((X.powersetCard t).bipartiteAbove R x).card := by
      simp_rw [row, Finset.card_powersetCard]
    _ = ∑ a ∈ X.powersetCard t, (X.bipartiteBelow R a).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _a ∈ X.powersetCard t, 2 * t := Finset.sum_le_sum col
    _ = _ := by simp

/-- Counting ordered vertex-neighbor incidences is an upper bound on an unordered cut. -/
private theorem card_cut_le_sum_degree (X : Nodes) (e : Edges) :
    (cut e X X).card ≤ ∑ x ∈ X, (nbrs X e x).card := by
  classical
  let star := fun x => (nbrs X e x).image fun y => s(x,y)
  have hcover : cut e X X ⊆ X.biUnion star := by
    intro q hq
    obtain ⟨he, x, hx, y, hy, rfl⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨x, hx,
      Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, he⟩, rfl⟩⟩
  exact (Finset.card_le_card hcover).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))

/-- Replace unordered leaf sets by ordered ones. The loss of `t-1` from each degree
accounts for the distinctness constraint in a descending factorial. -/
private theorem excess_moment_le {X : Nodes} {d : ℕ → ℕ} {t : ℕ}
    (h : ∑ x ∈ X, (d x).choose t ≤ X.card.choose t * (2 * t)) :
    ∑ x ∈ X, (d x + 1 - t) ^ t ≤ (2 * t) * X.card ^ t := by
  calc
    _ ≤ ∑ x ∈ X, (d x).descFactorial t :=
      Finset.sum_le_sum fun x _ => Nat.pow_sub_le_descFactorial (d x) t
    _ = t.factorial * ∑ x ∈ X, (d x).choose t := by
      simp only [Nat.descFactorial_eq_factorial_mul_choose, Finset.mul_sum]
    _ ≤ t.factorial * (X.card.choose t * (2 * t)) := Nat.mul_le_mul_left _ h
    _ = (2 * t) * X.card.descFactorial t := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)

/-- Hölder converts the star count into a bound on the degree sum. -/
private theorem sum_degree_le_of_star_bound {X : Nodes} {d : ℕ → ℕ} {t : ℕ}
    (hX : X.Nonempty) (ht : 2 ≤ t)
    (h : ∑ x ∈ X, (d x).choose t ≤ X.card.choose t * (2 * t)) :
    ∑ x ∈ X, (d x : ℝ) ≤ (3 * (t : ℝ)) * (X.card : ℝ) ^ (2 - (t : ℝ)⁻¹) := by
  let D (x : ℕ) := d x + 1 - t
  have htR : 2 ≤ (t : ℝ) := by exact_mod_cast ht
  have hinv : (t : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hn1 : 1 ≤ (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  have hn0 : 0 < (X.card : ℝ) := by linarith
  have hm : (∑ x ∈ X, (D x : ℝ) ^ t) ≤ (2 * (t : ℝ)) * (X.card : ℝ) ^ t := by
    exact_mod_cast excess_moment_le h
  have hH : (∑ x ∈ X, (D x : ℝ)) ≤ (X.card : ℝ) ^ (1 - (t : ℝ)⁻¹) *
      (∑ x ∈ X, (D x : ℝ) ^ t) ^ (t : ℝ)⁻¹ := by
    simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, Real.rpow_natCast] using
      Real.inner_le_weight_mul_Lp_of_nonneg X (p := (t : ℝ)) (by linarith) (fun _ => 1)
        (fun x => (D x : ℝ)) (fun _ => zero_le_one) (fun _ => by positivity)
  have hroot : ((2 * (t : ℝ)) * (X.card : ℝ) ^ t) ^ (t : ℝ)⁻¹ ≤ 2 * t * X.card := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast hn0.le (by omega)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by linarith) hinv) hn0.le
  have hD : (∑ x ∈ X, (D x : ℝ)) ≤ (2 * (t : ℝ)) * (X.card : ℝ) ^ (2 - (t : ℝ)⁻¹) := by
    refine hH.trans ?_
    calc
      _ ≤ (X.card : ℝ) ^ (1 - (t : ℝ)⁻¹) * (2 * t * X.card) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hn0.le _)
        exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hm
          (by positivity)).trans hroot
      _ = _ := by
        rw [show 2 - (t : ℝ)⁻¹ = (1 - (t : ℝ)⁻¹) + 1 by ring, Real.rpow_add_one hn0.ne']
        ring
  calc
    _ ≤ ∑ x ∈ X, ((D x : ℝ) + t) := by
      apply Finset.sum_le_sum
      intro x _
      exact_mod_cast (show d x ≤ D x + t by dsimp [D]; omega)
    _ = (∑ x ∈ X, (D x : ℝ)) + (X.card : ℝ) * t := by simp [Finset.sum_add_distrib]
    _ ≤ (2 * (t : ℝ)) * (X.card : ℝ) ^ (2 - (t : ℝ)⁻¹) + (X.card : ℝ) ^ (2 - (t : ℝ)⁻¹) * t :=
      add_le_add hD (mul_le_mul_of_nonneg_right
        (Real.self_le_rpow_of_one_le hn1 (by linarith)) (by positivity))
    _ = _ := by ring

/-- Every nonempty induced cut of a `K_{t,t}`-free graph has at most
`3t · n^(2 - 1/t)` edges. The parameters are independent of the graph and of the cut. -/
theorem NoBiclique.hereditarySparse {v : Nodes} {e : Edges} {t : ℕ} (hn : NoBiclique v e t)
    (ht : 2 ≤ t) : HereditarySparse (1 / (t : ℝ)) (3 * t) v e := by
  intro X hX hne
  calc
    ((cut e X X).card : ℝ) ≤ ∑ x ∈ X, ((nbrs X e x).card : ℝ) := by
      exact_mod_cast card_cut_le_sum_degree X e
    _ ≤ _ := by
      simpa only [one_div] using sum_degree_le_of_star_bound hne ht (hn.sum_choose_degree_le hX)

/-- The parameter witnesses can be fixed before either the vertices or the edges are given. -/
theorem noBiclique_uniform_hereditarySparse (t : ℕ) (ht : 2 ≤ t) :
    ∃ β A : ℝ, 0 < β ∧ β < 1 ∧ 1 ≤ A ∧
      ∀ (v : Nodes) (e : Edges), NoBiclique v e t → HereditarySparse β A v e := by
  have htR : 2 ≤ (t : ℝ) := by exact_mod_cast ht
  refine ⟨1 / (t : ℝ), 3 * (t : ℝ), by positivity, ?_, by linarith,
    fun _ _ hn => hn.hereditarySparse ht⟩
  exact (div_lt_one (by linarith)).mpr (by linarith)

end E184
