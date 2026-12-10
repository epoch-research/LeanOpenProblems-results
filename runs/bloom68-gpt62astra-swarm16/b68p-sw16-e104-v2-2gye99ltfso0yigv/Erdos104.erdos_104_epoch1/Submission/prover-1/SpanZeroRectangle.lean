import Submission.SpanRectangle

/-!
# Complete zero rectangles retaining genuine edges

Use the bounded-breadth counting theorem of `Erdos104.SpanRectangle` with the
**genuine edge relation**, which may be a strict subset of the zero locus. The
result counts genuine edges of the selected rectangle, not just its endpoints.
-/

namespace Erdos104.SpanZeroRectangle

open Finset
open Erdos104.SpanRectangle (Breadth)

variable {A B K : Type*} {r : ℕ}

/-- Pulling back a relation on either side cannot increase its breadth. -/
theorem breadth_comap {A' B' : Type*} {R : A → B → Prop} (hr : Breadth r R)
    (f : A' → A) (g : B' → B) : Breadth r (fun a b => R (f a) (g b)) := by
  intro s
  obtain ⟨i, hi⟩ := hr (f ∘ s)
  exact ⟨i, fun b hb => hi (g b) hb⟩

section Count
variable [DecidableEq A] [DecidableEq B]

/-- Finset version of `SpanRectangle.exists_rectangle_total`. No nonempty or
ambient Fintype hypothesis: `G` is the actual marked edge set. -/
theorem exists_rectangle (S : Finset A) (T : Finset B) (G : Finset (A × B))
    (hin : G ⊆ S ×ˢ T) {R : A → B → Prop} (hr : Breadth r R)
    (hR : ∀ e ∈ G, R e.1 e.2) :
    ∃ U ⊆ S, ∃ V ⊆ T, (∀ a ∈ U, ∀ b ∈ V, R a b) ∧
      G.card ^ (r+1) ≤ (r+1) * (S.card * T.card)^r * (G ∩ (U ×ˢ V)).card := by
  classical
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    have hG : G = ∅ := subset_empty.mp (by simpa using hin)
    subst G
    exact ⟨∅, by simp, ∅, by simp, by simp, by simp⟩
  have : Nonempty S := hS.to_subtype
  let f := Function.Embedding.subtype (fun a => a ∈ S)
  let g := Function.Embedding.subtype (fun b => b ∈ T)
  let E (a : S) (b : T) := (f a, g b) ∈ G
  have count (X : Finset S) (Y : Finset T) :
      SpanRectangle.edges E X Y = (G ∩ (X.map f ×ˢ Y.map g)).card := by
    calc
      _ = ∑ a ∈ X.map f, ∑ b ∈ Y.map g, SpanRectangle.bit ((a,b) ∈ G) := by
        simp only [SpanRectangle.edges, sum_map, E]
      _ = _ := by
        rw [inter_comm, ← filter_mem_eq_inter, card_filter, sum_product]
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro b _
        by_cases he : (a,b) ∈ G <;> simp [SpanRectangle.bit, he]
  obtain ⟨X, Y, hXY, hmass⟩ := SpanRectangle.exists_rectangle_total (E := E)
    (breadth_comap hr f g) (fun _ _ he => hR _ he)
  refine ⟨X.map f, ?_, Y.map g, ?_, ?_, ?_⟩
  · intro a ha; obtain ⟨x, _, rfl⟩ := mem_map.mp ha; exact x.property
  · intro b hb; obtain ⟨y, _, rfl⟩ := mem_map.mp hb; exact y.property
  · intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact hXY x hx y hy
  · simpa only [count, univ_eq_attach, f, g, attach_map_val, inter_eq_left.mpr hin,
      Fintype.card_coe] using hmass
end Count

section Linear
variable [Field K]

/-- Vanishing of a right-dependent linear functional on row features of rank at
most `r` has breadth `r` over any field. -/
theorem linear_zero_breadth {H : Type*} [AddCommGroup H] [Module K H] [Module.Finite K H]
    (hH : Module.finrank K H ≤ r) (φ : A → H) (L : B → H →ₗ[K] K) :
    Breadth r (fun a b => L b (φ a) = 0) := by
  classical
  intro s
  have hn : ¬ LinearIndependent K (φ ∘ s) := by
    intro h
    have := h.fintype_card_le_finrank.trans hH
    simp at this
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨c, hc, i, hi⟩ := hn
  refine ⟨i, fun b hb => ?_⟩
  have hsum : ∑ j, c j * L b (φ (s j)) = 0 := by
    simpa [Function.comp_apply] using congrArg (L b) hc
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => ?_)] at hsum
  · exact (mul_eq_zero.mp hsum).resolve_left hi
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    rw [show L b (φ (s (i.succAbove k))) = 0 from hb k, mul_zero]

/-- A separated sum with at most `r` scalar terms satisfies the breadth hypothesis. -/
theorem separated_breadth {ι : Type*} [Fintype ι] (hr : Fintype.card ι ≤ r)
    (φ : A → ι → K) (ψ : B → ι → K) :
    Breadth r (fun a b => (∑ i, φ a i * ψ b i) = 0) := by
  let L (b : B) : (ι → K) →ₗ[K] K := {
    toFun := fun x => x ⬝ᵥ ψ b
    map_add' := fun x y => add_dotProduct x y _
    map_smul' := fun c x => smul_dotProduct c x _ }
  exact linear_zero_breadth ((Module.finrank_fintype_fun_eq_card K).le.trans hr) φ L

end Linear

section Estimates

/-- The total-edge inequality at ambient size at most `n` implies an explicit
lower bound at density `δ`: the retained density is at least `δ^(r+1)/(r+1)`. -/
theorem dense_of_total {a b g e n : ℕ} {δ : ℝ} (ha : a ≤ n) (hb : b ≤ n)
    (hδ : 0 ≤ δ) (hdense : δ * (n : ℝ)^2 ≤ g)
    (htotal : g^(r+1) ≤ (r+1) * (a*b)^r * e) :
    δ^(r+1) / (r+1 : ℝ) * (n : ℝ)^2 ≤ e := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hab : a*b ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul ha hb
  have hm := htotal.trans (Nat.mul_le_mul_right e
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab r)))
  have hm' : (g : ℝ)^(r+1) ≤ (r+1 : ℝ) * ((n : ℝ)^2)^r * (e : ℝ) := by exact_mod_cast hm
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right (a := ((n : ℝ)^2)^r) _ (by positivity)
  calc
    _ = (δ * (n : ℝ)^2)^(r+1) := by rw [mul_pow, pow_succ ((n : ℝ)^2)]; ring
    _ ≤ (g : ℝ)^(r+1) := pow_le_pow_left₀ (by positivity) hdense _
    _ ≤ _ := hm'
    _ = _ := by ring

/-- Reciprocal-integer density version, avoiding division and casts entirely. -/
theorem reciprocal_of_total {a b g e n k : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hdense : n^2 ≤ k*g) (htotal : g^(r+1) ≤ (r+1) * (a*b)^r * e) :
    n^2 ≤ ((r+1) * k^(r+1)) * e := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hab : a*b ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul ha hb
  have hm := htotal.trans (Nat.mul_le_mul_right e
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab r)))
  apply Nat.le_of_mul_le_mul_right (c := (n^2)^r) _ (by positivity)
  calc
    _ = (n^2)^(r+1) := by rw [pow_succ (n^2) r]; ac_rfl
    _ ≤ (k*g)^(r+1) := Nat.pow_le_pow_left hdense _
    _ = k^(r+1) * g^(r+1) := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ hm
    _ = _ := by ac_rfl

end Estimates

section Polynomial
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- Left monomial feature, indexed by the actual support of the polynomial. -/
noncomputable def rowFeature [CommSemiring K] (p : MvPolynomial (σ ⊕ τ) K) (x : σ → K)
    (d : p.support) : K := ∏ i, x i ^ d.val (Sum.inl i)

/-- Right monomial feature including the coefficient. -/
noncomputable def colFeature [CommSemiring K] (p : MvPolynomial (σ ⊕ τ) K) (y : τ → K)
    (d : p.support) : K := p.coeff d.val * ∏ j, y j ^ d.val (Sum.inr j)

/-- Split-variable polynomial evaluation is literally a sum of separated scalar
functions, with one term per monomial. This also covers the zero polynomial. -/
theorem eval_eq_separated [CommSemiring K] (p : MvPolynomial (σ ⊕ τ) K) (x : σ → K) (y : τ → K) :
    MvPolynomial.eval (Sum.elim x y) p = ∑ d : p.support, rowFeature p x d * colFeature p y d := by
  classical
  rw [MvPolynomial.eval_eq']
  calc
    _ = ∑ d ∈ p.support, (∏ i, x i ^ d (Sum.inl i)) *
        (p.coeff d * ∏ j, y j ^ d (Sum.inr j)) := by
      apply sum_congr rfl; intro d _
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_left_comm]
    _ = _ := (sum_coe_sort p.support fun d => (∏ i, x i ^ d (Sum.inl i)) *
      (p.coeff d * ∏ j, y j ^ d (Sum.inr j))).symm

/-- A uniform support bound depending only on total degree and the number of
variables, not on the coefficients or field. -/
theorem support_card_le_of_totalDegree_le [CommSemiring K] {D : ℕ} (p : MvPolynomial σ K)
    (hD : p.totalDegree ≤ D) : p.support.card ≤ (D+1)^Fintype.card σ := by
  classical
  let f (d : p.support) (i : σ) : Fin (D+1) :=
    ⟨d.val i, Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i d.property).trans
      ((p.degreeOf_le_totalDegree i).trans hD))⟩
  have hf : Function.Injective f := by
    intro d e h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa using Fintype.card_le_of_injective f hf

variable [Field K]

/-- A split-polynomial zero test has breadth at most the number of monomials. -/
theorem eval_zero_breadth (p : MvPolynomial (σ ⊕ τ) K) (x : A → σ → K) (y : B → τ → K)
    (hr : p.support.card ≤ r) :
    Breadth r (fun a b => MvPolynomial.eval (Sum.elim (x a) (y b)) p = 0) := by
  simpa only [eval_eq_separated] using separated_breadth (ι := p.support) (by simpa using hr)
    (fun a => rowFeature p (x a)) (fun b => colFeature p (y b))

variable [DecidableEq A] [DecidableEq B]

/-- On arbitrary finite input sets, all evaluations on `U ×ˢ V` vanish while
the polynomial method retains a quantified number of *original* edges of `G`. -/
theorem exists_poly_rectangle (p : MvPolynomial (σ ⊕ τ) K) (x : A → σ → K) (y : B → τ → K)
    (S : Finset A) (T : Finset B) (G : Finset (A × B)) (hin : G ⊆ S ×ˢ T)
    (hr : p.support.card ≤ r) (hz : ∀ e ∈ G, MvPolynomial.eval (Sum.elim (x e.1) (y e.2)) p = 0) :
    ∃ U ⊆ S, ∃ V ⊆ T, (∀ a ∈ U, ∀ b ∈ V, MvPolynomial.eval (Sum.elim (x a) (y b)) p = 0) ∧
      G.card ^ (r+1) ≤ (r+1) * (S.card * T.card)^r * (G ∩ (U ×ˢ V)).card :=
  exists_rectangle S T G hin (eval_zero_breadth p x y hr) hz

/-- Dense genuine edges, bounded total degree and fixed numbers of left/right code
coordinates. The density loss is uniform even if `p` and its field vary. -/
theorem exists_poly_rectangle_dense {m l N D : ℕ} {δ : ℝ} (p : MvPolynomial (Fin m ⊕ Fin l) K)
    (x : A → Fin m → K) (y : B → Fin l → K) (S : Finset A) (T : Finset B) (G : Finset (A × B))
    (hin : G ⊆ S ×ˢ T) (hS : S.card ≤ N) (hT : T.card ≤ N)
    (hD : p.totalDegree ≤ D) (hδ : 0 ≤ δ) (hG : δ * (N : ℝ)^2 ≤ G.card)
    (hz : ∀ e ∈ G, MvPolynomial.eval (Sum.elim (x e.1) (y e.2)) p = 0) :
    let d := (D+1)^(m+l)
    ∃ U ⊆ S, ∃ V ⊆ T, (∀ a ∈ U, ∀ b ∈ V, MvPolynomial.eval (Sum.elim (x a) (y b)) p = 0) ∧
      δ^(d+1) / (d+1 : ℝ) * (N : ℝ)^2 ≤ (G ∩ (U ×ˢ V)).card := by
  have hd : p.support.card ≤ (D+1)^(m+l) := by simpa using support_card_le_of_totalDegree_le p hD
  obtain ⟨U, hU, V, hV, hv, he⟩ := exists_poly_rectangle p x y S T G hin hd hz
  exact ⟨U, hU, V, hV, hv, dense_of_total hS hT hδ hG he⟩

/-- If the initial graph is nonempty, any positive-power bound from the rectangle
lemma gives a simultaneous witness for **every** predicate known on the edges. -/
theorem edge_witness {G : Finset (A × B)} {U : Finset A} {V : Finset B} {c : ℕ}
    {P : A → B → Prop} (hG : G.Nonempty) (h : G.card^(r+1) ≤ c * (G ∩ (U ×ˢ V)).card)
    (hp : ∀ e ∈ G, P e.1 e.2) : ∃ a ∈ U, ∃ b ∈ V, (a,b) ∈ G ∧ P a b := by
  have hne : (G ∩ (U ×ˢ V)).Nonempty := by
    by_contra hn
    have hh := lt_of_lt_of_le (Nat.pow_pos hG.card_pos) h
    simp [not_nonempty_iff_eq_empty.mp hn] at hh
  obtain ⟨⟨a,b⟩, he⟩ := hne
  obtain ⟨hg, hprod⟩ := mem_inter.mp he
  exact ⟨a, (mem_product.mp hprod).1, b, (mem_product.mp hprod).2, hg, hp _ hg⟩

/-- A cleared numerator vanishes on the whole rectangle. Both the denominator
and the mobility test are required to be nonzero **only on genuine edges**.
One such surviving edge witnesses both; neither test is asserted on all pairs. -/
theorem exists_fraction_rectangle (p : MvPolynomial (σ ⊕ τ) K) (x : A → σ → K) (y : B → τ → K)
    (den mob : A → B → K) (S : Finset A) (T : Finset B) (G : Finset (A × B))
    (hin : G ⊆ S ×ˢ T) (hG : G.Nonempty) (hr : p.support.card ≤ r)
    (hz : ∀ e ∈ G, MvPolynomial.eval (Sum.elim (x e.1) (y e.2)) p / den e.1 e.2 = 0)
    (hd : ∀ e ∈ G, den e.1 e.2 ≠ 0) (hm : ∀ e ∈ G, mob e.1 e.2 ≠ 0) :
    ∃ U ⊆ S, ∃ V ⊆ T, (∀ a ∈ U, ∀ b ∈ V, MvPolynomial.eval (Sum.elim (x a) (y b)) p = 0) ∧
      G.card ^ (r+1) ≤ (r+1) * (S.card * T.card)^r * (G ∩ (U ×ˢ V)).card ∧
      ∃ a ∈ U, ∃ b ∈ V, (a,b) ∈ G ∧ den a b ≠ 0 ∧ mob a b ≠ 0 := by
  obtain ⟨U, hU, V, hV, hv, he⟩ := exists_poly_rectangle p x y S T G hin hr
    (fun e hend => (div_eq_zero_iff.mp (hz e hend)).resolve_right (hd e hend))
  exact ⟨U, hU, V, hV, hv, he, edge_witness (P := fun a b => den a b ≠ 0 ∧ mob a b ≠ 0)
    hG he (fun e hend => ⟨hd e hend, hm e hend⟩)⟩

end Polynomial
end Erdos104.SpanZeroRectangle
