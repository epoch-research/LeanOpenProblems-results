import FormalConjecturesUtil

/-! # Pointwise fourth-moment bound from bounded link matchings

At an edge, the exceptional nonsimple three-step walks have either their first or their last
internal vertex fixed. The bound for closed four-step walks then gives a uniform bound on every
entry by Cauchy--Schwarz. Normalized by the maximum degree, this bound persists at all later times.
-/
namespace E713.Kernel
open SimpleGraph Matrix Finset
open scoped BigOperators Classical
variable {X : Type*} [Fintype X]

noncomputable def ears (D : SimpleGraph X) (x y : X) : Finset (X × X) :=
  ((D.neighborFinset x) ×ˢ (D.neighborFinset y)).filter fun p => p.1 ≠ y ∧ p.2 ≠ x ∧ D.Adj p.1 p.2

lemma cube (D : SimpleGraph X) (x y : X) : (D.adjMatrix ℝ ^ 3) x y ≤
    (ears D x y).card + D.degree x + D.degree y := by
  let T := (D.neighborFinset x ×ˢ D.neighborFinset y).filter (fun p => D.Adj p.1 p.2)
  have h : (D.adjMatrix ℝ ^ 3) x y = T.card := by
    rw [show D.adjMatrix ℝ ^ 3 = D.adjMatrix ℝ * (D.adjMatrix ℝ * D.adjMatrix ℝ) by noncomm_ring,
      D.adjMatrix_mul_apply]
    simp_rw [D.mul_adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    dsimp only [T]; rw [← Finset.sum_product (D.neighborFinset x) (D.neighborFinset y)
      (fun z : X×X => if D.Adj z.1 z.2 then (1:ℝ) else 0)]
    exact Finset.sum_boole _ _
  have hsub : T ⊆ ears D x y ∪ (D.neighborFinset x ×ˢ ({x}:Finset X)) ∪
      (({y}:Finset X) ×ˢ D.neighborFinset y) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨hab,he⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    by_cases h₁ : a=y
    · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr h₁,hb⟩)
    by_cases h₂ : b=x
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨ha,mem_singleton.mpr h₂⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h₁,h₂,he⟩))
  have hh := (card_le_card hsub).trans (card_union_le ..)
  grw [card_union_le] at hh
  simp only [card_product, card_singleton, mul_one, one_mul, card_neighborFinset_eq_degree] at hh
  rw [h]; exact_mod_cast hh

noncomputable def S (D : SimpleGraph X) (Δ : ℝ) : Matrix X X ℝ := Δ⁻¹ • D.adjMatrix ℝ

omit [Fintype X] in
lemma S_apply (D : SimpleGraph X) (Δ : ℝ) (x y : X) : S D Δ x y = if D.Adj x y then 1/Δ else 0 := by
  by_cases h : D.Adj x y <;> simp [S,Matrix.smul_apply,h]

omit [Fintype X] in
lemma s_nonneg (D : SimpleGraph X) {Δ : ℝ} (hd : 0≤Δ) : ∀ x y, 0 ≤ S D Δ x y := by
  intro x y; rw [S_apply]; split <;> positivity

lemma rowsum (D : SimpleGraph X) (Δ : ℝ) (x : X) : ∑ y, S D Δ x y = (D.degree x:ℝ)/Δ := by
  simp_rw [S_apply]
  rw [← Finset.sum_filter]
  simp [←SimpleGraph.neighborFinset_eq_filter, div_eq_mul_inv]

omit [Fintype X] in
lemma s_symm (D : SimpleGraph X) (Δ : ℝ) : (S D Δ).IsSymm := by
  exact D.isSymm_adjMatrix.smul _

lemma four_diag (D : SimpleGraph X) {Δ B : ℝ} (hΔ : 0 < Δ) (hB : 0≤B)
    (hd : ∀ x, (D.degree x:ℝ) ≤ Δ)
    (hlink : ∀ x y, D.Adj x y → ((ears D x y).card:ℝ) ≤ 2*B*((D.degree x:ℝ)+D.degree y)) (x : X) :
    ((S D Δ)^4) x x ≤ (4*B+2)/Δ^2 := by
  have hA : (D.adjMatrix ℝ ^ 4) x x ≤ (4*B+2)*Δ^2 := by
    rw [show (4:ℕ)=3+1 by rfl, pow_succ, D.mul_adjMatrix_apply]
    calc _ ≤ ∑ _ ∈ D.neighborFinset x, (4*B+2)*Δ := by
             apply sum_le_sum
             intro y hy
             have hE := hlink x y ((D.mem_neighborFinset _ _).mp hy)
             have h₁ := hd x
             have h₂ := hd y
             exact (cube D x y).trans (by nlinarith [mul_nonneg hB (sub_nonneg.mpr h₁),mul_nonneg hB (sub_nonneg.mpr h₂)])
         _ = (D.degree x:ℝ)*((4*B+2)*Δ) := by simp
         _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr (hd x)) (show 0 ≤ (4*B+2)*Δ by positivity)]
  change ((Δ⁻¹ • D.adjMatrix ℝ)^4) x x ≤ _
  rw [smul_pow,Matrix.smul_apply,smul_eq_mul,inv_pow]; field_simp
  nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg Δ)]

lemma four_pair {A : Matrix X X ℝ} [DecidableEq X] (hs : A.IsSymm) {c : ℝ}
    (h : ∀ x, (A^4) x x ≤ c) (x y : X) : (A^4) x y ≤ c := by
  have hh (a b : X) : (A^4) a b = ∑ z, (A^2) a z * (A^2) b z := by
    rw [show (4:ℕ)=2+2 by rfl, pow_add, Matrix.mul_apply]
    exact sum_congr rfl (fun z _ => congrArg _ ((hs.pow 2).apply b z))
  have hxy : 2*(A^4) x y ≤ (A^4) x x + (A^4) y y := by
    simp_rw [hh]
    rw [Finset.mul_sum, ←Finset.sum_add_distrib]
    exact sum_le_sum (fun z _ => by nlinarith [sq_nonneg ((A^2) x z-(A^2) y z)])
  linarith [h x,h y]

lemma pow_cap {A : Matrix X X ℝ} [DecidableEq X] {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x y, 0 ≤ A x y) (hrow : ∀ x, ∑ y, A x y ≤ 1)
    (j : ℕ) (h : ∀ x y, (A^j) x y ≤ C) : ∀ L ≥ j, ∀ x y, (A^L) x y ≤ C := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => exact h
  | succ _ _ ih =>
    intro x y; rw [pow_succ',Matrix.mul_apply]
    calc _ ≤ ∑ z, A x z*C := sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih z y) (hA x z))
         _ ≤ C := by rw [←sum_mul]; simpa using mul_le_mul_of_nonneg_right (hrow x) hC

/-- Heat kernel upper bound. When `Δ²` is at least a constant times `t n` and `B = O(t)`,
this is a constant times `1/n`, with the constant independent of both parameters. -/
theorem bound (D : SimpleGraph X) {Δ B : ℝ} (hΔ : 0 < Δ) (hB : 0≤B)
    (hd : ∀ x, (D.degree x:ℝ) ≤ Δ)
    (hlink : ∀ x y, D.Adj x y → ((ears D x y).card:ℝ) ≤ 2*B*((D.degree x:ℝ)+D.degree y)) :
    ∀ L ≥ 4, ∀ x y, ((S D Δ)^L) x y ≤ (4*B+2)/Δ^2 :=
  pow_cap (by positivity) (s_nonneg D hΔ.le) (fun x => by simpa [rowsum, div_le_one hΔ] using hd x)
    4 (four_pair (s_symm D Δ) (four_diag D hΔ hB hd hlink))

lemma rowsum_pow_lower {A : Matrix X X ℝ} [DecidableEq X] {a : ℝ} (ha : 0≤a)
    (hA : ∀ x y, 0≤ A x y) (hr : ∀ x, a ≤ ∑ y, A x y) (L : ℕ) (x : X) :
    a^L ≤ ∑ y, (A^L) x y := by
  induction L generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ L ih =>
    rw [pow_succ', pow_succ' A, show a * a^L = a^L*a by ring]
    simp_rw [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum]
    calc _ ≤ (∑ y, A x y) * a^L := by simpa [mul_comm] using mul_le_mul_of_nonneg_right (hr x) (pow_nonneg ha L)
         _ = ∑ y, A x y * a^L := sum_mul ..
         _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hA x y)

/-- Normalizing by the number of vertices turns a positive lower row sum into a positive mean. -/
theorem density [Nonempty X] (D : SimpleGraph X) {Δ a : ℝ} (hΔ : 0<Δ) (ha : 0≤a)
    (hd : ∀ x, a*Δ ≤ (D.degree x:ℝ)) (L : ℕ) :
    a^L ≤ 𝔼 x, 𝔼 y, Fintype.card X * (S D Δ ^ L) x y := by
  apply le_expect univ_nonempty
  intro x _
  rw [← Finset.mul_expect, Fintype.card_mul_expect]
  exact rowsum_pow_lower ha (s_nonneg D hΔ.le) (fun y => by rw [rowsum,le_div_iff₀ hΔ]; exact hd y) L x
end E713.Kernel
