import Mathlib

/-!
# Finite ingredients of the polynomial incidence construction

See `Erdos571EngelLower.md` for the lower bound. The output coordinate of a
right vertex is prescribed by the left vertex and the input coordinate of
the right vertex. Consequently the number of edges does not depend on how
the polynomials are chosen.
-/

namespace Erdos571Incidence

open Finset SimpleGraph MvPolynomial

variable {A U W : Type*}

def host (f : A → U → W) : SimpleGraph (A ⊕ U × W) where
  Adj
    | .inl a, .inr p | .inr p, .inl a => f a p.1 = p.2
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | b) <;> exact id⟩

theorem host_bipartite (f : A → U → W) : (host f).IsBipartite := by
  apply Colorable.mono_left (G' := completeBipartiteGraph _ _)
  · rintro (a | a) (b | b) h <;> simp_all [host, completeBipartiteGraph]
  · exact (CompleteBipartiteGraph.bicoloring _ _).colorable

/-- Every edge has its own unique input to `f`. -/
def keyEdge (f : A → U → W) (e : A × U) : Sym2 (A ⊕ U × W) :=
  s(.inl e.1, .inr (e.2, f e.1 e.2))

theorem keyEdge_injective (f : A → U → W) : Function.Injective (keyEdge f) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  simp [keyEdge] at h
  exact Prod.ext h.1 h.2.1

open scoped Classical in
theorem host_card_edges [Fintype A] [Fintype U] [Fintype W] (f : A → U → W) :
    (host f).edgeFinset.card = Fintype.card A * Fintype.card U := by
  classical
  have he : (host f).edgeFinset = univ.image (keyEdge f) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet]
      cases x with
      | inl a =>
        cases y with
        | inl a' => simp [keyEdge, host]
        | inr p => cases p; simp [keyEdge, host]
      | inr p =>
        cases y with
        | inl a => cases p; simp [keyEdge, host]
        | inr p' => simp [keyEdge, host]
  simp [he,card_image_of_injective _ (keyEdge_injective f), Fintype.card_prod]

/-- A box of monomials (`Fin m` exponents in each variable) in each output. -/
def polynomialRule {F : Type*} [Field F] {B P m : ℕ}
    (c : Fin (B-P) → ((Fin B ⊕ Fin P) → Fin m) → F)
    (x : Fin B → F) (u : Fin P → F) : Fin (B-P) → F := fun l =>
  ∑ e, c l e * ∏ j, (Sum.elim x u j) ^ (e j).val

open scoped Classical in
theorem polynomialRule_edges {F : Type*} [Field F] [Fintype F] {B P m : ℕ}
    (c : Fin (B-P) → ((Fin B ⊕ Fin P) → Fin m) → F) :
    (host (polynomialRule c)).edgeFinset.card = (Fintype.card F)^(B+P) := by
  simp [host_card_edges, pow_add]

theorem host_order (F : Type*) [Fintype F] {B P : ℕ} (h : P ≤ B) :
    Fintype.card ((Fin B → F) ⊕ (Fin P → F) × (Fin (B-P) → F)) = 2*(Fintype.card F)^B := by
  simp [Fintype.card_sum, Fintype.card_prod, ← pow_add, Nat.add_sub_of_le h, two_mul]

/-- Interpolation on `m` distinct multivariate keys. For each pair of keys
pick a coordinate distinguishing them, not one coordinate for all the keys. -/
theorem interpolate_keys {F V : Type*} [Field F] {m : ℕ} (x : Fin m → V → F)
    (hx : Function.Injective x) (y : Fin m → F) :
    ∃ p : MvPolynomial V F, p.totalDegree ≤ m-1 ∧ ∀ i, eval (x i) p = y i := by
  classical
  have hc (i j : Fin m) (h : i ≠ j) : ∃ v, x i v ≠ x j v := by
    by_contra! hh
    exact h (hx (funext hh))
  let term (i j : Fin m) : MvPolynomial V F := if h : i ≠ j then
    let v := (hc i j h).choose
    C ((x i v - x j v)⁻¹) * (X v - C (x j v)) else 1
  have ht (i j : Fin m) : (term i j).totalDegree ≤ 1 := by
    by_cases h : i ≠ j
    · simp only [term, dif_pos h]
      refine (totalDegree_mul ..).trans ?_
      simpa using totalDegree_sub_C_le (X (hc i j h).choose : MvPolynomial V F) (x j (hc i j h).choose)
    · simp only [term, dif_neg h, totalDegree_one, zero_le]
  have ht' (i j : Fin m) : eval (x i) (term i j) = 1 := by
    by_cases h : i ≠ j
    · simp [term, h, sub_ne_zero.mpr (hc i j h).choose_spec]
    · simp only [term, dif_neg h, map_one]
  have ht₀ (i j : Fin m) (h : i ≠ j) : eval (x j) (term i j) = 0 := by simp [term,h]
  let p (i : Fin m) := ∏ j ∈ univ.erase i, term i j
  refine ⟨∑ i, C (y i) * p i, totalDegree_finsetSum_le ?_, ?_⟩
  · intro i _
    refine (totalDegree_mul ..).trans ?_
    simp only [totalDegree_C, zero_add, p]
    refine (totalDegree_finsetProd ..).trans ((sum_le_sum (fun j (_ : j ∈ univ.erase i) => ht i j)).trans ?_)
    simp [card_erase_of_mem]
  · intro i
    simp only [map_sum,map_mul,eval_C]
    rw [sum_eq_single i]
    · simp [p,ht']
    · intro j _ hji
      apply mul_eq_zero_of_right
      simp only [p, map_prod, prod_eq_zero_iff]
      exact ⟨i,mem_erase.mpr ⟨hji.symm, mem_univ _⟩,ht₀ j i hji⟩
    · simp

/-- Columns of the rectangular evaluation matrix. -/
def monomialColumn {F V : Type*} [Field F] [Fintype V] {m : ℕ}
    (x : Fin m → V → F) (e : V → Fin m) (i : Fin m) : F := ∏ j, x i j ^ (e j).val

theorem columns_span {F V : Type*} [Field F] [Fintype V] {m : ℕ} (hm : 0 < m)
    (x : Fin m → V → F) (hx : Function.Injective x) :
    Submodule.span F (Set.range (monomialColumn x)) = ⊤ := by
  classical
  apply top_unique
  intro y _
  obtain ⟨p,hp,hy⟩ := interpolate_keys x hx y
  have hb (e : p.support) (j : V) : e.val j < m := by
    have hh := (monomial_le_degreeOf j e.property).trans ((degreeOf_le_totalDegree p j).trans hp)
    omega
  let idx (e : p.support) (j : V) : Fin m := ⟨e.val j,hb e j⟩
  have he : ∑ e : p.support, p.coeff e.val • monomialColumn x (idx e) = y := by
    funext i
    rw [← hy i, eval_eq']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_coe_sort p.support (fun u => p.coeff u * ∏ j, x i j ^ u j)
  rw [← he]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx e,rfl⟩)

/-- Some ordered selection of `m` columns has nonzero determinant. -/
theorem pivot_exists {F V : Type*} [Field F] [Fintype V] {m : ℕ} (hm : 0 < m)
    (x : Fin m → V → F) (hx : Function.Injective x) :
    ∃ f : Fin m ↪ (V → Fin m), (Matrix.of (fun i j => monomialColumn x (f j) i)).det ≠ 0 := by
  classical
  obtain ⟨κ,a,ha,hs,hl⟩ := exists_linearIndependent' F (monomialColumn x)
  let _ : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite _
  rw [columns_span hm x hx] at hs
  let basis := Module.Basis.mk hl hs.ge
  have hc : Fintype.card κ = m := by
    simpa using (Module.finrank_eq_card_basis basis).symm
  let equiv := (Fintype.equivFinOfCardEq hc).symm
  let f : Fin m ↪ (V → Fin m) := ⟨a ∘ equiv, ha.comp equiv.injective⟩
  refine ⟨f, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
  exact hl.comp equiv equiv.injective

/-- Degree bookkeeping for Cramer's rule, with a possibly different
budget for each column. No Bézout bound is involved. -/
theorem det_degree {F V : Type*} [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) (MvPolynomial V F))
    (d : Fin m → ℕ) (h : ∀ i j, (A i j).totalDegree ≤ d j) : A.det.totalDegree ≤ ∑ j, d j := by
  classical
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  have hb := (totalDegree_finsetProd univ fun j => A (σ j) j).trans (sum_le_sum fun j _ => h (σ j) j)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simpa [hσ, Units.smul_def] using hb

theorem cramer_degree {F V : Type*} [Field F] {m d : ℕ} (A : Matrix (Fin m) (Fin m) (MvPolynomial V F))
    (y : Fin m → MvPolynomial V F) (h : ∀ i j, (A i j).totalDegree ≤ d)
    (hy : ∀ i, (y i).totalDegree ≤ d+1) (j : Fin m) : (A.cramer y j).totalDegree ≤ m*d+1 := by
  classical
  rw [Matrix.cramer_apply]
  refine (det_degree _ (fun k => d + if k=j then 1 else 0) ?_).trans_eq ?_
  · intro i k
    by_cases hh : k=j
    · subst k; simpa using hy i
    · simpa [Matrix.updateCol_ne hh, hh] using h i k
  · simp [sum_add_distrib]

/-- After evaluating the symbolic matrix, recover the pivot coefficients. -/
theorem pivot_recovery {F : Type*} [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (v y : Fin m → F) (h : A.mulVec v = y) (hd : A.det ≠ 0) (i : Fin m) : A.cramer y i / A.det = v i := by
  rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hd]

/-- The Engel terminal identity is in the correct orientation for (3). -/
theorem terminal_account {p b B P : ℕ} (h : p*B = b*P) : B*(b-p) = (B-P)*b := by
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm B p, h, Nat.mul_comm b P]

/-- Cancellation of the incidence variables against the independent edge equations. -/
theorem chart_count {B P a b r s L : ℕ} (h : B*a = (B-P)*b) (hle : (B-P)*(s*b) ≤ L) :
    B*(r+s*a) + (L-(B-P)*(s*b)) = L+B*r := by
  have he : B*(s*a) = (B-P)*(s*b) := by
    calc B*(s*a) = s*(B*a) := by ring
         _ = _ := by rw [h]; ring
  rw [Nat.mul_add, he]; omega

/-- Passing from fields of order `2^k` to *every* large host order. -/
theorem dyadic_window {B n k₀ : ℕ} (hB : 0 < B) (hn : 2*(2^k₀)^B ≤ n) :
    ∃ k ≥ k₀, 2*(2^k)^B ≤ n ∧ n < 2^(B+1)*(2^k)^B := by
  let b := 2^B
  have hb : 1 < b := Nat.one_lt_pow hB.ne' (by decide)
  have hbase : b^k₀ ≤ n/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (by simpa [b, Nat.pow_right_comm 2 B k₀, Nat.mul_comm] using hn)
  have hh : n/2 ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < b^k₀) hbase).ne'
  let k := Nat.log b (n/2)
  refine ⟨k,(Nat.le_log_iff_pow_le hb hh).mpr hbase,?_,?_⟩
  · have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (Nat.pow_log_le_self b hh)
    simpa [k,b,Nat.pow_right_comm 2 B, Nat.mul_comm] using this
  · have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp (Nat.lt_pow_succ_log_self hb (n/2))
    change n < b^(k+1)*2 at h
    rw [pow_succ, show b^k = (2^k)^B from Nat.pow_right_comm 2 B k] at h
    simpa [b, pow_succ 2 B, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-- `A n` can be the extremal number after isolated-vertex padding.  The
conclusion is a constant times `n^(1+P/B)` with a constant independent of `n`. -/
theorem tail_scale {B P k₀ : ℕ} (hB : 0 < B) (A : ℕ → ℕ)
    (h : ∀ k ≥ k₀, ∀ n ≥ 2*(2^k)^B, (2^k)^(B+P) ≤ A n)
    {n : ℕ} (hn : 2*(2^k₀)^B ≤ n) :
    ((n : ℝ)/(2:ℝ)^(B+1))^(1+(P:ℝ)/B) ≤ A n := by
  obtain ⟨k,hk,hs,hl⟩ := dyadic_window hB hn
  let q : ℕ := 2^k
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hb : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hl' : (n:ℝ) / 2^(B+1) ≤ (q:ℝ)^B := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(B+1))).mpr
    rw [mul_comm]
    exact_mod_cast hl.le
  calc
    _ ≤ ((q:ℝ)^B)^(1+(P:ℝ)/B) := Real.rpow_le_rpow (by positivity) hl' (by positivity)
    _ = (q:ℝ)^(B+P) := by
      rw [← Real.rpow_natCast _ B, ← Real.rpow_mul hq, ← Real.rpow_natCast _ (B+P), Nat.cast_add]
      congr 1; field_simp
    _ ≤ _ := by exact_mod_cast h k hk n hs

end Erdos571Incidence
