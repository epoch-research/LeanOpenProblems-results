import FormalConjecturesUtil

/-!
# Anchor spaces for finitely many scalars

For any finite family in a field extension `F/K`, there are finite-dimensional
spaces `U ≤ V` in `F` with `0 < dim U`, `dim V ≤ 2 * dim U`, and `a i * U ⊆ V`
for every target `a i`. The theorems give bases for the two spaces as families in `F`.
-/

namespace AnchorSpaces104

variable (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F] {q : ℕ}

private def monomial (a : Fin q → F) (t : ℕ) (e : Fin q → Fin (t + 1)) : F :=
  ∏ i, a i ^ (e i).val

/-- The `K`-span of monomials whose individual exponents are at most `t`. -/
private def boxSpan (a : Fin q → F) (t : ℕ) : Submodule K F :=
  Submodule.span K (Set.range (monomial a t))

local instance boxSpanFinite (a : Fin q → F) (t : ℕ) : Module.Finite K (boxSpan K a t) :=
  Module.Finite.span_of_finite K (Set.finite_range (monomial a t))

private theorem boxSpan_pos (a : Fin q → F) (t : ℕ) : 0 < Module.finrank K (boxSpan K a t) := by
  have h : (1 : F) ∈ boxSpan K a t :=
    Submodule.subset_span ⟨fun _ => 0, by simp [monomial]⟩
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨1, h⟩, fun he => one_ne_zero (congrArg Subtype.val he)⟩

private theorem boxSpan_bound (a : Fin q → F) (t : ℕ) :
    Module.finrank K (boxSpan K a t) ≤ (t + 1) ^ q := by
  calc
    _ ≤ Fintype.card (Fin q → Fin (t + 1)) := finrank_range_le_card (R := K) (monomial a t)
    _ = _ := by simp

private theorem boxSpan_le_succ (a : Fin q → F) (t : ℕ) : boxSpan K a t ≤ boxSpan K a (t + 1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e, rfl⟩
  exact Submodule.subset_span ⟨fun j => (e j).castSucc, rfl⟩

private theorem mul_mem_boxSpan_succ (a : Fin q → F) (t : ℕ) (i : Fin q) {x : F}
    (hx : x ∈ boxSpan K a t) : a i * x ∈ boxSpan K a (t + 1) := by
  suffices h : boxSpan K a t ≤ (boxSpan K a (t + 1)).comap (LinearMap.mulLeft K (a i)) from h hx
  apply Submodule.span_le.mpr
  rintro _ ⟨e, rfl⟩
  change a i * monomial a t e ∈ boxSpan K a (t + 1)
  apply Submodule.subset_span
  -- Raise the exponent at exactly `i`, so the new monomial lies in the next box.
  let e' (j : Fin q) : Fin (t + 1 + 1) :=
    ⟨(if i = j then 1 else 0) + (e j).val, by have := (e j).isLt; split <;> omega⟩
  refine ⟨e', ?_⟩
  simp only [monomial, e', pow_add, Finset.prod_mul_distrib, pow_boole, Fintype.prod_ite_eq]

/-- A positive, polynomially bounded dimension sequence cannot more than double at every step. -/
private theorem exists_small_step (d : ℕ → ℕ) (q : ℕ) (h0 : 0 < d 0)
    (hd : ∀ t, d t ≤ (t + 1) ^ q) : ∃ t, d (t + 1) ≤ 2 * d t := by
  by_contra! h
  have lower (t : ℕ) : 2 ^ t ≤ d t := by
    induction t with
    | zero => exact h0
    | succ t ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 ih).trans (h t).le
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt q (r := 2) (by norm_num)).eventually_lt_const
      (show (0 : ℝ) < 1 / 2 by norm_num))
  have hratio := ht (t + 1) (Nat.le_succ t)
  change ((t + 1 : ℕ) : ℝ) ^ q / 2 ^ (t + 1) < 1 / 2 at hratio
  rw [div_lt_iff₀ (by positivity), pow_succ] at hratio
  have hlt : (t + 1) ^ q < 2 ^ t := by
    exact_mod_cast (show ((t + 1 : ℕ) : ℝ) ^ q < 2 ^ t by linarith)
  exact (not_lt_of_ge ((lower t).trans (hd t))) hlt

/-- Bases of anchor spaces for `a`: the second span contains both the first family
and every product of a target scalar with a member of the first family. -/
theorem exists_anchor_spaces_with_mem (a : Fin q → F) :
    ∃ (m k : ℕ) (u : Fin m → F) (v : Fin k → F),
      0 < m ∧ k ≤ 2 * m ∧ LinearIndependent K u ∧ LinearIndependent K v ∧
      (∀ i j, a i * u j ∈ Submodule.span K (Set.range v)) ∧
      (∀ j, u j ∈ Submodule.span K (Set.range v)) := by
  let W := boxSpan K a
  obtain ⟨t, hdim⟩ := exists_small_step (fun s => Module.finrank K (W s)) q
    (boxSpan_pos K a 0) (boxSpan_bound K a)
  let b := Module.finBasis K (W t)
  let c := Module.finBasis K (W (t + 1))
  let u := (W t).subtype ∘ b
  let v := (W (t + 1)).subtype ∘ c
  have hspan : Submodule.span K (Set.range v) = W (t + 1) := by
    dsimp only [v]
    rw [Set.range_comp, Submodule.span_image, c.span_eq, Submodule.map_subtype_top]
  refine ⟨_, _, u, v, boxSpan_pos K a t, hdim,
    b.linearIndependent.map' _ (Submodule.ker_subtype _),
    c.linearIndependent.map' _ (Submodule.ker_subtype _), ?_, ?_⟩
  · intro i j
    rw [hspan]
    exact mul_mem_boxSpan_succ K a t i (b j).property
  · intro j
    rw [hspan]
    exact boxSpan_le_succ K a t (b j).property

/-- A nonempty independent family whose products by all targets lie in a space
spanned by an independent family of at most twice its size. -/
theorem exists_anchor_spaces (a : Fin q → F) :
    ∃ (m k : ℕ) (u : Fin m → F) (v : Fin k → F),
      0 < m ∧ k ≤ 2 * m ∧ LinearIndependent K u ∧ LinearIndependent K v ∧
      ∀ i j, a i * u j ∈ Submodule.span K (Set.range v) := by
  obtain ⟨m, k, u, v, hm, hk, hu, hv, hau, _⟩ := exists_anchor_spaces_with_mem K a
  exact ⟨m, k, u, v, hm, hk, hu, hv, hau⟩

end AnchorSpaces104
