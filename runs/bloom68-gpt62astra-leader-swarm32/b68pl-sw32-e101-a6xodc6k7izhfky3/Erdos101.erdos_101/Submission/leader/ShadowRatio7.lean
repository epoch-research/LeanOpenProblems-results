import Submission.HeightCover14

/-!
# Recovering a bounded ratio space for the whole web

For a subspace `D` containing `1`, use the least power of `D` containing a
scalar, with the value capped at `100` (including for scalars outside the
generated algebra). Multiplication adds degrees, and subtraction costs no
more than the sum because the powers are nested. Thus `recover_missing`
applies in the original chart, with no restriction to a smaller field.
-/

namespace Erdos101.ShadowRatio7

open scoped Pointwise

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- `100` is a sentinel, so we can take the minimum over *all* scalars. -/
private theorem degree_exists (D : Submodule k F) (x : F) :
    ∃ n : ℕ, n = 100 ∨ x ∈ D ^ n := ⟨100, Or.inl rfl⟩

private noncomputable def degree (D : Submodule k F) (x : F) : ℕ := by
  classical
  exact Nat.find (degree_exists D x)

private theorem degree_cap (D : Submodule k F) (x : F) : degree D x ≤ 100 := by
  classical
  exact Nat.find_min' (degree_exists D x) (Or.inl rfl)

private theorem degree_le_of_mem (D : Submodule k F) {x : F} {n : ℕ} (hx : x ∈ D ^ n) :
    degree D x ≤ n := by
  classical
  exact Nat.find_min' (degree_exists D x) (Or.inr hx)

private theorem mem_degree (D : Submodule k F) {x : F} (h : degree D x < 100) :
    x ∈ D ^ degree D x := by
  classical
  have hs : degree D x = 100 ∨ x ∈ D ^ degree D x := Nat.find_spec (degree_exists D x)
  exact hs.resolve_left h.ne

private theorem mem_of_degree_le {D : Submodule k F} (hD : 1 ≤ D) {x : F} {n : ℕ}
    (hn : n < 100) (h : degree D x ≤ n) : x ∈ D ^ n :=
  pow_le_pow_right' hD h (mem_degree D (lt_of_le_of_lt h hn))

private theorem degree_binary (D : Submodule k F) (op : F → F → F)
    (hop : ∀ {m n : ℕ} {x y : F}, x ∈ D ^ m → y ∈ D ^ n → op x y ∈ D ^ (m + n))
    (x y : F) : degree D (op x y) ≤ degree D x + degree D y := by
  by_cases h : 100 ≤ degree D x + degree D y
  · exact (degree_cap D (op x y)).trans h
  · exact degree_le_of_mem D (hop (mem_degree D (by omega)) (mem_degree D (by omega)))

private theorem degree_mul (D : Submodule k F) (x y : F) :
    degree D (x * y) ≤ degree D x + degree D y := by
  apply degree_binary D (· * ·)
  intro m n a b ha hb
  rw [pow_add]
  exact Submodule.mul_mem_mul ha hb

private theorem degree_sub (D : Submodule k F) (hD : 1 ≤ D) (x y : F) :
    degree D (x - y) ≤ degree D x + degree D y := by
  apply degree_binary D (· - ·)
  intro m n a b ha hb
  exact (D ^ (m + n)).sub_mem ((pow_le_pow_right' hD (Nat.le_add_right m n)) ha)
    ((pow_le_pow_right' hD (Nat.le_add_left n m)) hb)

/-- `D^n` is spanned by the length-`n` products from `S`. Repeated products
collapsing to a common scalar only decreases the size of the spanning set. -/
private theorem span_power_size (S : Finset F) (n : ℕ) :
    Module.Finite k ((Submodule.span k (S : Set F)) ^ n : Submodule k F) ∧
    Module.finrank k ((Submodule.span k (S : Set F)) ^ n : Submodule k F) ≤ S.card ^ n := by
  classical
  rw [Submodule.span_pow, ← Finset.coe_pow]
  exact ⟨inferInstance, (finrank_span_finset_le_card (R := k) (S ^ n)).trans Finset.card_pow_le⟩

/-- If the good homogeneous representatives have coordinates in the span of at
most `M` scalars, every defined coordinate ratio on the *whole* web belongs
to `U/U` for one common space of dimension at most `(M + 1) ^ 32`.
`q` is already individually scaled in one common chart. We do not need the
additional hypothesis `W0 ⊆ G.sites`. -/
theorem all_ratio {κ : Type*} [DecidableEq κ]
    (A : Finset F) {M : ℕ} (hA : A.card ≤ M)
    (G : HeightCover14.Web κ) (W0 : Finset κ) (q : κ → Fin 3 → F)
    (hrare : ∀ x ∈ G.sites, (G.sites \ W0).card + 1 < (G.star x).card)
    (hgood : ∀ x ∈ W0, ∀ i, q x i ∈ Submodule.span k (A : Set F))
    (hne : ∀ x ∈ G.sites, q x ≠ 0)
    (hfaith : ∀ x ∈ G.sites, ∀ y ∈ G.sites, x ≠ y → ∀ a : F, q x ≠ a • q y)
    (hline : ∀ e ∈ G.edges, ∀ s ∈ e, ∀ t ∈ e, s ≠ t → ∀ x ∈ G.sites,
      x ∈ e ↔ ∃ a b : F, q x = a • q s + b • q t) :
    ∃ U : Submodule k F, Module.Finite k U ∧ Module.finrank k U ≤ (M + 1) ^ 32 ∧
      ∀ x ∈ G.sites, ∀ i b : Fin 3, q x b ≠ 0 →
        ∃ t ∈ U, t ≠ 0 ∧ (q x i / q x b) * t ∈ U := by
  classical
  let S : Finset F := insert 1 A
  let D := Submodule.span k (S : Set F)
  have hD : 1 ≤ D := Submodule.one_le.mpr
    (Submodule.subset_span (Finset.mem_insert_self (1 : F) A))
  have hAD : Submodule.span k (A : Set F) ≤ D :=
    Submodule.span_mono (fun _ hx => Finset.mem_insert_of_mem hx)
  let H (x : F) : ℝ := degree D x
  have hmul (x y : F) : H (x * y) ≤ H x + H y := by
    dsimp only [H]; exact_mod_cast degree_mul D x y
  have hsub (x y : F) : H (x - y) ≤ H x + H y + 0 := by
    rw [add_zero]; dsimp only [H]; exact_mod_cast degree_sub D hD x y
  have hW (x : κ) (hx : x ∈ W0) (i : Fin 3) : H (q x i) ≤ 1 := by
    have h : degree D (q x i) ≤ 1 :=
      degree_le_of_mem D (by simpa only [pow_one] using hAD (hgood x hx i))
    dsimp only [H]; exact_mod_cast h
  have hscale := HeightCover14.recover_missing G q (B := 1) (C := 0) H
    hmul hsub hrare hW hne hfaith hline
  -- Keep the exponent symbolic: type checking need not unfold a 32-fold product.
  generalize hN : (32 : ℕ) = N
  obtain ⟨hfin, hdim⟩ := span_power_size (k := k) S N
  have hS : S.card ≤ M + 1 :=
    (Finset.card_insert_le (1 : F) A).trans (Nat.add_le_add_right hA 1)
  refine ⟨D ^ N, hfin, hdim.trans (Nat.pow_le_pow_left hS N), ?_⟩
  intro x hx i b hb
  obtain ⟨r, hr, hcoords⟩ := hscale x hx
  have hmem (j : Fin 3) : r * q x j ∈ D ^ N := by
    have hj : (degree D (r * q x j) : ℝ) ≤ 32 := by simpa [H] using hcoords j
    have hd : degree D (r * q x j) ≤ 32 := by exact_mod_cast hj
    exact mem_of_degree_le (n := N) (x := r * q x j) hD (by omega) (by omega)
  refine ⟨r * q x b, hmem b, mul_ne_zero hr hb, ?_⟩
  rw [mul_left_comm (q x i / q x b) r, div_mul_cancel₀ _ hb]
  exact hmem i

end Erdos101.ShadowRatio7

#print axioms Erdos101.ShadowRatio7.all_ratio
