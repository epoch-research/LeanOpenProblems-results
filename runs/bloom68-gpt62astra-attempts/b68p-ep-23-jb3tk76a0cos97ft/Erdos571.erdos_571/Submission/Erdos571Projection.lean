import Mathlib

/-!
# Projection and packing lemmas for the finite-field lower bound

See `Erdos571EngelLower.md`. A relation on the scalar projections of **ordered
clean copies** bounds their packing number. The polynomial need not involve
all of the projection variables. No lower bound on a variety's rational
points is used.
-/

namespace Erdos571Projection

open Finset Fintype MvPolynomial

variable {F : Type*} [Field F]

/-- Ordered differences (using both orders costs only a constant in the degree). -/
noncomputable def diagPoly (F : Type*) [Field F] (s : ℕ) : MvPolynomial (Fin s) F :=
  ∏ i, ∏ j ∈ univ.erase i, (X i - X j)

theorem diag_ne_zero (s : ℕ) : diagPoly F s ≠ 0 := by
  classical
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun he => (mem_erase.mp hj).1 (X_injective he).symm)

theorem diag_vanishes {s : ℕ} (v : Fin s → F) (hv : ¬Function.Injective v) :
    eval v (diagPoly F s) = 0 := by
  classical
  simp only [Function.Injective, not_forall] at hv
  obtain ⟨i,j,he,hne⟩ := hv
  simp only [diagPoly, map_prod, map_sub, eval_X, prod_eq_zero_iff]
  exact ⟨i,mem_univ _,j,mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩,sub_eq_zero.mpr he⟩

theorem diag_degree (F : Type*) [Field F] (s : ℕ) :
    (diagPoly F s).totalDegree ≤ s * (s-1) := by
  classical
  refine (totalDegree_finsetProd ..).trans ?_
  calc
    _ ≤ ∑ i : Fin s, ∑ _j ∈ univ.erase i, 1 := by
      apply sum_le_sum; intro i _
      refine (totalDegree_finsetProd ..).trans (sum_le_sum fun j _ => ?_)
      simpa using (totalDegree_sub (X i : MvPolynomial (Fin s) F) (X j))
    _ = _ := by simp [card_erase_of_mem]

/-- The only point-counting input: the root bound on a Cartesian grid. -/
theorem grid_bound {s : ℕ} (S : Finset F) (g : MvPolynomial (Fin s) F) (hg : g ≠ 0)
    (hz : ∀ x ∈ Fintype.piFinset (fun _ : Fin s => S), eval x g = 0) : S.card ≤ g.totalDegree := by
  classical
  obtain hS | hS := S.eq_empty_or_nonempty
  · simp [hS]
  have hz' := schwartz_zippel_totalDegree hg S
  rw [filter_eq_self.mpr hz, Fintype.card_piFinset_const] at hz'
  have hpos : (0 : ℚ≥0) < S.card := by exact_mod_cast hS.card_pos
  rw [Nat.cast_pow, div_self (pow_ne_zero _ hpos.ne'), le_div_iff₀ hpos, one_mul] at hz'
  exact_mod_cast hz'

/-- Good coefficients can be chosen by finite search *in the base field*;
no preservation of nonvanishing under arbitrary specialization is presumed. -/
theorem specialize_nonzero [Fintype F] {L s : ℕ}
    (Q : MvPolynomial (Fin s) (MvPolynomial (Fin L) F)) {d : Fin s →₀ ℕ}
    (hd : coeff d Q ≠ 0) (hdeg : (coeff d Q).totalDegree < Fintype.card F) :
    ∃ c : Fin L → F, MvPolynomial.map (eval c) Q ≠ 0 := by
  classical
  by_contra! hh
  apply hdeg.not_ge
  rw [← Finset.card_univ (α := F)]
  apply grid_bound _ _ hd
  intro c _
  simpa only [coeff_map, coeff_zero] using congrArg (coeff d) (hh c)

/-- If the relation holds on the distinct tuples, specialize its product
with `diagPoly` on the entire grid and use only a polynomial *upper* bound. -/
theorem distinct_grid_bound {s : ℕ} (S : Finset F) (p : MvPolynomial (Fin s) F)
    (hp : p ≠ 0) (h : ∀ w : Fin s → F, (∀ i, w i ∈ S) → Function.Injective w → eval w p = 0) :
    S.card ≤ p.totalDegree + s * (s-1) := by
  classical
  let g := p * diagPoly F s
  have hg : g ≠ 0 := mul_ne_zero hp (diag_ne_zero _)
  have hz (x) (hx : x ∈ Fintype.piFinset fun _ : Fin s => S) : eval x g = 0 := by
    rw [show g = _ from rfl, map_mul]
    by_cases hx' : Function.Injective x
    · simp [h x (Fintype.mem_piFinset.mp hx) hx']
    · simp [diag_vanishes x hx']
  have hc := grid_bound S g hg hz
  exact hc.trans ((totalDegree_mul ..).trans (Nat.add_le_add_left (diag_degree F s) _))

/-- The `t` vectors are images of a fixed interior vertex in `t` disjoint
copies. An embedding of `Fin s` into `Fin t` selects ordered distinct copies. -/
theorem packing_bound {s B t D : ℕ} (x : Fin t → Fin B → F) (hx : Function.Injective x)
    (p : Fin B → MvPolynomial (Fin s) F) (hp : ∀ j, p j ≠ 0)
    (hdeg : ∀ j, (p j).totalDegree + s * (s-1) ≤ D)
    (hrel : ∀ j (f : Fin s ↪ Fin t), eval (fun k => x (f k) j) (p j) = 0) :
    t ≤ D ^ B := by
  classical
  let S (j : Fin B) := univ.image fun i : Fin t => x i j
  have hb (j : Fin B) : (S j).card ≤ D := by
    refine (distinct_grid_bound (S j) (p j) (hp j) ?_).trans (hdeg j)
    intro w hw hw'
    have he (k) : ∃ i : Fin t, x i j = w k := by simpa [S] using hw k
    choose f hf using he
    let e : Fin s ↪ Fin t := ⟨f, fun k l h => hw' <| (hf k).symm.trans ((congrArg (fun i => x i j) h).trans (hf l))⟩
    have hh := hrel j e
    change eval (fun k => x (f k) j) (p j) = 0 at hh
    simpa only [hf] using hh
  have hs : Set.MapsTo x (univ : Finset (Fin t)) (Fintype.piFinset S) := by
    intro i _
    exact Fintype.mem_piFinset.mpr fun j => mem_image_of_mem _ (mem_univ i)
  calc
    t ≤ ∏ j, (S j).card := by simpa using card_le_card_of_injOn x hs hx.injOn
    _ ≤ ∏ _j : Fin B, D := prod_le_prod' (fun j _ => hb j)
    _ = _ := by simp

end Erdos571Projection
