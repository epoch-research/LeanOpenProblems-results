import Submission.NonFano.StarLaw

/-! # Conditioning the rich-star event on all centers and reds

Given centers and reds, write `oneBlueFactor` for the conditional probability
that **one** blue in each group is good for *all* reds. The `b` columns are then
independent replicates, so the conditional probability of `Rich` is its `b`-th
power. Jensen allows the centers and reds to be averaged simultaneously.
-/
namespace NonFano.StarTest
open Finset
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {r b : ℕ}

/-- `(centers, reds)` followed by the array of blues, preserving all labels. -/
def splitSample : Sample r b V ≃ ((Fin r → V) × (Fin r → V)) × (Fin r → Fin b → V) where
  toFun a := (((fun i => (a i).center), fun i => (a i).red), fun i => (a i).blue)
  invFun p i := ⟨p.1.1 i, p.1.2 i, p.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Joint density of the center tuple `y` and the red tuple `x`. -/
noncomputable def seedWt (y x : Fin r → V) : ℝ := ∏ i, rootWt G (y i) * leafWt G (y i) (x i)

/-- A candidate blue is good for all reds in the complete (not merely matched) relation. -/
def goodBlue (k : ℕ) (x : Fin r → V) (v : V) : Prop := ∀ i, k ≤ ThickUI.codeg G (x i) v

noncomputable def oneBlueFactor (k : ℕ) (y x : Fin r → V) : ℝ :=
  ∏ j, mass (leafWt G (y j)) (goodBlue G k x)

theorem seedWt_nonneg (y x : Fin r → V) : 0 ≤ seedWt G y x :=
  prod_nonneg fun _ _ => mul_nonneg (rootWt_nonneg ..) (leafWt_nonneg ..)

theorem oneBlueFactor_nonneg (k : ℕ) (y x : Fin r → V) : 0 ≤ oneBlueFactor G k y x :=
  prod_nonneg fun _ _ => sum_nonneg fun _ _ => leafWt_nonneg ..

theorem sum_seedWt (hZ : 0 < Z G) : ∑ p : (Fin r → V) × (Fin r → V), seedWt G p.1 p.2 = 1 := by
  have row (z : V) : ∑ a, rootWt G z * leafWt G z a = rootWt G z := by
    rw [← mul_sum]; by_cases h : 0 < G.degree z
    · rw [sum_leafWt G z h, mul_one]
    · simp [rootWt, Nat.eq_zero_of_not_pos h]
  have inner (y : Fin r → V) : ∑ x, seedWt G y x = ∏ i, rootWt G (y i) := by
    unfold seedWt
    rw [← Fintype.prod_sum (fun i a => rootWt G (y i) * leafWt G (y i) a)]
    simp only [row]
  simp only [Fintype.sum_prod_type, inner, ← Fintype.prod_sum, sum_rootWt G hZ, prod_const_one]

theorem prob_rich_slice (r b k : ℕ) :
    prob G (fun a : Sample r b V => Rich G a k) =
    ∑ p : (Fin r → V) × (Fin r → V), seedWt G p.1 p.2 * oneBlueFactor G k p.1 p.2 ^ b := by
  classical
  let blueMass (y x : Fin r → V) := mass
    (fun z : Fin r → Fin b → V => ∏ j, ∏ u, leafWt G (y j) (z j u))
    (fun z => ∀ j u, goodBlue G k x (z j u))
  have cols (y x : Fin r → V) : blueMass y x = oneBlueFactor G k y x ^ b := by
    have inner (j : Fin r) : mass (fun f : Fin b → V => ∏ u, leafWt G (y j) (f u))
        (fun f => ∀ u, goodBlue G k x (f u)) = mass (leafWt G (y j)) (goodBlue G k x)^b := by
      rw [mass_pi (fun _ => leafWt G (y j)) (fun _ => goodBlue G k x)]; simp
    dsimp only [blueMass]; rw [mass_pi (X := Fin b → V) (fun j f => ∏ u, leafWt G (y j) (f u))
      (fun _ f => ∀ u, goodBlue G k x (f u))]
    simp only [inner, oneBlueFactor, prod_pow]
  calc
    _ = ∑ p : ((Fin r → V) × (Fin r → V)) × (Fin r → Fin b → V),
          if ∀ j u, goodBlue G k p.1.2 (p.2 j u) then
            seedWt G p.1.1 p.1.2 * (∏ j, ∏ u, leafWt G (p.1.1 j) (p.2 j u)) else 0 := by
      simp only [prob, sum_filter]; apply Fintype.sum_equiv splitSample
      intro a; dsimp only [splitSample, Equiv.coe_fn_mk, seedWt]
      have he : Rich G a k ↔ ∀ j u, goodBlue G k (fun i => (a i).red) ((a j).blue u) :=
        ⟨fun h j u i => h i j u, fun h i j u => h j u i⟩
      simp only [he, sampleWt, starWt, prod_mul_distrib]
    _ = ∑ p : (Fin r → V) × (Fin r → V), seedWt G p.1 p.2 * blueMass p.1 p.2 := by
      rw [Fintype.sum_prod_type]; simp only [blueMass, mass, sum_filter, mul_sum, mul_ite, mul_zero]
    _ = _ := by simp_rw [cols]

/-- The first-blue probability written as a product of tilted codegree columns.
This identity has no division by the host order. -/
theorem mean_oneBlueFactor (r k : ℕ) :
    (∑ p : (Fin r → V) × (Fin r → V), seedWt G p.1 p.2 * oneBlueFactor G k p.1 p.2) =
    ∑ x : Fin r → V, ∏ i, mass (fun v => (ThickUI.codeg G (x i) v : ℝ) / Z G) (goodBlue G k x) := by
  classical
  have row (x : Fin r → V) (i : Fin r) : (∑ z, rootWt G z * leafWt G z (x i) *
      mass (leafWt G z) (goodBlue G k x)) =
      mass (fun v => (ThickUI.codeg G (x i) v : ℝ) / Z G) (goodBlue G k x) := by
    simp only [mass, mul_sum]; rw [sum_comm]; simp only [sum_root_mul_leaf_mul_leaf G]
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl; intro x _; simp only [seedWt, oneBlueFactor, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => rootWt G z * leafWt G z (x i) * mass (leafWt G z) (goodBlue G k x))]
  simp only [row]

/-- Simultaneously amplify the first blue of each group to all `b` blues. -/
theorem pow_firstBlue_le_prob_rich (r b k : ℕ) (hZ : 0 < Z G) :
    (∑ x : Fin r → V, ∏ i, mass (fun v => (ThickUI.codeg G (x i) v : ℝ) / Z G)
      (goodBlue G k x))^b ≤ prob G (fun a : Sample r b V => Rich G a k) := by
  rw [prob_rich_slice, ← mean_oneBlueFactor]
  exact Real.pow_arith_mean_le_arith_mean_pow univ _ _ (fun _ _ => seedWt_nonneg ..)
    (sum_seedWt G hZ) (fun _ _ => oneBlueFactor_nonneg ..) b

end NonFano.StarTest
