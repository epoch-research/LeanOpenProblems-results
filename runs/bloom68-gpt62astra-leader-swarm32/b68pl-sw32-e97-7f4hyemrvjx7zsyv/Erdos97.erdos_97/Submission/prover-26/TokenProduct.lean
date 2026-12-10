import FormalConjecturesUtil

/-!
# Finite prefixes of token weights

The point for a coloring is the product, over all tokens, of the factors at
stages strictly before that token's color. Logarithmic jets add over the same
prefixes. Most statements here work in any number of colors and tokens.
-/

open scoped BigOperators Topology
open Filter Finset Complex

namespace TokenProduct

variable {J : Type*} [Fintype J] {m : ℕ}

/-- Product of all stage factors used by a coloring `σ`. -/
noncomputable def eval {A : Type*} [CommMonoid A] (σ : J → Fin m)
    (g : J → Fin m → A) : A :=
  ∏ j, ∏ l ∈ Finset.Iio (σ j), g j l

/-- Sum of all stage increments used by a coloring `σ`. -/
noncomputable def jet {A : Type*} [AddCommMonoid A] (σ : J → Fin m)
    (d : J → Fin m → A) : A :=
  ∑ j, ∑ l ∈ Finset.Iio (σ j), d j l

lemma eval_mul {A : Type*} [CommMonoid A] (σ : J → Fin m) (g f : J → Fin m → A) :
    eval σ (fun j l ↦ g j l * f j l) = eval σ g * eval σ f := by
  simp only [eval, Finset.prod_mul_distrib]

lemma jet_add {A : Type*} [AddCommMonoid A] (σ : J → Fin m) (g f : J → Fin m → A) :
    jet σ (fun j l ↦ g j l + f j l) = jet σ g + jet σ f := by
  simp only [jet, Finset.sum_add_distrib]

lemma jet_mul_left {A : Type*} [Semiring A] (σ : J → Fin m) (a : A) (d : J → Fin m → A) :
    jet σ (fun j l ↦ a * d j l) = a * jet σ d := by
  simp only [jet, Finset.mul_sum]

lemma jet_ofReal (σ : J → Fin m) (d : J → Fin m → ℝ) :
    jet σ (fun j l ↦ ((d j l : ℝ) : ℂ)) = ((jet σ d : ℝ) : ℂ) := by
  simp only [jet, Complex.ofReal_sum]

lemma exp_jet (σ : J → Fin m) (d : J → Fin m → ℂ) :
    Complex.exp (jet σ d) = eval σ (fun j l ↦ Complex.exp (d j l)) := by
  simp only [jet, eval, Complex.exp_sum]

/-- Factor a product with two real jet coordinates in its logarithm. -/
lemma eval_fac (σ : J → Fin m) (g b : J → Fin m → ℂ) (d h : J → Fin m → ℝ)
    (u v : ℂ)
    (hg : ∀ j l, g j l = b j l * Complex.exp (u * d j l + v * h j l)) :
    eval σ g = eval σ b * Complex.exp (u * jet σ d + v * jet σ h) := by
  have he : g = fun j l ↦ b j l * Complex.exp (u * d j l + v * h j l) := by
    funext j l; exact hg j l
  rw [he, eval_mul, ← exp_jet, jet_add, jet_mul_left, jet_mul_left, jet_ofReal, jet_ofReal]

/-- Scalar jet convergence under finite products, on any filter. -/
lemma tendsto_jet {E A : Type*} [TopologicalSpace A] [AddCommMonoid A] [ContinuousAdd A]
    (F : Filter E) (σ : J → Fin m) (d : E → J → Fin m → A) (q : J → Fin m → A)
    (hd : ∀ j l, Tendsto (fun e ↦ d e j l) F (𝓝 (q j l))) :
    Tendsto (fun e ↦ jet σ (d e)) F (𝓝 (jet σ q)) := by
  unfold jet
  exact tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun l _ ↦ hd j l

/-- Macro weights that depend only on the stage can be gathered by color counts. -/
lemma eval_base {A : Type*} [CommMonoid A] (σ : J → Fin m) (b : Fin m → A) :
    eval σ (fun _ l ↦ b l) =
      ∏ c : Fin m, (∏ l ∈ Finset.Iio c, b l) ^ (Finset.univ.filter (fun j ↦ σ j = c)).card := by
  classical
  unfold eval
  rw [← Finset.prod_fiberwise (s := Finset.univ) σ]
  refine Finset.prod_congr rfl fun c hc ↦ ?_
  calc
    ∏ j ∈ Finset.univ.filter (fun j ↦ σ j = c), ∏ l ∈ Finset.Iio (σ j), b l =
        ∏ _j ∈ Finset.univ.filter (fun j ↦ σ j = c), ∏ l ∈ Finset.Iio c, b l := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [(Finset.mem_filter.mp hj).2]
    _ = _ := by simp

/-- Nonvanishing of every factor ensures nonvanishing of every site. -/
lemma eval_ne_zero {A : Type*} [CommMonoidWithZero A] [Nontrivial A] [NoZeroDivisors A]
    (σ : J → Fin m) (g : J → Fin m → A) (hg : ∀ j l, g j l ≠ 0) : eval σ g ≠ 0 := by
  unfold eval
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun l _ ↦ hg j l

/-- The macro part common to all color-count layers, times the prefix at their
active color. -/
lemma eval_base_active {A : Type*} [CommMonoid A] (σ : J → Fin m) (b : Fin m → A)
    (c : Fin m) (k : ℕ)
    (hc : ∀ l, (Finset.univ.filter (fun j ↦ σ j = l)).card = if l = c then k+1 else k) :
    eval σ (fun _ l ↦ b l) =
      (∏ w : Fin m, (∏ l ∈ Finset.Iio w, b l)^k) * (∏ l ∈ Finset.Iio c, b l) := by
  classical
  rw [eval_base]
  let p := fun w : Fin m ↦ ∏ l ∈ Finset.Iio w, b l
  change ∏ w, p w ^ (Finset.univ.filter (fun j ↦ σ j = w)).card = (∏ w, p w ^ k) * p c
  calc
    _ = ∏ w, p w ^ k * (if c = w then p w else 1) := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [hc]
      by_cases h : w = c
      · simp [h, pow_succ]
      · simp [h, Ne.symm h]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- Upon advancing the color by one, its prefix is multiplied by exactly the
current factor, including at the cyclic wraparound. -/
lemma prefix_next {A : Type*} [CommMonoid A] (g : Fin (m+1) → A)
    (hg : ∏ l, g l = 1) (c : Fin (m+1)) :
    (∏ l ∈ Finset.Iio (c+1), g l) = (∏ l ∈ Finset.Iio c, g l) * g c := by
  classical
  by_cases hc : c = Fin.last m
  · subst c
    have hz : Fin.last m + 1 = 0 := Fin.ext (by simp)
    rw [hz]
    have ht : Finset.Iio (Fin.last m) = Finset.univ.erase (Fin.last m) := by
      ext w
      simp only [Finset.mem_Iio, Finset.mem_erase, Finset.mem_univ, and_true]
      exact lt_iff_le_and_ne.trans (and_iff_right (Fin.le_last _))
    rw [ht, Finset.prod_erase_mul _ _ (Finset.mem_univ _), hg]
    apply Finset.prod_eq_one
    intro l hl
    exact False.elim ((Fin.not_lt_zero l) (Finset.mem_Iio.mp hl))
  · have hi : Finset.Iio (c+1) = insert c (Finset.Iio c) := by
      ext w
      simp only [Finset.mem_Iio, Finset.mem_insert]
      rw [Fin.lt_def, Fin.val_add_one, if_neg hc, Fin.lt_def]
      rw [← Fin.val_inj]
      omega
    rw [hi, Finset.prod_insert (by simp)]
    exact mul_comm _ _

/-- Updating a single token with a known factor multiplies the entire point by
that factor. -/
lemma eval_update [DecidableEq J] {A : Type*} [CommMonoid A] (σ : J → Fin m)
    (g : J → Fin m → A) (j : J) (c : Fin m) (v : A)
    (hv : (∏ l ∈ Finset.Iio c, g j l) = (∏ l ∈ Finset.Iio (σ j), g j l) * v) :
    eval (Function.update σ j c) g = eval σ g * v := by
  classical
  unfold eval
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  rw [show (∏ k, ∏ l ∈ Finset.Iio (σ k), g k l) =
      (∏ k ∈ Finset.univ.erase j, ∏ l ∈ Finset.Iio (σ k), g k l) *
      (∏ l ∈ Finset.Iio (σ j), g j l) from (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm]
  rw [Function.update_self, hv, ← mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

end TokenProduct
