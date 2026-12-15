import FormalConjecturesUtil

/-!
# Weighted Simplex Formulation and Reductions for Erdős Problem 23

This module establishes:
1. Triangle-freeness (`CliqueFree 3`) adjacency eliminators.
2. The weighted monochromatic cut functional `monoWeight` and its continuous multilinear
   relaxation `quadCut`, together with deterministic multilinear rounding.
3. The exact `1/25` bound for all weighted graphs homomorphic to `C₅`.
4. Reduction of `Erdos23.erdos_23` to the weighted simplex bound `monoWeight ≤ 1/25`.
-/

open SimpleGraph BigOperators

namespace Erdos23

section TriangleFree

lemma no_triangle_of_cliqueFree_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    False := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have huw_ne : u ≠ w := G.ne_of_adj huw
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  refine hG ({u, v, w} : Finset V) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact huv
    · exact huw
    · exact huv.symm
    · exact (hxy rfl).elim
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact (hxy rfl).elim
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw_ne]
    · simp [huv_ne, huw_ne]

end TriangleFree

section WeightedCut

open scoped Classical in
/-- Weighted monochromatic edge weight of a boolean cut `c : V → Bool`. -/
noncomputable def monoWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (c : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then w u * w v else 0

open scoped Classical in
/-- Multilinear continuous relaxation of `monoWeight` for `z : V → [-1, 1]`. -/
noncomputable def quadCut {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w z : V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * (1 + z u * z v) else 0

lemma quadCut_of_bool {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (c : V → Bool) :
    quadCut G w (fun v => if c v then (1 : ℝ) else -1) = monoWeight G w c := by
  classical
  unfold quadCut monoWeight
  have hsum :
      (∑ u : V, ∑ v : V,
        if G.Adj u v then
          w u * w v * (1 + (if c u then (1 : ℝ) else -1) * (if c v then (1 : ℝ) else -1))
        else 0) =
      2 * ∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then w u * w v else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u v
    · cases hcu : c u <;> cases hcv : c v <;> simp [hadj] <;> ring
    · simp [hadj]
  rw [hsum]
  ring

lemma quadCut_convex_update {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w z : V → ℝ) (v₀ : V) :
    let t := (1 + z v₀) / 2
    quadCut G w z =
      t * quadCut G w (Function.update z v₀ 1) +
      (1 - t) * quadCut G w (Function.update z v₀ (-1)) := by
  classical
  intro t
  unfold quadCut
  have hterm : ∀ u v : V,
      (if G.Adj u v then w u * w v * (1 + z u * z v) else 0) =
      t * (if G.Adj u v then
            w u * w v * (1 + Function.update z v₀ 1 u * Function.update z v₀ 1 v) else 0) +
      (1 - t) * (if G.Adj u v then
            w u * w v * (1 + Function.update z v₀ (-1) u * Function.update z v₀ (-1) v) else 0) := by
    intro u v
    by_cases hadj : G.Adj u v
    · have hne : u ≠ v := G.ne_of_adj hadj
      by_cases hu : u = v₀
      · subst hu
        have hv : v ≠ u := hne.symm
        simp only [hadj, ↓reduceIte, Function.update_self, Function.update_of_ne hv, t]
        ring
      · by_cases hv : v = v₀
        · subst hv
          simp only [hadj, ↓reduceIte, Function.update_self, Function.update_of_ne hu, t]
          ring
        · simp only [hadj, ↓reduceIte, Function.update_of_ne hu, Function.update_of_ne hv, t]
          ring
    · simp [hadj]
  have hsum :
      (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * (1 + z u * z v) else 0) =
      t * (∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * (1 + Function.update z v₀ 1 u * Function.update z v₀ 1 v) else 0) +
      (1 - t) * (∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * (1 + Function.update z v₀ (-1) u * Function.update z v₀ (-1) v) else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v
  rw [hsum]
  ring

/-- Deterministic multilinear rounding: every `[-1, 1]` assignment rounds to a boolean cut
with no larger `monoWeight`. -/
lemma exists_bool_cut_le_quadCut {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w z : V → ℝ) (hz : ∀ v, -1 ≤ z v ∧ z v ≤ 1) :
    ∃ c : V → Bool, monoWeight G w c ≤ quadCut G w z := by
  classical
  suffices h_ind : ∀ n : ℕ, ∀ z' : V → ℝ,
      (∀ v, -1 ≤ z' v ∧ z' v ≤ 1) →
      (Finset.univ.filter fun v : V => z' v ≠ 1 ∧ z' v ≠ -1).card = n →
      ∃ c : V → Bool, monoWeight G w c ≤ quadCut G w z' by
    exact h_ind _ z hz rfl
  intro n
  induction n with
  | zero =>
    intro z' _ hcard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    refine ⟨fun v => decide (z' v = 1), ?_⟩
    rw [← quadCut_of_bool]
    suffices hfun : (fun v => if decide (z' v = 1) then (1 : ℝ) else -1) = z' by rw [hfun]
    ext v
    have hv := hcard (Finset.mem_univ v)
    by_cases h1 : z' v = 1
    · simp [h1]
    · have hneg1 : z' v = -1 := by
        by_contra hne
        exact hv ⟨h1, hne⟩
      simp [hneg1]; norm_num
  | succ k ih =>
    intro z' hz' hcard
    have hpos : 0 < (Finset.univ.filter fun v : V => z' v ≠ 1 ∧ z' v ≠ -1).card := by omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
    have h_card_upd : ∀ b : ℝ, (b = 1 ∨ b = -1) →
        (Finset.univ.filter fun v : V =>
          Function.update z' v₀ b v ≠ 1 ∧ Function.update z' v₀ b v ≠ -1).card = k := by
      intro b hb
      have hsub : (Finset.univ.filter fun v : V =>
          Function.update z' v₀ b v ≠ 1 ∧ Function.update z' v₀ b v ≠ -1) =
          (Finset.univ.filter fun v : V => z' v ≠ 1 ∧ z' v ≠ -1).erase v₀ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hv : v = v₀
        · subst hv
          rcases hb with rfl | rfl <;> simp
        · simp [hv]
      rw [hsub, Finset.card_erase_of_mem hv₀, hcard]
      omega
    have hz_pos : ∀ v, -1 ≤ Function.update z' v₀ 1 v ∧ Function.update z' v₀ 1 v ≤ 1 := by
      intro v; by_cases hv : v = v₀
      · subst hv; simp
      · simp [Function.update_of_ne hv, hz' v]
    have hz_neg : ∀ v, -1 ≤ Function.update z' v₀ (-1) v ∧ Function.update z' v₀ (-1) v ≤ 1 := by
      intro v; by_cases hv : v = v₀
      · subst hv; simp
      · simp [Function.update_of_ne hv, hz' v]
    have hconv := quadCut_convex_update G w z' v₀
    dsimp only at hconv
    have ht0 : 0 ≤ (1 + z' v₀) / 2 := by linarith [(hz' v₀).1]
    have ht1 : 0 ≤ 1 - (1 + z' v₀) / 2 := by linarith [(hz' v₀).2]
    by_cases hcmp : quadCut G w (Function.update z' v₀ 1) ≤ quadCut G w (Function.update z' v₀ (-1))
    · obtain ⟨c, hc⟩ := ih (Function.update z' v₀ 1) hz_pos (h_card_upd 1 (Or.inl rfl))
      refine ⟨c, hc.trans ?_⟩
      nlinarith
    · obtain ⟨c, hc⟩ := ih (Function.update z' v₀ (-1)) hz_neg (h_card_upd (-1) (Or.inr rfl))
      refine ⟨c, hc.trans ?_⟩
      nlinarith

end WeightedCut

section HomC5

/-- Five nonnegative reals summing to `1` have an adjacent cyclic product at most `1/25`. -/
lemma c5_cyclic_prod_le (a₀ a₁ a₂ a₃ a₄ : ℝ)
    (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄)
    (hsum : a₀ + a₁ + a₂ + a₃ + a₄ = 1) :
    a₀ * a₁ ≤ 1 / 25 ∨ a₁ * a₂ ≤ 1 / 25 ∨ a₂ * a₃ ≤ 1 / 25 ∨
    a₃ * a₄ ≤ 1 / 25 ∨ a₄ * a₀ ≤ 1 / 25 := by
  by_contra! hall
  rcases hall with ⟨hp0, hp1, hp2, hp3, hp4⟩
  -- Pad (a₀, a₁, a₂, a₃, a₄) with three copies of 1/5 and apply 3-level binary AM-GM!
  have amgm2 : ∀ x y : ℝ, x * y ≤ ((x + y) / 2) ^ 2 := fun x y => by
    nlinarith [sq_nonneg (x - y)]
  have s01 := amgm2 a₀ a₁
  have s23 := amgm2 a₂ a₃
  have s45 := amgm2 a₄ (1 / 5 : ℝ)
  have s67 : (1 / 5 : ℝ) * (1 / 5) ≤ (((1 / 5 : ℝ) + 1 / 5) / 2) ^ 2 := amgm2 _ _
  have p1 : (a₀ * a₁) * (a₂ * a₃) ≤ ((a₀ + a₁ + a₂ + a₃) / 4) ^ 4 := by
    have hq := amgm2 ((a₀ + a₁) / 2) ((a₂ + a₃) / 2)
    have hmul : (a₀ * a₁) * (a₂ * a₃) ≤ (((a₀ + a₁) / 2) ^ 2) * (((a₂ + a₃) / 2) ^ 2) :=
      mul_le_mul s01 s23 (mul_nonneg h2 h3) (sq_nonneg _)
    have hsq : ((a₀ + a₁) / 2) * ((a₂ + a₃) / 2) ≤ ((a₀ + a₁ + a₂ + a₃) / 4) ^ 2 := by
      convert hq using 1; ring
    have hpow : (((a₀ + a₁) / 2) * ((a₂ + a₃) / 2)) ^ 2 ≤ (((a₀ + a₁ + a₂ + a₃) / 4) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hsq 2
    calc (a₀ * a₁) * (a₂ * a₃)
        ≤ (((a₀ + a₁) / 2) * ((a₂ + a₃) / 2)) ^ 2 := by linarith [hmul, sq_nonneg ((a₀+a₁)/2)]
      _ ≤ ((a₀ + a₁ + a₂ + a₃) / 4) ^ 4 := by convert hpow using 1; ring
  have p2 : (a₄ * (1 / 5 : ℝ)) * (1 / 25 : ℝ) ≤ ((a₄ + 3 / 5) / 4) ^ 4 := by
    have hq := amgm2 ((a₄ + 1 / 5) / 2) (1 / 5 : ℝ)
    have hmul : (a₄ * (1 / 5 : ℝ)) * (1 / 25 : ℝ) ≤ (((a₄ + 1 / 5) / 2) ^ 2) * ((1 / 5 : ℝ) ^ 2) := by
      nlinarith [s45]
    have hsq : ((a₄ + 1 / 5) / 2) * (1 / 5 : ℝ) ≤ ((a₄ + 3 / 5) / 4) ^ 2 := by
      convert hq using 1; ring
    have hpow : (((a₄ + 1 / 5) / 2) * (1 / 5 : ℝ)) ^ 2 ≤ (((a₄ + 3 / 5) / 4) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsq 2
    calc (a₄ * (1 / 5 : ℝ)) * (1 / 25 : ℝ)
        ≤ (((a₄ + 1 / 5) / 2) * (1 / 5 : ℝ)) ^ 2 := by convert hmul using 1; ring
      _ ≤ ((a₄ + 3 / 5) / 4) ^ 4 := by convert hpow using 1; ring
  have p_all : a₀ * a₁ * a₂ * a₃ * a₄ * (1 / 125 : ℝ) ≤ (1 / 5 : ℝ) ^ 8 := by
    have h12 : ((a₀ * a₁) * (a₂ * a₃)) * ((a₄ * (1 / 5 : ℝ)) * (1 / 25 : ℝ)) ≤
        (((a₀ + a₁ + a₂ + a₃) / 4) ^ 4) * (((a₄ + 3 / 5) / 4) ^ 4) :=
      mul_le_mul p1 p2 (by positivity) (by positivity)
    have hq := amgm2 ((a₀ + a₁ + a₂ + a₃) / 4) ((a₄ + 3 / 5) / 4)
    have havg : ((a₀ + a₁ + a₂ + a₃) / 4 + (a₄ + 3 / 5) / 4) / 2 = (1 / 5 : ℝ) := by linarith
    rw [havg] at hq
    have hpow4 : (((a₀ + a₁ + a₂ + a₃) / 4) * ((a₄ + 3 / 5) / 4)) ^ 4 ≤ ((1 / 5 : ℝ) ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hq 4
    calc a₀ * a₁ * a₂ * a₃ * a₄ * (1 / 125 : ℝ)
        = ((a₀ * a₁) * (a₂ * a₃)) * ((a₄ * (1 / 5 : ℝ)) * (1 / 25 : ℝ)) := by ring
      _ ≤ (((a₀ + a₁ + a₂ + a₃) / 4) * ((a₄ + 3 / 5) / 4)) ^ 4 := by convert h12 using 1; ring
      _ ≤ (1 / 5 : ℝ) ^ 8 := by convert hpow4 using 1; ring
  have hprod5 : a₀ * a₁ * a₂ * a₃ * a₄ ≤ (1 / 5 : ℝ) ^ 5 := by linarith
  have hsq_strict : (1 / 25 : ℝ) ^ 5 < (a₀ * a₁) * (a₁ * a₂) * (a₂ * a₃) * (a₃ * a₄) * (a₄ * a₀) := by
    have m1 : (1 / 25 : ℝ) * (1 / 25) < (a₀ * a₁) * (a₁ * a₂) :=
      mul_lt_mul'' hp0 hp1 (by positivity) (by positivity)
    have m2 : (1 / 25 : ℝ) * (1 / 25) < (a₂ * a₃) * (a₃ * a₄) :=
      mul_lt_mul'' hp2 hp3 (by positivity) (by positivity)
    have m3 : ((1 / 25 : ℝ) * (1 / 25)) * ((1 / 25) * (1 / 25)) <
        ((a₀ * a₁) * (a₁ * a₂)) * ((a₂ * a₃) * (a₃ * a₄)) :=
      mul_lt_mul'' m1 m2 (by positivity) (by positivity)
    have m4 := mul_lt_mul'' m3 hp4 (by positivity) (by positivity)
    linarith
  have hsq_le : (a₀ * a₁) * (a₁ * a₂) * (a₂ * a₃) * (a₃ * a₄) * (a₄ * a₀) ≤ (1 / 25 : ℝ) ^ 5 := by
    have hsq := pow_le_pow_left₀ (by positivity) hprod5 2
    calc (a₀ * a₁) * (a₁ * a₂) * (a₂ * a₃) * (a₃ * a₄) * (a₄ * a₀)
        = (a₀ * a₁ * a₂ * a₃ * a₄) ^ 2 := by ring
      _ ≤ ((1 / 5 : ℝ) ^ 5) ^ 2 := hsq
      _ = (1 / 25 : ℝ) ^ 5 := by norm_num
  linarith

private lemma c5_only_mono (k i j : ZMod 5) :
    (i + 1 = j ∨ j + 1 = i) →
    (decide (i ∈ ({k + 2, k + 4} : Finset (ZMod 5))) =
      decide (j ∈ ({k + 2, k + 4} : Finset (ZMod 5)))) →
    (i = k ∧ j = k + 1) ∨ (i = k + 1 ∧ j = k) := by
  decide +revert

private lemma zmod5_ne_add_one (k : ZMod 5) : k ≠ k + 1 := by
  revert k; decide

private lemma sum_zmod5 (g : ZMod 5 → ℝ) :
    (∑ i : ZMod 5, g i) = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Any weighted graph homomorphic to `C₅` has a boolean cut of `monoWeight ≤ 1/25`. -/
lemma exists_bool_cut_le_of_hom_C5 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v : V, w v = 1)
    (f : V → ZMod 5) (hf : ∀ u v, G.Adj u v → f u + 1 = f v ∨ f v + 1 = f u) :
    ∃ c : V → Bool, monoWeight G w c ≤ 1 / 25 := by
  classical
  let a : ZMod 5 → ℝ := fun i => ∑ v ∈ Finset.univ.filter (fun x => f x = i), w v
  have ha_nonneg : ∀ i : ZMod 5, 0 ≤ a i := fun i =>
    Finset.sum_nonneg fun v _ => hw v
  have ha_sum : a 0 + a 1 + a 2 + a 3 + a 4 = 1 := by
    have hfiber : (∑ i : ZMod 5, a i) = ∑ v : V, w v :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) w
    rw [sum_zmod5] at hfiber
    linarith
  have hcut_k : ∀ k : ZMod 5, ∃ c : V → Bool, monoWeight G w c ≤ a k * a (k + 1) := by
    intro k
    let S : Finset (ZMod 5) := {k + 2, k + 4}
    let c : V → Bool := fun v => decide (f v ∈ S)
    refine ⟨c, ?_⟩
    unfold monoWeight
    have hle_sum :
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then w u * w v else 0) ≤
        ∑ u : V, ∑ v : V,
          if (f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k) then w u * w v else 0 := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (c5_only_mono k (f u) (f v) (hf u v h1.1) h1.2)
      · exact mul_nonneg (hw u) (hw v)
      · exact le_rfl
    have hrhs :
        (∑ u : V, ∑ v : V,
          if (f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k) then w u * w v else 0) =
        2 * (a k * a (k + 1)) := by
      have hdisj : ∀ u v : V, ¬ ((f u = k ∧ f v = k + 1) ∧ (f u = k + 1 ∧ f v = k)) := by
        intro u v ⟨⟨huk, _⟩, ⟨huk1, _⟩⟩
        exact zmod5_ne_add_one k (huk.symm.trans huk1)
      have hsplit : ∀ u v : V,
          (if (f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k) then w u * w v else 0) =
          (if f u = k ∧ f v = k + 1 then w u * w v else 0) +
          (if f u = k + 1 ∧ f v = k then w u * w v else 0) := by
        intro u v
        by_cases p1 : f u = k ∧ f v = k + 1
        · have np2 : ¬ (f u = k + 1 ∧ f v = k) := fun p2 => hdisj u v ⟨p1, p2⟩
          rw [if_pos (Or.inl p1), if_pos p1, if_neg np2, add_zero]
        · by_cases p2 : f u = k + 1 ∧ f v = k
          · rw [if_pos (Or.inr p2), if_neg p1, if_pos p2, zero_add]
          · have np12 : ¬ ((f u = k ∧ f v = k + 1) ∨ (f u = k + 1 ∧ f v = k)) := by tauto
            rw [if_neg np12, if_neg p1, if_neg p2, add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hprod : ∀ x y : ZMod 5,
          (∑ u : V, ∑ v : V, if f u = x ∧ f v = y then w u * w v else 0) = a x * a y := by
        intro x y
        have ha_eq : ∀ z : ZMod 5, a z = ∑ u : V, if f u = z then w u else 0 := fun z => by
          simp [a, Finset.sum_filter]
        rw [ha_eq x, ha_eq y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hux : f u = x <;> by_cases hvy : f v = y <;> simp [hux, hvy]
      rw [hprod k (k + 1), hprod (k + 1) k]
      ring
    linarith
  rcases c5_cyclic_prod_le (a 0) (a 1) (a 2) (a 3) (a 4)
      (ha_nonneg 0) (ha_nonneg 1) (ha_nonneg 2) (ha_nonneg 3) (ha_nonneg 4) ha_sum with
    h01 | h12 | h23 | h34 | h40
  · obtain ⟨c, hc⟩ := hcut_k 0
    have hz : (0 : ZMod 5) + 1 = 1 := by decide
    rw [hz] at hc; exact ⟨c, hc.trans h01⟩
  · obtain ⟨c, hc⟩ := hcut_k 1
    have hz : (1 : ZMod 5) + 1 = 2 := by decide
    rw [hz] at hc; exact ⟨c, hc.trans h12⟩
  · obtain ⟨c, hc⟩ := hcut_k 2
    have hz : (2 : ZMod 5) + 1 = 3 := by decide
    rw [hz] at hc; exact ⟨c, hc.trans h23⟩
  · obtain ⟨c, hc⟩ := hcut_k 3
    have hz : (3 : ZMod 5) + 1 = 4 := by decide
    rw [hz] at hc; exact ⟨c, hc.trans h34⟩
  · obtain ⟨c, hc⟩ := hcut_k 4
    have hz : (4 : ZMod 5) + 1 = 0 := by decide
    rw [hz] at hc; exact ⟨c, hc.trans h40⟩

end HomC5

section SimplexToErdos23

open scoped Classical in
/-- Reduction of `Erdos23.erdos_23` to the weighted simplex bound `monoWeight G w c ≤ 1/25`. -/
lemma erdos_23_of_weighted_bound
    (h_weighted : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      ∀ (w : V → ℝ), (∀ v, 0 ≤ w v) → (∑ v : V, w v = 1) →
        ∃ c : V → Bool, monoWeight G w c ≤ 1 / 25) :
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        ∃ (H : SimpleGraph V),
          H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  intro n V _ hcard G hG
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    refine ⟨⊥, bot_le, ?_, ?_⟩
    · refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
      intro u; exact IsEmpty.elim this u
    · simp
  · have hcard_pos : (0 : ℝ) < (5 * n : ℝ) := by positivity
    let w : V → ℝ := fun _ => 1 / (5 * n : ℝ)
    have hw_nonneg : ∀ v : V, 0 ≤ w v := fun _ => by positivity
    have hw_sum : ∑ v : V, w v = 1 := by
      have hcard_R : (Fintype.card V : ℝ) = 5 * (n : ℝ) := by exact_mod_cast hcard
      simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_R]
      field_simp
    obtain ⟨c, hc⟩ := h_weighted V G hG w hw_nonneg hw_sum
    let H : SimpleGraph V := {
      Adj := fun u v => G.Adj u v ∧ c u ≠ c v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩
    }
    have hHG : H ≤ G := fun u v h => h.1
    have hBip : H.IsBipartite := by
      refine ⟨SimpleGraph.Coloring.mk (fun v => if c v then (1 : Fin 2) else 0) ?_⟩
      intro u v ⟨_, hne⟩
      cases hcu : c u <;> cases hcv : c v <;> simp_all
    refine ⟨H, hHG, hBip, ?_⟩
    -- Relate (G.edgeFinset \ H.edgeFinset).card to ordered monochromatic adjacent pairs!
    let S_ord : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2 ∧ c p.1 = c p.2
    have h_card_ord : S_ord.card = 2 * (G.edgeFinset \ H.edgeFinset).card := by
      -- Map each ordered pair (u, v) ∈ S_ord to Sym2.mk p ∈ G.edgeFinset \ H.edgeFinset (2-to-1)
      have h_fiber : ∀ e ∈ G.edgeFinset \ H.edgeFinset,
          (S_ord.filter fun p => s(p.1, p.2) = e).card = 2 := by
        intro e he
        rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
        rcases e with ⟨u, v⟩
        have hadj : G.Adj u v := he.1
        have hnotH : ¬ H.Adj u v := he.2
        have hceq : c u = c v := by
          by_contra hne
          exact hnotH ⟨hadj, hne⟩
        have hne_uv : u ≠ v := G.ne_of_adj hadj
        have hset : S_ord.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨x, y⟩
          simp only [S_ord, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
            · left; exact ⟨rfl, rfl⟩
            · right; exact ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨hadj, hceq⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨hadj.symm, hceq.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair]
        intro h_eq
        exact hne_uv (Prod.mk.inj h_eq).1
      have h_maps : ∀ p ∈ S_ord, s(p.1, p.2) ∈ G.edgeFinset \ H.edgeFinset := by
        intro ⟨u, v⟩ hp
        simp only [S_ord, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset]
        exact ⟨hp.1, fun hH => hH.2 hp.2⟩
      have hsum_fib := Finset.card_eq_sum_card_fiberwise h_maps
      rw [hsum_fib, Finset.sum_congr rfl h_fiber, Finset.sum_const, smul_eq_mul, mul_comm]
    have h_mono_eq : monoWeight G w c = (S_ord.card : ℝ) * (1 / (50 * (n : ℝ) ^ 2)) := by
      unfold monoWeight
      have h_sum2 :
          (∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then w u * w v else 0) =
          ∑ p ∈ S_ord, w p.1 * w p.2 := by
        rw [← Finset.sum_product']
        symm
        exact Finset.sum_filter (fun p : V × V => G.Adj p.1 p.2 ∧ c p.1 = c p.2)
          (fun p => w p.1 * w p.2)
      rw [h_sum2]
      simp only [w, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h_mono_eq, h_card_ord, Nat.cast_mul, Nat.cast_ofNat] at hc
    have h_real : ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 25 * (n : ℝ) ^ 2)
      have hsimp : (2 : ℝ) * ((G.edgeFinset \ H.edgeFinset).card : ℝ) *
          (1 / (50 * (n : ℝ) ^ 2)) * (25 * (n : ℝ) ^ 2) =
          ((G.edgeFinset \ H.edgeFinset).card : ℝ) := by
        field_simp
        ring
      linarith
    have h_nat : (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by exact_mod_cast h_real
    convert h_nat

end SimplexToErdos23

end Erdos23
