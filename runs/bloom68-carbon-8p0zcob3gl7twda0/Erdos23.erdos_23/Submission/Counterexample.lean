import Submission.WeightedCut

/-!
# Minimal Counterexample, KKT Saddle-Point Optimality, Degree Bounds, and Blowup IH

This module develops the extremal counterexample machinery for `Erdos23`:
1. `minMonoWeight G w`: minimum monochromatic cut weight over all boolean cuts, its continuity,
   and 1-vertex flip optimality (`monoDeg_le_half_weightedDeg_of_min`).
2. `weighted_mantel`: weighted Mantel's theorem (`2 e_w ≤ (∑ w)^2 / 2`) for triangle-free graphs.
3. `exists_minimal_counterexample`: vertex-minimal, maximum-violation counterexample `(G, w)`
   on `Fin k` (`k ≥ 1`, `∀ x, 0 < w x`, `∑ x, w x = 1`, `minMonoWeight G w > 1 / 25`, not
   homomorphic to `C₅`, and `< k` vertex inductive bound `≤ 1 / 25`).
4. `exists_kkt_cut_distribution`: interior simplex KKT minimax theorem producing a probability
   distribution `μ` supported on optimal cuts with `∑ c, μ c * monoDeg G w c x = 2 Φ*` for all `x`.
5. `weightedDeg_gt_four_twentyfifths` and `weightedDeg_lt_three_fifths`: automatic degree bounds
   `4 / 25 < weightedDeg G w x < 3 / 5` at every vertex of a minimal counterexample.
6. `blowupGraph G M`, `blowupWeight w M`, `minMonoWeight_blowup`, and
   `exists_cut_le_of_fiber_omitted`: uniform `M`-blowups preserve `minMonoWeight` and satisfy the
   Zero-Zone `1 / 25` induction hypothesis on any subset omitting at least one full fiber.
-/

open SimpleGraph BigOperators

namespace Erdos23

section MinMonoWeight

open scoped Classical in
/-- Minimum monochromatic edge weight over all boolean cuts `c : V → Bool`. -/
noncomputable def minMonoWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  (Finset.univ : Finset (V → Bool)).inf' ⟨fun _ => false, Finset.mem_univ _⟩ (monoWeight G w)

lemma minMonoWeight_le_monoWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (c : V → Bool) :
    minMonoWeight G w ≤ monoWeight G w c := by
  classical
  exact Finset.inf'_le (monoWeight G w) (Finset.mem_univ c)

lemma le_minMonoWeight_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (a : ℝ) :
    a ≤ minMonoWeight G w ↔ ∀ c : V → Bool, a ≤ monoWeight G w c := by
  classical
  refine ⟨fun h c => h.trans (minMonoWeight_le_monoWeight G w c), fun h => ?_⟩
  unfold minMonoWeight
  exact Finset.le_inf' _ _ fun c _ => h c

lemma exists_bool_cut_eq_minMonoWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    ∃ c : V → Bool, monoWeight G w c = minMonoWeight G w := by
  classical
  unfold minMonoWeight
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf'
    (⟨fun _ => false, Finset.mem_univ _⟩ : (Finset.univ : Finset (V → Bool)).Nonempty)
    (monoWeight G w)
  exact ⟨c, hc.symm⟩

lemma minMonoWeight_le_quadCut {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w z : V → ℝ) (hz : ∀ v, -1 ≤ z v ∧ z v ≤ 1) :
    minMonoWeight G w ≤ quadCut G w z := by
  obtain ⟨c, hc⟩ := exists_bool_cut_le_quadCut G w z hz
  exact (minMonoWeight_le_monoWeight G w c).trans hc

lemma continuous_monoWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    Continuous (fun w : V → ℝ => monoWeight G w c) := by
  classical
  unfold monoWeight
  refine continuous_const.mul (continuous_finsetSum _ fun u _ =>
    continuous_finsetSum _ fun v _ => ?_)
  by_cases h : G.Adj u v ∧ c u = c v
  · simp only [h]
    exact (continuous_apply u).mul (continuous_apply v)
  · simp only [h]
    exact continuous_const

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.inf' hs (fun i => f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [Finset.inf'_singleton]
    exact hf i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have h_eq : (fun a => (Finset.cons i t hit).inf' (Finset.cons_nonempty hit) (fun j => f j a)) =
        (f i) ⊓ (fun a => t.inf' hne (fun j => f j a)) := by
      ext a
      exact Finset.inf'_cons hne (fun j => f j a)
    rw [h_eq]
    exact (hf i (Finset.mem_cons_self i t)).inf'
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

lemma continuous_minMonoWeight {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Continuous (minMonoWeight G) := by
  classical
  unfold minMonoWeight
  exact continuous_finset_inf' _ fun c _ => continuous_monoWeight G c

end MinMonoWeight

section DegreesAndMantel

open scoped Classical in
/-- Weighted degree `∑_{y ~ x} w y` of vertex `x`. -/
noncomputable def weightedDeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (x : V) : ℝ :=
  ∑ y : V, if G.Adj x y then w y else 0

open scoped Classical in
/-- Weighted monochromatic degree `∑_{y ~ x, c x = c y} w y` of vertex `x` in cut `c`. -/
noncomputable def monoDeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (c : V → Bool) (x : V) : ℝ :=
  ∑ y : V, if G.Adj x y ∧ c x = c y then w y else 0

lemma sum_mul_monoDeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (c : V → Bool) :
    (∑ x : V, w x * monoDeg G w c x) = 2 * monoWeight G w c := by
  classical
  unfold monoDeg monoWeight
  have h : (∑ x : V, w x * ∑ y : V, if G.Adj x y ∧ c x = c y then w y else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y ∧ c x = c y then w x * w y else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [h]
  ring

lemma monoWeight_bilinear_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w d : V → ℝ) (c : V → Bool) (t : ℝ) :
    monoWeight G (fun x => w x + t * d x) c =
      monoWeight G w c + t * (∑ x : V, d x * monoDeg G w c x) + t ^ 2 * monoWeight G d c := by
  classical
  unfold monoWeight monoDeg
  have h1 :
      (∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then (w u + t * d u) * (w v + t * d v) else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then w u * w v else 0) +
      t * (∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then d u * w v else 0) +
      t * (∑ v : V, ∑ u : V, if G.Adj v u ∧ c v = c u then d v * w u else 0) +
      t ^ 2 * (∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then d u * d v else 0) := by
    have hswap :
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then w u * d v else 0) =
        ∑ v : V, ∑ u : V, if G.Adj v u ∧ c v = c u then d v * w u else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      have hiff : (G.Adj u v ∧ c u = c v) ↔ (G.Adj v u ∧ c v = c u) :=
        ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      by_cases hp : G.Adj u v ∧ c u = c v
      · rw [if_pos hp, if_pos (hiff.mp hp)]; ring
      · rw [if_neg hp, if_neg (mt hiff.mpr hp)]
    calc (∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then (w u + t * d u) * (w v + t * d v) else 0)
        = (∑ u : V, ∑ v : V,
            ((if G.Adj u v ∧ c u = c v then w u * w v else 0) +
             (t * (if G.Adj u v ∧ c u = c v then d u * w v else 0) +
              (t * (if G.Adj u v ∧ c u = c v then w u * d v else 0) +
               t ^ 2 * (if G.Adj u v ∧ c u = c v then d u * d v else 0))))) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hswap]
          ring
  have h2 :
      (∑ x : V, d x * ∑ y : V, if G.Adj x y ∧ c x = c y then w y else 0) =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then d u * w v else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [h1, h2]
  ring

/-- 1-vertex flip optimality: if `c` minimizes `monoWeight G w` and `0 < w x`, then
`monoDeg G w c x ≤ (1 / 2) * weightedDeg G w x`. -/
lemma monoDeg_le_half_weightedDeg_of_min {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (c : V → Bool) (hmin : monoWeight G w c = minMonoWeight G w)
    (x : V) (hwx : 0 < w x) :
    monoDeg G w c x ≤ (1 / 2 : ℝ) * weightedDeg G w x := by
  classical
  let c' : V → Bool := Function.update c x (!c x)
  have hle : monoWeight G w c ≤ monoWeight G w c' := by
    rw [hmin]
    exact minMonoWeight_le_monoWeight G w c'
  have hdiff : monoWeight G w c' - monoWeight G w c =
      w x * (weightedDeg G w x - 2 * monoDeg G w c x) := by
    unfold monoWeight weightedDeg monoDeg
    have hterm : ∀ u v : V,
        (if G.Adj u v ∧ c' u = c' v then w u * w v else 0) -
        (if G.Adj u v ∧ c u = c v then w u * w v else 0) =
        (if u = x then (if G.Adj x v then w x * w v else 0) -
            2 * (if G.Adj x v ∧ c x = c v then w x * w v else 0) else 0) +
        (if v = x then (if G.Adj x u then w x * w u else 0) -
            2 * (if G.Adj x u ∧ c x = c u then w x * w u else 0) else 0) := by
      intro u v
      by_cases hadj : G.Adj u v
      · have hne : u ≠ v := G.ne_of_adj hadj
        by_cases hu : u = x
        · subst hu
          have hv : v ≠ u := hne.symm
          have hc'u : c' u = !c u := Function.update_self u (!c u) c
          have hc'v : c' v = c v := Function.update_of_ne hv (!c u) c
          simp only [hadj, hc'u, hc'v, hv, ↓reduceIte, true_and]
          cases c u <;> cases c v <;> simp <;> ring
        · by_cases hv : v = x
          · subst hv
            have hc'v : c' v = !c v := Function.update_self v (!c v) c
            have hc'u : c' u = c u := Function.update_of_ne hu (!c v) c
            simp only [hadj, hadj.symm, hc'u, hc'v, hu, ↓reduceIte, true_and]
            cases c u <;> cases c v <;> simp <;> ring
          · have hc'u : c' u = c u := Function.update_of_ne hu (!c x) c
            have hc'v : c' v = c v := Function.update_of_ne hv (!c x) c
            simp [hadj, hc'u, hc'v, hu, hv]
      · by_cases hu : u = x <;> by_cases hv : v = x
        · subst hu; subst hv; simp
        · subst hu; simp [hadj, hv]
        · subst hv
          have hadj_sym : ¬ G.Adj v u := fun h => hadj h.symm
          simp [hadj, hadj_sym, hu]
        · simp [hadj, hu, hv]
    calc (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, if G.Adj u v ∧ c' u = c' v then w u * w v else 0) -
          (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, if G.Adj u v ∧ c u = c v then w u * w v else 0)
        = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
            ((if G.Adj u v ∧ c' u = c' v then w u * w v else 0) -
             (if G.Adj u v ∧ c u = c v then w u * w v else 0)) := by
          simp_rw [Finset.sum_sub_distrib]; ring
      _ = (1 / 2 : ℝ) * (
            (∑ u : V, ∑ v : V, if u = x then (if G.Adj x v then w x * w v else 0) -
                2 * (if G.Adj x v ∧ c x = c v then w x * w v else 0) else 0) +
            (∑ u : V, ∑ v : V, if v = x then (if G.Adj x u then w x * w u else 0) -
                2 * (if G.Adj x u ∧ c x = c u then w x * w u else 0) else 0)) := by
          simp_rw [hterm, Finset.sum_add_distrib]
      _ = w x * ((∑ y : V, if G.Adj x y then w y else 0) -
            2 * (∑ y : V, if G.Adj x y ∧ c x = c y then w y else 0)) := by
          have hs1 : (∑ u : V, ∑ v : V, if u = x then (if G.Adj x v then w x * w v else 0) -
                2 * (if G.Adj x v ∧ c x = c v then w x * w v else 0) else 0) =
              w x * ((∑ y : V, if G.Adj x y then w y else 0) -
                2 * (∑ y : V, if G.Adj x y ∧ c x = c y then w y else 0)) := by
            have h_in : ∀ u : V,
                (∑ v : V, if u = x then (if G.Adj x v then w x * w v else 0) -
                    2 * (if G.Adj x v ∧ c x = c v then w x * w v else 0) else 0) =
                if u = x then ∑ v : V, ((if G.Adj x v then w x * w v else 0) -
                    2 * (if G.Adj x v ∧ c x = c v then w x * w v else 0)) else 0 := by
              intro u; by_cases hu : u = x <;> simp [hu]
            have hw1 : (∑ v : V, if G.Adj x v then w x * w v else 0) =
                w x * ∑ v : V, if G.Adj x v then w v else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> ring
            have hw2 : (∑ v : V, if G.Adj x v ∧ c x = c v then w x * w v else 0) =
                w x * ∑ v : V, if G.Adj x v ∧ c x = c v then w v else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> ring
            simp_rw [h_in]
            rw [Finset.sum_ite_eq' Finset.univ x]
            simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib,
              ← Finset.mul_sum, hw1, hw2]
            ring
          have hs2 : (∑ u : V, ∑ v : V, if v = x then (if G.Adj x u then w x * w u else 0) -
                2 * (if G.Adj x u ∧ c x = c u then w x * w u else 0) else 0) =
              w x * ((∑ y : V, if G.Adj x y then w y else 0) -
                2 * (∑ y : V, if G.Adj x y ∧ c x = c y then w y else 0)) := by
            rw [Finset.sum_comm]
            exact hs1
          rw [hs1, hs2]; ring
  nlinarith

open scoped Classical in
/-- Weighted Mantel's theorem for triangle-free graphs:
`∑ u, ∑ v, (if G.Adj u v then w u * w v else 0) ≤ (∑ v, w v) ^ 2 / 2`. -/
lemma weighted_mantel {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0) ≤ (∑ v : V, w v) ^ 2 / 2 := by
  classical
  set s := ∑ v : V, w v
  set S := ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun v _ => hw v
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact mul_nonneg (hw u) (hw v)
    · exact le_rfl
  by_cases hs0 : s = 0
  · have hw0 : ∀ v : V, w v = 0 := fun v =>
      le_antisymm ((Finset.single_le_sum (fun x _ => hw x) (Finset.mem_univ v)).trans hs0.le) (hw v)
    have hS0 : S = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      simp [hw0 u]
    rw [hS0, hs0]; norm_num
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
    -- Edge degree-sum bound: if u ~ v, N(u) ∩ N(v) = ∅ so weightedDeg u + weightedDeg v ≤ s!
    have hedge_deg : ∀ u v : V, G.Adj u v → weightedDeg G w u + weightedDeg G w v ≤ s := by
      intro u v huv
      unfold weightedDeg
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases huz : G.Adj u z
      · have hvz : ¬ G.Adj v z := fun hvz => no_triangle_of_cliqueFree_three hG huv huz hvz
        simp [huz, hvz]
      · by_cases hvz : G.Adj v z
        · simp [huz, hvz]
        · simp [huz, hvz, hw z]
    have hsum_d : (∑ u : V, w u * weightedDeg G w u) = S := by
      unfold S weightedDeg
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hsum_d2_le : 2 * (∑ u : V, w u * (weightedDeg G w u) ^ 2) ≤ s * S := by
      have h_id : 2 * (∑ u : V, w u * (weightedDeg G w u) ^ 2) =
          ∑ u : V, ∑ v : V, if G.Adj u v then
            w u * w v * (weightedDeg G w u + weightedDeg G w v) else 0 := by
        have h_u : (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * weightedDeg G w u else 0) =
            ∑ u : V, w u * (weightedDeg G w u) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have : (∑ v : V, if G.Adj u v then w u * w v * weightedDeg G w u else 0) =
              w u * weightedDeg G w u * ∑ v : V, if G.Adj u v then w v else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> ring
          rw [this]; unfold weightedDeg; ring
        have h_v : (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * weightedDeg G w v else 0) =
            ∑ v : V, w v * (weightedDeg G w v) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          have : (∑ u : V, if G.Adj u v then w u * w v * weightedDeg G w v else 0) =
              w v * weightedDeg G w v * ∑ u : V, if G.Adj v u then w u else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hadj : G.Adj u v
            · simp [hadj, hadj.symm]; ring
            · have : ¬ G.Adj v u := fun h => hadj h.symm
              simp [hadj, this]
          rw [this]; unfold weightedDeg; ring
        have h_split : (∑ u : V, ∑ v : V, if G.Adj u v then
              w u * w v * (weightedDeg G w u + weightedDeg G w v) else 0) =
            (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * weightedDeg G w u else 0) +
            (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * weightedDeg G w v else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
        rw [h_split, h_u, h_v]; ring
      rw [h_id]
      calc (∑ u : V, ∑ v : V, if G.Adj u v then
              w u * w v * (weightedDeg G w u + weightedDeg G w v) else 0)
          ≤ ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * s else 0 := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            split_ifs with hadj
            · exact mul_le_mul_of_nonneg_left (hedge_deg u v hadj) (mul_nonneg (hw u) (hw v))
            · exact le_rfl
        _ = s * S := by
            unfold S
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> ring
    -- Cauchy-Schwarz via nonnegativity of ∑ u, w u * (weightedDeg u - S / s)^2!
    have hcs : S ^ 2 ≤ s * ∑ u : V, w u * (weightedDeg G w u) ^ 2 := by
      have hnonneg : 0 ≤ ∑ u : V, w u * (s * weightedDeg G w u - S) ^ 2 :=
        Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (sq_nonneg _)
      have hexpand : (∑ u : V, w u * (s * weightedDeg G w u - S) ^ 2) =
          s ^ 2 * (∑ u : V, w u * (weightedDeg G w u) ^ 2) -
          2 * s * S * (∑ u : V, w u * weightedDeg G w u) + S ^ 2 * s := by
        calc (∑ u : V, w u * (s * weightedDeg G w u - S) ^ 2)
            = ∑ u : V, ((s ^ 2 * (w u * (weightedDeg G w u) ^ 2) -
                2 * s * S * (w u * weightedDeg G w u)) + S ^ 2 * w u) := by
              refine Finset.sum_congr rfl fun u _ => by ring
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsum_d] at hexpand
      have hmul_s : 0 ≤ s * (s * (∑ u : V, w u * (weightedDeg G w u) ^ 2) - S ^ 2) := by
        linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul_s hs_pos)
    change S ≤ s ^ 2 / 2
    nlinarith

end DegreesAndMantel

section MinimalCounterexampleAndKKT

/-- Saddle-point KKT theorem on the open simplex: if `w` maximizes `minMonoWeight G` over
`stdSimplex ℝ (Fin k)` (`k ≥ 1`) and `∀ x, 0 < w x`, then there exists a probability distribution
`μ` on `(Fin k → Bool)` supported on optimal cuts with constant expected `monoDeg = 2 Φ*`. -/
lemma exists_kkt_cut_distribution {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin k))
    (w : Fin k → ℝ) (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (h_max : ∀ w' : Fin k → ℝ, (∀ x, 0 ≤ w' x) → ∑ x, w' x = 1 →
      minMonoWeight G w' ≤ minMonoWeight G w) :
    ∃ μ : (Fin k → Bool) → ℝ,
      (∀ c, 0 ≤ μ c) ∧
      (∑ c, μ c = 1) ∧
      (∀ c, μ c ≠ 0 → monoWeight G w c = minMonoWeight G w) ∧
      (∀ x : Fin k, ∑ c, μ c * monoDeg G w c x = 2 * minMonoWeight G w) := by
  classical
  set Φ := minMonoWeight G w
  let Opt : Finset (Fin k → Bool) := Finset.univ.filter fun c => monoWeight G w c = Φ
  have hOpt_ne : Opt.Nonempty := by
    obtain ⟨c, hc⟩ := exists_bool_cut_eq_minMonoWeight G w
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  let g : (Fin k → Bool) → (Fin k → ℝ) := fun c x => monoDeg G w c x
  -- Step 1: For every zero-sum direction d, some c ∈ Opt satisfies ∑ x, d x * g c x ≤ 0!
  have h_dir : ∀ d : Fin k → ℝ, ∑ x, d x = 0 → ∃ c ∈ Opt, ∑ x, d x * g c x ≤ 0 := by
    intro d hd_sum
    by_contra! hpos_all
    -- Build positive step t > 0 small enough that w + t•d ≥ 0, non-optimal cuts stay > Φ,
    -- and t * |monoWeight G d c| < (1/2) * ∑ x, d x * g c x for all c ∈ Opt!
    have h_fin_pos : 0 < Opt.inf' hOpt_ne (fun c => ∑ x, d x * g c x) :=
      (Finset.lt_inf'_iff hOpt_ne).mpr fun c hc => hpos_all c hc
    set ε := Opt.inf' hOpt_ne (fun c => ∑ x, d x * g c x)
    have h_wmin : 0 < (Finset.univ : Finset (Fin k)).inf'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ w :=
      (Finset.lt_inf'_iff _).mpr fun x _ => hw_pos x
    set wmin := (Finset.univ : Finset (Fin k)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ w
    set D := 1 + ∑ x : Fin k, |d x|
    have hD_pos : 0 < D := by positivity
    set Mquad := 1 + (Finset.univ : Finset (Fin k → Bool)).sup'
        ⟨fun _ => false, Finset.mem_univ _⟩ (fun c => |monoWeight G d c|)
    have hMq_pos : 0 < Mquad := by
      have : 0 ≤ (Finset.univ : Finset (Fin k → Bool)).sup'
          ⟨fun _ => false, Finset.mem_univ _⟩ (fun c => |monoWeight G d c|) :=
        (abs_nonneg _).trans (Finset.le_sup' (fun c => |monoWeight G d c|)
          (Finset.mem_univ (fun _ => false)))
      linarith
    let NonOpt : Finset (Fin k → Bool) := Finset.univ.filter fun c => monoWeight G w c ≠ Φ
    set gap := if hne : NonOpt.Nonempty then
        NonOpt.inf' hne (fun c => monoWeight G w c - Φ) else 1
    have hgap_pos : 0 < gap := by
      dsimp only [gap]
      split_ifs with hne
      · refine (Finset.lt_inf'_iff hne).mpr fun c hc => ?_
        have hne_c := (Finset.mem_filter.mp hc).2
        have hle_c := minMonoWeight_le_monoWeight G w c
        exact sub_pos.mpr (lt_of_le_of_ne hle_c (Ne.symm hne_c))
      · norm_num
    set Lip := 1 + (Finset.univ : Finset (Fin k → Bool)).sup'
        ⟨fun _ => false, Finset.mem_univ _⟩ (fun c => |∑ x, d x * g c x|)
    have hLip_pos : 0 < Lip := by
      have : 0 ≤ (Finset.univ : Finset (Fin k → Bool)).sup'
          ⟨fun _ => false, Finset.mem_univ _⟩ (fun c => |∑ x, d x * g c x|) :=
        (abs_nonneg _).trans (Finset.le_sup' (fun c => |∑ x, d x * g c x|)
          (Finset.mem_univ (fun _ => false)))
      linarith
    set t := min (wmin / (2 * D)) (min (ε / (2 * Mquad)) (min (gap / (4 * Lip))
        (Real.sqrt (gap / (4 * Mquad)))))
    have ht_pos : 0 < t := by
      refine lt_min (div_pos h_wmin (by positivity))
        (lt_min (div_pos h_fin_pos (by positivity))
          (lt_min (div_pos hgap_pos (by positivity))
            (Real.sqrt_pos.mpr (div_pos hgap_pos (by positivity)))))
    have ht1 : t ≤ wmin / (2 * D) := min_le_left _ _
    have ht2 : t ≤ ε / (2 * Mquad) := (min_le_right _ _).trans (min_le_left _ _)
    have ht3 : t ≤ gap / (4 * Lip) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht4 : t ≤ Real.sqrt (gap / (4 * Mquad)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let w' : Fin k → ℝ := fun x => w x + t * d x
    have hw'_nonneg : ∀ x, 0 ≤ w' x := by
      intro x
      have hwx : wmin ≤ w x := Finset.inf'_le w (Finset.mem_univ x)
      have hdx : |d x| ≤ D := by
        have : |d x| ≤ ∑ y : Fin k, |d y| :=
          Finset.single_le_sum (fun y _ => abs_nonneg (d y)) (Finset.mem_univ x)
        linarith
      have htd : t * |d x| ≤ wmin / 2 := by
        have h1 : t * D ≤ wmin / 2 := by
          have := mul_le_mul_of_nonneg_right ht1 hD_pos.le
          calc t * D ≤ (wmin / (2 * D)) * D := this
            _ = wmin / 2 := by field_simp
        nlinarith [ht_pos]
      have hneg := neg_abs_le (d x)
      dsimp only [w']
      nlinarith
    have hw'_sum : ∑ x, w' x = 1 := by
      dsimp only [w']
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hd_sum, mul_zero, add_zero]
    have h_gt_all : ∀ c : Fin k → Bool, Φ < monoWeight G w' c := by
      intro c
      rw [monoWeight_bilinear_add G w d c t]
      have hMc : |monoWeight G d c| ≤ Mquad := by
        have := Finset.le_sup' (fun c' => |monoWeight G d c'|) (Finset.mem_univ c)
        linarith
      by_cases hc : c ∈ Opt
      · have hc_eq : monoWeight G w c = Φ := (Finset.mem_filter.mp hc).2
        have hε_le : ε ≤ ∑ x, d x * g c x := Finset.inf'_le _ hc
        have htM : t * Mquad ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_right ht2 hMq_pos.le
          calc t * Mquad ≤ (ε / (2 * Mquad)) * Mquad := this
            _ = ε / 2 := by field_simp
        have hquad : -(t * (ε / 2)) ≤ t ^ 2 * monoWeight G d c := by
          have hneg := neg_abs_le (monoWeight G d c)
          nlinarith [ht_pos]
        dsimp only [g] at hε_le
        nlinarith [ht_pos]
      · have hc_non : c ∈ NonOpt := by
          simp only [Opt, NonOpt, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact hc
        have hne_non : NonOpt.Nonempty := ⟨c, hc_non⟩
        have hgap_le : gap ≤ monoWeight G w c - Φ := by
          dsimp only [gap]
          rw [dif_pos hne_non]
          exact Finset.inf'_le _ hc_non
        have hLip_c : |∑ x, d x * g c x| ≤ Lip := by
          have := Finset.le_sup' (fun c' => |∑ x, d x * g c' x|) (Finset.mem_univ c)
          linarith
        have hlin_bd : -(gap / 4) ≤ t * (∑ x, d x * g c x) := by
          have h1 : t * Lip ≤ gap / 4 := by
            have := mul_le_mul_of_nonneg_right ht3 hLip_pos.le
            calc t * Lip ≤ (gap / (4 * Lip)) * Lip := this
              _ = gap / 4 := by field_simp
          have hneg := neg_abs_le (∑ x, d x * g c x)
          dsimp only [g] at hneg hLip_c
          nlinarith [ht_pos]
        have hquad_bd : -(gap / 4) ≤ t ^ 2 * monoWeight G d c := by
          have hsq : t ^ 2 ≤ gap / (4 * Mquad) := by
            have := pow_le_pow_left₀ ht_pos.le ht4 2
            rwa [Real.sq_sqrt (div_nonneg hgap_pos.le (by positivity))] at this
          have h1 : t ^ 2 * Mquad ≤ gap / 4 := by
            have := mul_le_mul_of_nonneg_right hsq hMq_pos.le
            calc t ^ 2 * Mquad ≤ (gap / (4 * Mquad)) * Mquad := this
              _ = gap / 4 := by field_simp
          have hneg := neg_abs_le (monoWeight G d c)
          nlinarith [sq_nonneg t]
        linarith
    obtain ⟨c_min, hc_min⟩ := exists_bool_cut_eq_minMonoWeight G w'
    have h1 := h_gt_all c_min
    have h2 := h_max w' hw'_nonneg hw'_sum
    linarith
  -- Step 2: Apply geometric Hahn-Banach to show convexHull ℝ (g '' Opt) meets the constant line!
  let ConstSet : Set (Fin k → ℝ) := {u | ∀ x y : Fin k, u x = u y}
  have hConst_conv : Convex ℝ ConstSet := by
    intro u hu v hv a b _ _ _ x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu x y, hv x y]
  have hConst_closed : IsClosed ConstSet := by
    have hConst_eq : ConstSet = ⋂ x : Fin k, ⋂ y : Fin k, {u : Fin k → ℝ | u x = u y} := by
      ext u; simp [ConstSet]
    rw [hConst_eq]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply x) (continuous_apply y)
  let ImgSet : Set (Fin k → ℝ) := g '' (Opt : Set (Fin k → Bool))
  have hImg_conv : Convex ℝ (convexHull ℝ ImgSet) := convex_convexHull ℝ ImgSet
  have hImg_comp : IsCompact (convexHull ℝ ImgSet) :=
    (Opt.finite_toSet.image g).isCompact_convexHull ℝ
  have h_not_disj : ¬ Disjoint ConstSet (convexHull ℝ ImgSet) := by
    intro hdisj
    obtain ⟨L, u0, v0, hL_const, hu0v0, hL_img⟩ :=
      geometric_hahn_banach_closed_compact hConst_conv hConst_closed hImg_conv hImg_comp hdisj
    -- Since ConstSet is a submodule (0 ∈ ConstSet and ℝ-invariant), L vanishes on ConstSet!
    have h0_mem : (0 : Fin k → ℝ) ∈ ConstSet := fun _ _ => rfl
    have hu0_pos : 0 < u0 := by simpa using hL_const 0 h0_mem
    let ones : Fin k → ℝ := fun _ => 1
    have hones_mem : ones ∈ ConstSet := fun _ _ => rfl
    have hL_ones_zero : L ones = 0 := by
      by_contra hne
      let r := u0 / L ones
      have hr_mem : r • ones ∈ ConstSet := fun x y => by simp [ones]
      have hbad := hL_const (r • ones) hr_mem
      rw [L.map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hbad
      exact lt_irrefl u0 hbad
    -- Express L(v) = ∑ x, d x * v x via standard basis e_x!
    let d : Fin k → ℝ := fun x => L (Pi.single x 1)
    have hd_sum : ∑ x : Fin k, d x = 0 := by
      have hones_eq : ones = ∑ x : Fin k, Pi.single x (1 : ℝ) := by
        ext y; simp [ones, Pi.single_apply]
      have hsum_L : (∑ x : Fin k, L (Pi.single x 1)) = L ones := by
        rw [hones_eq, map_sum]
      simp only [d, hsum_L, hL_ones_zero]
    obtain ⟨c, hcOpt, h_le⟩ := h_dir d hd_sum
    have hgc_mem : g c ∈ convexHull ℝ ImgSet :=
      subset_convexHull ℝ ImgSet ⟨c, hcOpt, rfl⟩
    have hv0_lt := hL_img (g c) hgc_mem
    have hL_gc : L (g c) = ∑ x : Fin k, d x * g c x := by
      have hgc_eq : g c = ∑ x : Fin k, (g c x) • Pi.single x (1 : ℝ) := by
        ext y; simp [Pi.single_apply]
      conv_lhs => rw [hgc_eq]
      rw [map_sum]
      simp only [L.map_smul, smul_eq_mul, d]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  rw [Set.not_disjoint_iff] at h_not_disj
  obtain ⟨u_star, hu_const, hu_hull⟩ := h_not_disj
  rw [mem_convexHull_iff_exists_fintype] at hu_hull
  obtain ⟨ι, _, α, z, hα_nonneg, hα_sum, hz_mem, hz_eq⟩ := hu_hull
  -- Pull convex weights α : ι → ℝ back along a chosen preimage i ↦ c_i ∈ Opt!
  choose c_of hc_of_opt hc_of_eq using fun i : ι => hz_mem i
  let μ : (Fin k → Bool) → ℝ := fun c => ∑ i ∈ Finset.univ.filter (fun j => c_of j = c), α i
  have hμ_nonneg : ∀ c, 0 ≤ μ c := fun c => Finset.sum_nonneg fun i _ => hα_nonneg i
  have hμ_sum : ∑ c, μ c = 1 := by
    have hfib : (∑ c : Fin k → Bool, μ c) = ∑ i : ι, α i :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) α
    linarith
  have hμ_supp : ∀ c, μ c ≠ 0 → monoWeight G w c = Φ := by
    intro c hne
    have hex : ∃ i ∈ Finset.univ.filter (fun j => c_of j = c), α i ≠ 0 := by
      by_contra! hall
      exact hne (Finset.sum_eq_zero hall)
    obtain ⟨i, hi_mem, _⟩ := hex
    have hi_eq : c_of i = c := (Finset.mem_filter.mp hi_mem).2
    rw [← hi_eq]
    exact (Finset.mem_filter.mp (hc_of_opt i)).2
  have hμ_deg_eq_ustar : ∀ x : Fin k, (∑ c, μ c * monoDeg G w c x) = u_star x := by
    intro x
    have hu_x : u_star x = ∑ i : ι, α i * monoDeg G w (c_of i) x := by
      have hx := congr_fun hz_eq x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
      rw [← hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hc_of_eq i]
    rw [hu_x]
    dsimp only [μ]
    simp_rw [Finset.sum_mul]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := c_of) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (fun i => α i * monoDeg G w (c_of i) x)
    rw [← hfib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  -- Evaluate the constant value u_star x₀ by averaging against w!
  let x₀ : Fin k := ⟨0, by omega⟩
  have hustar_val : u_star x₀ = 2 * Φ := by
    have h1 : (∑ x : Fin k, w x * u_star x) = u_star x₀ := by
      have : (∑ x : Fin k, w x * u_star x) = (∑ x : Fin k, w x) * u_star x₀ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [hu_const x x₀]
      rw [this, hw_sum, one_mul]
    have h2 : (∑ x : Fin k, w x * u_star x) = 2 * Φ := by
      simp_rw [← hμ_deg_eq_ustar, Finset.mul_sum]
      have hcomm : (∑ x : Fin k, ∑ c : Fin k → Bool, w x * (μ c * monoDeg G w c x)) =
          ∑ c : Fin k → Bool, μ c * ∑ x : Fin k, w x * monoDeg G w c x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hcomm]
      have hterm : ∀ c : Fin k → Bool,
          μ c * (∑ x : Fin k, w x * monoDeg G w c x) = μ c * (2 * Φ) := by
        intro c
        rw [sum_mul_monoDeg]
        by_cases hμc : μ c = 0
        · simp [hμc]
        · rw [hμ_supp c hμc]
      simp_rw [hterm, ← Finset.sum_mul, hμ_sum, one_mul]
    linarith
  refine ⟨μ, hμ_nonneg, hμ_sum, hμ_supp, fun x => ?_⟩
  rw [hμ_deg_eq_ustar x, hu_const x x₀, hustar_val]

/-- Existence of a minimal-vertex, maximum-violation counterexample on `Fin k` if the weighted
`1 / 25` conjecture fails. -/
lemma exists_minimal_counterexample
    (h_not : ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      ∀ (w : V → ℝ), (∀ v, 0 ≤ w v) → (∑ v : V, w v = 1) →
        ∃ c : V → Bool, monoWeight G w c ≤ 1 / 25) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (G : SimpleGraph (Fin k)) (_ : G.CliqueFree 3)
      (w : Fin k → ℝ),
      (∀ x, 0 < w x) ∧
      (∑ x, w x = 1) ∧
      (1 / 25 < minMonoWeight G w) ∧
      (∀ w' : Fin k → ℝ, (∀ x, 0 ≤ w' x) → ∑ x, w' x = 1 →
        minMonoWeight G w' ≤ minMonoWeight G w) ∧
      (∀ (U : Type) [Fintype U], Fintype.card U < k →
        ∀ (H : SimpleGraph U), H.CliqueFree 3 →
          ∀ (w' : U → ℝ), (∀ u, 0 ≤ w' u) → (∑ u : U, w' u = 1) →
            ∃ c : U → Bool, monoWeight H w' c ≤ 1 / 25) ∧
      (¬ ∃ f : Fin k → ZMod 5, ∀ u v, G.Adj u v → f u + 1 = f v ∨ f v + 1 = f u) := by
  classical
  -- Transport any counterexample on V : Type to Fin (Fintype.card V)!
  let BadCard : ℕ → Prop := fun m =>
    ∃ (G : SimpleGraph (Fin m)), G.CliqueFree 3 ∧
      ∃ (w : Fin m → ℝ), (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧ 1 / 25 < minMonoWeight G w
  have hex_bad : ∃ m : ℕ, BadCard m := by
    push Not at h_not
    obtain ⟨V, _, G₀, hG₀, w₀, hw₀_nn, hw₀_sum, hcut₀⟩ := h_not
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G₁ : SimpleGraph (Fin (Fintype.card V)) := G₀.comap e.symm
    have hG₁ : G₁.CliqueFree 3 := by
      intro s ⟨hs_cl, hs_card⟩
      refine hG₀ (s.map e.symm.toEmbedding) ⟨?_, by simp [hs_card]⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
      obtain ⟨ix, hix, rfl⟩ := hx
      obtain ⟨iy, hiy, rfl⟩ := hy
      have hne : ix ≠ iy := fun h => hxy (congr_arg e.symm h)
      exact hs_cl hix hiy hne
    let w₁ : Fin (Fintype.card V) → ℝ := fun i => w₀ (e.symm i)
    have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i => hw₀_nn (e.symm i)
    have hw₁_sum : ∑ i, w₁ i = 1 := by
      change (∑ i, w₀ (e.symm i)) = 1
      rw [Equiv.sum_comp e.symm w₀, hw₀_sum]
    have hmin₁ : 1 / 25 < minMonoWeight G₁ w₁ := by
      obtain ⟨c₁, hc₁⟩ := exists_bool_cut_eq_minMonoWeight G₁ w₁
      rw [← hc₁]
      have h_eq : monoWeight G₁ w₁ c₁ = monoWeight G₀ w₀ (fun v => c₁ (e v)) := by
        unfold monoWeight
        congr 1
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [G₁, w₁]
      rw [h_eq]
      exact hcut₀ (fun v => c₁ (e v))
    exact ⟨Fintype.card V, G₁, hG₁, w₁, hw₁_nn, hw₁_sum, hmin₁⟩
  let k := Nat.find hex_bad
  obtain ⟨G, hG, w₀, hw₀_nn, hw₀_sum, hw₀_gt⟩ := Nat.find_spec hex_bad
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have hempty : IsEmpty (Fin k) := by rw [hk_eq]; infer_instance
    have : (∑ x : Fin k, w₀ x) = 0 := by simp
    linarith
  have h_min_card : ∀ (U : Type) [Fintype U], Fintype.card U < k →
      ∀ (H : SimpleGraph U), H.CliqueFree 3 →
        ∀ (w' : U → ℝ), (∀ u, 0 ≤ w' u) → (∑ u : U, w' u = 1) →
          ∃ c : U → Bool, monoWeight H w' c ≤ 1 / 25 := by
    intro U _ hlt H hH w' hw'_nn hw'_sum
    by_contra! hbad_U
    let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
    let H₁ : SimpleGraph (Fin (Fintype.card U)) := H.comap e.symm
    have hH₁ : H₁.CliqueFree 3 := by
      intro s ⟨hs_cl, hs_card⟩
      refine hH (s.map e.symm.toEmbedding) ⟨?_, by simp [hs_card]⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
      obtain ⟨ix, hix, rfl⟩ := hx
      obtain ⟨iy, hiy, rfl⟩ := hy
      have hne : ix ≠ iy := fun h => hxy (congr_arg e.symm h)
      exact hs_cl hix hiy hne
    let w₁ : Fin (Fintype.card U) → ℝ := fun i => w' (e.symm i)
    have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i => hw'_nn (e.symm i)
    have hw₁_sum : ∑ i, w₁ i = 1 := by
      change (∑ i, w' (e.symm i)) = 1
      rw [Equiv.sum_comp e.symm w', hw'_sum]
    have hgt : 1 / 25 < minMonoWeight H₁ w₁ := by
      obtain ⟨c₁, hc₁⟩ := exists_bool_cut_eq_minMonoWeight H₁ w₁
      rw [← hc₁]
      have h_eq : monoWeight H₁ w₁ c₁ = monoWeight H w' (fun u => c₁ (e u)) := by
        unfold monoWeight
        congr 1
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [H₁, w₁]
      rw [h_eq]
      exact hbad_U (fun u => c₁ (e u))
    exact Nat.find_min hex_bad hlt ⟨H₁, hH₁, w₁, hw₁_nn, hw₁_sum, hgt⟩
  -- Maximize continuous `minMonoWeight G` over the compact simplex `stdSimplex ℝ (Fin k)`!
  have hS_comp : IsCompact (stdSimplex ℝ (Fin k)) := isCompact_stdSimplex ℝ (Fin k)
  have hS_ne : (stdSimplex ℝ (Fin k)).Nonempty := ⟨w₀, hw₀_nn, hw₀_sum⟩
  obtain ⟨w, ⟨hw_nn, hw_sum⟩, hw_max⟩ :=
    hS_comp.exists_isMaxOn hS_ne (continuous_minMonoWeight G).continuousOn
  have h_max : ∀ w' : Fin k → ℝ, (∀ x, 0 ≤ w' x) → ∑ x, w' x = 1 →
      minMonoWeight G w' ≤ minMonoWeight G w :=
    fun w' h1 h2 => hw_max ⟨h1, h2⟩
  have hPhi : 1 / 25 < minMonoWeight G w :=
    hw₀_gt.trans_le (h_max w₀ hw₀_nn hw₀_sum)
  -- Strict positivity ∀ x, 0 < w x by vertex-minimality of k!
  have hw_pos : ∀ x : Fin k, 0 < w x := by
    intro x₀
    refine lt_of_le_of_ne (hw_nn x₀) fun hx0 => ?_
    let U := {x : Fin k // x ≠ x₀}
    have hcard_U : Fintype.card U < k := by
      have hk0 : 0 < k := by omega
      simp [U, Fintype.card_subtype_compl, hk0]
    let H : SimpleGraph U := G.induce {x : Fin k | x ≠ x₀}
    have hH : H.CliqueFree 3 := by
      intro s ⟨hs_cl, hs_card⟩
      refine hG (s.map (Function.Embedding.subtype _)) ⟨?_, by simp [hs_card]⟩
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at ha hb
      obtain ⟨ua, hua, rfl⟩ := ha
      obtain ⟨ub, hub, rfl⟩ := hb
      exact hs_cl hua hub (Subtype.coe_ne_coe.mp hab)
    let wU : U → ℝ := fun u => w u.1
    have hwU_nn : ∀ u : U, 0 ≤ wU u := fun u => hw_nn u.1
    have hwU_sum : ∑ u : U, wU u = 1 := by
      have hsplit : (∑ x : Fin k, w x) = w x₀ + ∑ x ∈ Finset.univ.erase x₀, w x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      have hsub : (∑ u : U, wU u) = ∑ x ∈ Finset.univ.erase x₀, w x := by
        symm
        exact Finset.sum_subtype (Finset.univ.erase x₀) (fun x => by simp) w
      linarith [hx0]
    obtain ⟨cU, hcU⟩ := h_min_card U hcard_U H hH wU hwU_nn hwU_sum
    let c : Fin k → Bool := fun x => if hx : x ≠ x₀ then cU ⟨x, hx⟩ else false
    have hc_eq : monoWeight G w c = monoWeight H wU cU := by
      unfold monoWeight
      congr 1
      have h1 : (∑ x : Fin k, ∑ y : Fin k, if G.Adj x y ∧ c x = c y then w x * w y else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin k => x ≠ x₀),
            ∑ y : Fin k, if G.Adj x y ∧ c x = c y then w x * w y else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ≠ x₀
        · simp [hx]
        · push Not at hx
          subst hx
          simp [← hx0]
      rw [h1, Finset.sum_subtype (Finset.univ.filter fun x : Fin k => x ≠ x₀)
        (p := fun x : Fin k => x ≠ x₀) (fun _ => by simp)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h2 : (∑ y : Fin k, if G.Adj u.1 y ∧ c u.1 = c y then w u.1 * w y else 0) =
          ∑ y ∈ Finset.univ.filter (fun y : Fin k => y ≠ x₀),
            if G.Adj u.1 y ∧ c u.1 = c y then w u.1 * w y else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ≠ x₀
        · simp [hy]
        · push Not at hy
          subst hy
          simp [← hx0]
      rw [h2, Finset.sum_subtype (Finset.univ.filter fun y : Fin k => y ≠ x₀)
        (p := fun y : Fin k => y ≠ x₀) (fun _ => by simp)]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [c, u.2, v.2, H, wU]
    have hbad := (minMonoWeight_le_monoWeight G w c).trans (hc_eq.le.trans hcU)
    linarith
  have h_not_hom : ¬ ∃ f : Fin k → ZMod 5, ∀ u v, G.Adj u v → f u + 1 = f v ∨ f v + 1 = f u := by
    rintro ⟨f, hf⟩
    obtain ⟨c, hc⟩ := exists_bool_cut_le_of_hom_C5 G w hw_nn hw_sum f hf
    have := (minMonoWeight_le_monoWeight G w c).trans hc
    linarith
  exact ⟨k, hk_pos, G, hG, w, hw_pos, hw_sum, hPhi, h_max, h_min_card, h_not_hom⟩

/-- Every vertex of a maximum-violation interior counterexample with `Φ* > 1 / 25` satisfies
`4 / 25 < weightedDeg G w x`. -/
lemma weightedDeg_gt_four_twentyfifths {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin k))
    (w : Fin k → ℝ) (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (hPhi : 1 / 25 < minMonoWeight G w)
    (h_max : ∀ w' : Fin k → ℝ, (∀ x, 0 ≤ w' x) → ∑ x, w' x = 1 →
      minMonoWeight G w' ≤ minMonoWeight G w)
    (x : Fin k) :
    4 / 25 < weightedDeg G w x := by
  obtain ⟨μ, hμ_nn, hμ_sum, hμ_supp, hμ_kkt⟩ :=
    exists_kkt_cut_distribution hk G w hw_pos hw_sum h_max
  have hle : (∑ c : Fin k → Bool, μ c * monoDeg G w c x) ≤
      (∑ c : Fin k → Bool, μ c * ((1 / 2 : ℝ) * weightedDeg G w x)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases h0 : μ c = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left
        (monoDeg_le_half_weightedDeg_of_min G w c (hμ_supp c h0) x (hw_pos x)) (hμ_nn c)
  rw [hμ_kkt x, ← Finset.sum_mul, hμ_sum, one_mul] at hle
  linarith

/-- Every vertex of a triangle-free counterexample with `Φ* > 1 / 25` satisfies
`weightedDeg G w x < 3 / 5`. -/
lemma weightedDeg_lt_three_fifths {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (w : V → ℝ) (hw_nn : ∀ v, 0 ≤ w v) (hw_sum : ∑ v, w v = 1)
    (hPhi : 1 / 25 < minMonoWeight G w) (x : V) :
    weightedDeg G w x < 3 / 5 := by
  classical
  by_contra hge
  push Not at hge
  -- Cut N(x) vs V \ N(x): N(x) is an independent set, so all monochromatic edges lie in V \ N(x)!
  let c : V → Bool := fun v => decide (G.Adj x v)
  let wZ : V → ℝ := fun v => if G.Adj x v then 0 else w v
  have hwZ_nn : ∀ v, 0 ≤ wZ v := fun v => by dsimp only [wZ]; split_ifs <;> linarith [hw_nn v]
  have hwZ_sum : ∑ v : V, wZ v = 1 - weightedDeg G w x := by
    unfold weightedDeg
    have hsplit : ∀ v : V, w v = (if G.Adj x v then w v else 0) + wZ v := by
      intro v; dsimp only [wZ]; split_ifs <;> ring
    have := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hsplit v
    rw [Finset.sum_add_distrib] at this
    linarith
  have hmono_le : monoWeight G w c ≤
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then wZ u * wZ v else 0 := by
    unfold monoWeight
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_) (by positivity)
    dsimp only [c, wZ]
    by_cases hadj : G.Adj u v
    · by_cases hxu : G.Adj x u
      · by_cases hxv : G.Adj x v
        · exact (no_triangle_of_cliqueFree_three hG hxu hxv hadj).elim
        · simp [hadj, hxu, hxv]
      · by_cases hxv : G.Adj x v
        · simp [hadj, hxu, hxv]
        · simp [hadj, hxu, hxv]
    · simp [hadj]
  have hmantel : (∑ u : V, ∑ v : V, if G.Adj u v then wZ u * wZ v else 0) ≤
      (1 - weightedDeg G w x) ^ 2 / 2 := by
    simpa only [hwZ_sum] using weighted_mantel G hG wZ hwZ_nn
  have h1 : 0 ≤ 1 - weightedDeg G w x := by
    have : weightedDeg G w x ≤ ∑ v : V, w v := by
      unfold weightedDeg
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs <;> linarith [hw_nn v]
    linarith
  have hsq : (1 - weightedDeg G w x) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ h1 (by linarith) 2
  have hcut_le : monoWeight G w c ≤ 1 / 25 := by linarith
  have := (minMonoWeight_le_monoWeight G w c).trans hcut_le
  linarith

end MinimalCounterexampleAndKKT

section Blowup

/-- Uniform `M`-blowup of a `SimpleGraph V`: vertices `V × Fin M`, adjacent iff base vertices are. -/
def blowupGraph {V : Type*} (G : SimpleGraph V) (M : ℕ) : SimpleGraph (V × Fin M) where
  Adj p q := G.Adj p.1 q.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => G.loopless.irrefl p.1 h⟩

/-- Uniform `M`-blowup weight `w(x) / M` on `V × Fin M`. -/
noncomputable def blowupWeight {V : Type*} (w : V → ℝ) (M : ℕ) : V × Fin M → ℝ :=
  fun p => w p.1 / (M : ℝ)

lemma blowupGraph_cliqueFree_three {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 3) (M : ℕ) :
    (blowupGraph G M).CliqueFree 3 := by
  classical
  intro s ⟨hs_cl, hs_card⟩
  have hinj : Set.InjOn Prod.fst (s : Set (V × Fin M)) := by
    intro p hp q hq hpq
    by_contra hne
    have hadj : G.Adj p.1 q.1 := hs_cl hp hq hne
    rw [hpq] at hadj
    exact G.loopless.irrefl q.1 hadj
  refine hG (s.image Prod.fst) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    exact hs_cl hp hq (fun hpq => hxy (congr_arg Prod.fst hpq))
  · rw [Finset.card_image_of_injOn hinj, hs_card]

lemma minMonoWeight_blowup {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    minMonoWeight (blowupGraph G M) (blowupWeight w M) = minMonoWeight G w := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  apply le_antisymm
  · -- Lift optimal boolean cut c of G to V × Fin M!
    obtain ⟨c, hc⟩ := exists_bool_cut_eq_minMonoWeight G w
    rw [← hc]
    refine (minMonoWeight_le_monoWeight _ _ (fun p => c p.1)).trans_eq ?_
    unfold monoWeight blowupGraph blowupWeight
    congr 1
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h_inner : (∑ i : Fin M, ∑ v : V, ∑ j : Fin M,
          if G.Adj u v ∧ c u = c v then w u / (M : ℝ) * (w v / (M : ℝ)) else 0) =
        ∑ v : V, if G.Adj u v ∧ c u = c v then w u * w v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases h : G.Adj u v ∧ c u = c v
      · rw [if_pos h, if_pos h]; field_simp
      · rw [if_neg h, if_neg h]; ring
    exact h_inner
  · -- Project any boolean cut C of G^(M) to fiber averages z : V → [-1, 1]!
    obtain ⟨C, hC⟩ := exists_bool_cut_eq_minMonoWeight (blowupGraph G M) (blowupWeight w M)
    rw [← hC]
    let z : V → ℝ := fun x => (1 / (M : ℝ)) * ∑ i : Fin M, if C (x, i) then (1 : ℝ) else -1
    have hz : ∀ x : V, -1 ≤ z x ∧ z x ≤ 1 := by
      intro x
      have hlo : -(M : ℝ) ≤ ∑ i : Fin M, if C (x, i) then (1 : ℝ) else -1 := by
        calc -(M : ℝ) = ∑ _ : Fin M, (-1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      have hhi : (∑ i : Fin M, if C (x, i) then (1 : ℝ) else -1) ≤ (M : ℝ) := by
        calc _ ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
          _ = (M : ℝ) := by simp
      dsimp only [z]
      constructor
      · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hM_pos]; linarith
      · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM_pos]; linarith
    refine (minMonoWeight_le_quadCut G w z hz).trans_eq ?_
    rw [← quadCut_of_bool]
    unfold quadCut blowupGraph blowupWeight
    congr 1
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, z]
      have hprod :
          (∑ j : Fin M, ∑ i : Fin M,
            w u / (M : ℝ) * (w v / (M : ℝ)) *
              (1 + (if C (u, i) then (1 : ℝ) else -1) * (if C (v, j) then (1 : ℝ) else -1))) =
          w u * w v * (1 + ((1 / (M : ℝ)) * ∑ i : Fin M, if C (u, i) then (1 : ℝ) else -1) *
            ((1 / (M : ℝ)) * ∑ j : Fin M, if C (v, j) then (1 : ℝ) else -1)) := by
        rw [Finset.sum_comm]
        have h1 : ∀ i j : Fin M,
            w u / (M : ℝ) * (w v / (M : ℝ)) *
              (1 + (if C (u, i) then (1 : ℝ) else -1) * (if C (v, j) then (1 : ℝ) else -1)) =
            (w u * w v / ((M : ℝ) * (M : ℝ))) +
            (w u * w v / ((M : ℝ) * (M : ℝ))) *
              ((if C (u, i) then (1 : ℝ) else -1) * (if C (v, j) then (1 : ℝ) else -1)) := by
          intro i j; field_simp
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        field_simp
      rw [Finset.sum_comm]
      exact hprod.symm
    · simp [hadj]

open scoped Classical in
/-- Zero-Zone induction hypothesis on uniform `M`-blowups: if `< k` vertex triangle-free graphs
satisfy `monoWeight ≤ 1 / 25`, then ANY subset `Z : Finset (Fin k × Fin M)` omitting at least one
full fiber `{x₀} × Fin M` admits a boolean cut `cZ : Fin k × Fin M → Bool` whose internal
monochromatic weight on `Z` is at most `(1 / 25) * (∑ p ∈ Z, blowupWeight w M p) ^ 2`. -/
lemma exists_cut_le_of_fiber_omitted {k M : ℕ} (hk : 1 ≤ k) (_hM : 1 ≤ M)
    (G : SimpleGraph (Fin k)) (hG : G.CliqueFree 3)
    (w : Fin k → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (h_min_card : ∀ (U : Type) [Fintype U], Fintype.card U < k →
      ∀ (H : SimpleGraph U), H.CliqueFree 3 →
        ∀ (w' : U → ℝ), (∀ u, 0 ≤ w' u) → (∑ u : U, w' u = 1) →
          ∃ c : U → Bool, monoWeight H w' c ≤ 1 / 25)
    (Z : Finset (Fin k × Fin M))
    (h_omit : ∃ x₀ : Fin k, ∀ i : Fin M, (x₀, i) ∉ Z) :
    ∃ cZ : Fin k × Fin M → Bool,
      (1 / 2 : ℝ) * (∑ p ∈ Z, ∑ q ∈ Z,
        if (blowupGraph G M).Adj p q ∧ cZ p = cZ q then
          blowupWeight w M p * blowupWeight w M q else 0) ≤
      (1 / 25 : ℝ) * (∑ p ∈ Z, blowupWeight w M p) ^ 2 := by
  classical
  obtain ⟨x₀, hx₀⟩ := h_omit
  let bw := blowupWeight w M
  have hbw_nn : ∀ p, 0 ≤ bw p := fun p => by
    dsimp only [bw, blowupWeight]
    exact div_nonneg (hw_nn p.1) (Nat.cast_nonneg M)
  set S := ∑ p ∈ Z, bw p
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun p _ => hbw_nn p
  by_cases hS0 : S = 0
  · refine ⟨fun _ => false, ?_⟩
    have hp0 : ∀ p ∈ Z, bw p = 0 := fun p hp =>
      le_antisymm ((Finset.single_le_sum (fun q _ => hbw_nn q) hp).trans hS0.le) (hbw_nn p)
    have hsum0 : (∑ p ∈ Z, ∑ q ∈ Z,
        if (blowupGraph G M).Adj p q ∧ ((fun _ : Fin k × Fin M => false) p =
          (fun _ : Fin k × Fin M => false) q) then bw p * bw q else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q _ => by simp [hp0 p hp]
    change (1 / 2 : ℝ) * (∑ p ∈ Z, ∑ q ∈ Z,
        if (blowupGraph G M).Adj p q ∧ ((fun _ : Fin k × Fin M => false) p =
          (fun _ : Fin k × Fin M => false) q) then bw p * bw q else 0) ≤ (1 / 25 : ℝ) * S ^ 2
    rw [hsum0, hS0]; norm_num
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let U := {x : Fin k // x ≠ x₀}
    have hcard_U : Fintype.card U < k := by
      have hk0 : 0 < k := by omega
      simp [U, Fintype.card_subtype_compl, hk0]
    let H : SimpleGraph U := G.induce {x : Fin k | x ≠ x₀}
    have hH : H.CliqueFree 3 := by
      intro s ⟨hs_cl, hs_card⟩
      refine hG (s.map (Function.Embedding.subtype _)) ⟨?_, by simp [hs_card]⟩
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at ha hb
      obtain ⟨ua, hua, rfl⟩ := ha
      obtain ⟨ub, hub, rfl⟩ := hb
      exact hs_cl hua hub (Subtype.coe_ne_coe.mp hab)
    let wU : U → ℝ := fun u =>
      (1 / S) * ∑ i : Fin M, if (u.1, i) ∈ Z then bw (u.1, i) else 0
    have hwU_nn : ∀ u : U, 0 ≤ wU u := fun u =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact hbw_nn (u.1, i)
        · exact le_rfl)
    have hwU_sum : ∑ u : U, wU u = 1 := by
      dsimp only [wU]
      rw [← Finset.mul_sum]
      have hsum_eq : (∑ u : U, ∑ i : Fin M, if (u.1, i) ∈ Z then bw (u.1, i) else 0) = S := by
        have h_all : (∑ x : Fin k, ∑ i : Fin M, if (x, i) ∈ Z then bw (x, i) else 0) = S := by
          have : (∑ p : Fin k × Fin M, if p ∈ Z then bw p else 0) = S := by
            simp [S]
          rwa [Fintype.sum_prod_type] at this
        have hx₀_zero : (∑ i : Fin M, if (x₀, i) ∈ Z then bw (x₀, i) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => if_neg (hx₀ i)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hx₀_zero, zero_add] at h_all
        rw [← h_all]
        symm
        exact Finset.sum_subtype (Finset.univ.erase x₀) (fun x => by simp)
          (fun x => ∑ i : Fin M, if (x, i) ∈ Z then bw (x, i) else 0)
      rw [hsum_eq, one_div_mul_cancel hS_pos.ne']
    obtain ⟨cU, hcU⟩ := h_min_card U hcard_U H hH wU hwU_nn hwU_sum
    let cZ : Fin k × Fin M → Bool := fun p => if hp : p.1 ≠ x₀ then cU ⟨p.1, hp⟩ else false
    refine ⟨cZ, ?_⟩
    have h_ident :
        (∑ p ∈ Z, ∑ q ∈ Z,
          if (blowupGraph G M).Adj p q ∧ cZ p = cZ q then bw p * bw q else 0) =
        S ^ 2 * ∑ u : U, ∑ v : U, if H.Adj u v ∧ cU u = cU v then wU u * wU v else 0 := by
      have h_lhs :
          (∑ p ∈ Z, ∑ q ∈ Z,
            if (blowupGraph G M).Adj p q ∧ cZ p = cZ q then bw p * bw q else 0) =
          ∑ u : U, ∑ v : U,
            if H.Adj u v ∧ cU u = cU v then
              (∑ i : Fin M, if (u.1, i) ∈ Z then bw (u.1, i) else 0) *
              (∑ j : Fin M, if (v.1, j) ∈ Z then bw (v.1, j) else 0)
            else 0 := by
        have h1 : (∑ p ∈ Z, ∑ q ∈ Z,
              if (blowupGraph G M).Adj p q ∧ cZ p = cZ q then bw p * bw q else 0) =
            ∑ p : Fin k × Fin M, ∑ q : Fin k × Fin M,
              if p ∈ Z ∧ q ∈ Z ∧ (blowupGraph G M).Adj p q ∧ cZ p = cZ q then bw p * bw q else 0 := by
          have ha : ∀ p : Fin k × Fin M,
              (∑ q ∈ Z, if (blowupGraph G M).Adj p q ∧ cZ p = cZ q then bw p * bw q else 0) =
              ∑ q : Fin k × Fin M,
                if q ∈ Z then (if (blowupGraph G M).Adj p q ∧ cZ p = cZ q then bw p * bw q else 0) else 0 := by
            intro p; simp
          simp_rw [ha]
          have hb : (∑ p ∈ Z, ∑ q : Fin k × Fin M,
              if q ∈ Z then (if (blowupGraph G M).Adj p q ∧ cZ p = cZ q then bw p * bw q else 0) else 0) =
              ∑ p : Fin k × Fin M, if p ∈ Z then (∑ q : Fin k × Fin M,
                if q ∈ Z then (if (blowupGraph G M).Adj p q ∧ cZ p = cZ q then bw p * bw q else 0) else 0) else 0 := by
            simp
          rw [hb]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p ∈ Z
          · simp only [hp, ↓reduceIte, true_and]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q ∈ Z <;> simp [hq]
          · simp [hp]
        rw [h1]
        simp_rw [Fintype.sum_prod_type]
        change (∑ x : Fin k, ∑ i : Fin M, ∑ y : Fin k, ∑ j : Fin M,
              if (x, i) ∈ Z ∧ (y, j) ∈ Z ∧ G.Adj x y ∧ cZ (x, i) = cZ (y, j) then
                bw (x, i) * bw (y, j) else 0) = _
        have h_erase_u :
            (∑ x : Fin k, ∑ i : Fin M, ∑ y : Fin k, ∑ j : Fin M,
              if (x, i) ∈ Z ∧ (y, j) ∈ Z ∧ G.Adj x y ∧ cZ (x, i) = cZ (y, j) then
                bw (x, i) * bw (y, j) else 0) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin k => x ≠ x₀),
              ∑ i : Fin M, ∑ y : Fin k, ∑ j : Fin M,
                if (x, i) ∈ Z ∧ (y, j) ∈ Z ∧ G.Adj x y ∧ cZ (x, i) = cZ (y, j) then
                  bw (x, i) * bw (y, j) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ≠ x₀
          · simp [hx]
          · push Not at hx; subst hx
            simp [hx₀]
        rw [h_erase_u, Finset.sum_subtype (Finset.univ.filter fun x : Fin k => x ≠ x₀)
          (p := fun x : Fin k => x ≠ x₀) (fun _ => by simp)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        have h_erase_v :
            (∑ y : Fin k, ∑ i : Fin M, ∑ j : Fin M,
              if (u.1, i) ∈ Z ∧ (y, j) ∈ Z ∧ G.Adj u.1 y ∧ cZ (u.1, i) = cZ (y, j) then
                bw (u.1, i) * bw (y, j) else 0) =
            ∑ y ∈ Finset.univ.filter (fun y : Fin k => y ≠ x₀),
              ∑ i : Fin M, ∑ j : Fin M,
                if (u.1, i) ∈ Z ∧ (y, j) ∈ Z ∧ G.Adj u.1 y ∧ cZ (u.1, i) = cZ (y, j) then
                  bw (u.1, i) * bw (y, j) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y ≠ x₀
          · simp [hy]
          · push Not at hy; subst hy
            simp [hx₀]
        rw [h_erase_v, Finset.sum_subtype (Finset.univ.filter fun y : Fin k => y ≠ x₀)
          (p := fun y : Fin k => y ≠ x₀) (fun _ => by simp)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hcZ_uv : ∀ i j : Fin M, cZ (u.1, i) = cU u ∧ cZ (v.1, j) = cU v :=
          fun i j => ⟨dif_pos u.2, dif_pos v.2⟩
        by_cases hp_uv : H.Adj u v ∧ cU u = cU v
        · rw [if_pos hp_uv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hcZ_uv i j).1, (hcZ_uv i j).2]
          have hadj_uv : G.Adj u.1 v.1 := hp_uv.1
          by_cases hi : (u.1, i) ∈ Z <;> by_cases hj : (v.1, j) ∈ Z <;>
            simp [hi, hj, hadj_uv, hp_uv.2]
        · rw [if_neg hp_uv]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          rw [(hcZ_uv i j).1, (hcZ_uv i j).2]
          have hnot : ¬ (G.Adj u.1 v.1 ∧ cU u = cU v) := hp_uv
          by_cases hi : (u.1, i) ∈ Z <;> by_cases hj : (v.1, j) ∈ Z <;> simp [hi, hj, hnot]
      rw [h_lhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hp : H.Adj u v ∧ cU u = cU v
      · rw [if_pos hp, if_pos hp]
        dsimp only [wU]
        field_simp [hS_pos.ne']
      · rw [if_neg hp, if_neg hp, mul_zero]
    have hcU' : (1 / 2 : ℝ) * (∑ u : U, ∑ v : U,
        if H.Adj u v ∧ cU u = cU v then wU u * wU v else 0) ≤ 1 / 25 := hcU
    rw [h_ident]
    nlinarith [sq_nonneg S]

end Blowup

end Erdos23
