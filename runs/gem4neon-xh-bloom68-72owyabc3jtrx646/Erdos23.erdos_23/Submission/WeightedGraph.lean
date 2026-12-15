import Mathlib

open SimpleGraph BigOperators Finset

namespace Erdos23

section Definitions

variable {V : Type*} [Fintype V]

/-- Total vertex weight. -/
noncomputable def totalWeight (w : V → ℝ) : ℝ :=
  ∑ v : V, w v

/-- Weighted ordered adjacency sum `∑ u, ∑ v, if G.Adj u v then w u * w v else 0`. -/
noncomputable def edgeWeight (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  open scoped Classical in
  ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0

/-- Weighted degree of vertex `v`. -/
noncomputable def weightedDeg (G : SimpleGraph V) (w : V → ℝ) (v : V) : ℝ :=
  open scoped Classical in
  ∑ u : V, if G.Adj v u then w u else 0

/-- Bad (monochromatic) unordered edge weight of a 2-coloring `f : V → Bool`. -/
noncomputable def badEdges (G : SimpleGraph V) (w : V → ℝ) (f : V → Bool) : ℝ :=
  open scoped Classical in
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v ∧ f u = f v then w u * w v else 0

/-- Minimum bad edge weight over all 2-colorings `f : V → Bool`. -/
noncomputable def D2 (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  open scoped Classical in
  ((Finset.univ : Finset (V → Bool)).image (badEdges G w)).min' (by simp)

end Definitions

section BasicLemmas

variable {V : Type*} [Fintype V]

omit [Fintype V] in
lemma cliqueFree_three_iff (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
  classical
  constructor
  · intro hcf u v w huv hvw huw
    have hne1 : u ≠ v := huv.ne
    have hne2 : v ≠ w := hvw.ne
    have hne3 : u ≠ w := huw.ne
    have hcl : G.IsNClique 3 {u, v, w} := by
      refine ⟨?_, ?_⟩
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
        · simp [hne2]
        · simp [hne1, hne3]
    exact hcf {u, v, w} hcl
  · intro h s hs
    have hcard : s.card = 3 := hs.2
    rw [Finset.card_eq_three] at hcard
    rcases hcard with ⟨u, v, w, huv, huw, hvw, rfl⟩
    have hu : u ∈ ({u, v, w} : Finset V) := by simp
    have hv : v ∈ ({u, v, w} : Finset V) := by simp
    have hw : w ∈ ({u, v, w} : Finset V) := by simp
    exact h u v w (hs.1 hu hv huv) (hs.1 hv hw hvw) (hs.1 hu hw huw)

lemma edgeWeight_eq_sum_weightedDeg (G : SimpleGraph V) (w : V → ℝ) :
    edgeWeight G w = ∑ u : V, w u * weightedDeg G w u := by
  classical
  unfold edgeWeight weightedDeg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma totalWeight_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) : 0 ≤ totalWeight w :=
  Finset.sum_nonneg fun v _ => hw v

lemma weightedDeg_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (v : V) :
    0 ≤ weightedDeg G w v := by
  classical
  unfold weightedDeg
  exact Finset.sum_nonneg fun u _ => by split_ifs; exact hw u; exact le_rfl

lemma edgeWeight_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ edgeWeight G w := by
  rw [edgeWeight_eq_sum_weightedDeg]
  exact Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (weightedDeg_nonneg G hw u)

lemma badEdges_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (f : V → Bool) :
    0 ≤ badEdges G w f := by
  classical
  unfold badEdges
  apply mul_nonneg (by positivity)
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact mul_nonneg (hw u) (hw v)
  · exact le_rfl

lemma D2_le_badEdges (G : SimpleGraph V) (w : V → ℝ) (f : V → Bool) :
    D2 G w ≤ badEdges G w f := by
  classical
  unfold D2
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))

lemma exists_optimal_coloring (G : SimpleGraph V) (w : V → ℝ) :
    ∃ f : V → Bool, badEdges G w f = D2 G w := by
  classical
  unfold D2
  have hmem := Finset.min'_mem ((Finset.univ : Finset (V → Bool)).image (badEdges G w)) (by simp)
  rcases Finset.mem_image.mp hmem with ⟨f, _, hf⟩
  exact ⟨f, hf⟩

lemma D2_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ D2 G w := by
  rcases exists_optimal_coloring G w with ⟨f, hf⟩
  rw [← hf]
  exact badEdges_nonneg G hw f

lemma badEdges_smul (G : SimpleGraph V) (w : V → ℝ) (c : ℝ) (f : V → Bool) :
    badEdges G (fun v => c * w v) f = c ^ 2 * badEdges G w f := by
  classical
  unfold badEdges
  rw [← mul_assoc, mul_comm (c ^ 2) (1 / 2 : ℝ), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma D2_smul (G : SimpleGraph V) (w : V → ℝ) (c : ℝ) :
    D2 G (fun v => c * w v) = c ^ 2 * D2 G w := by
  apply le_antisymm
  · rcases exists_optimal_coloring G w with ⟨f, hf⟩
    calc D2 G (fun v => c * w v) ≤ badEdges G (fun v => c * w v) f := D2_le_badEdges _ _ f
      _ = c ^ 2 * badEdges G w f := badEdges_smul G w c f
      _ = c ^ 2 * D2 G w := by rw [hf]
  · rcases exists_optimal_coloring G (fun v => c * w v) with ⟨f, hf⟩
    rw [← hf, badEdges_smul]
    exact mul_le_mul_of_nonneg_left (D2_le_badEdges G w f) (sq_nonneg c)

lemma totalWeight_smul (w : V → ℝ) (c : ℝ) :
    totalWeight (fun v => c * w v) = c * totalWeight w := by
  unfold totalWeight
  rw [Finset.mul_sum]

lemma edgeWeight_smul (G : SimpleGraph V) (w : V → ℝ) (c : ℝ) :
    edgeWeight G (fun v => c * w v) = c ^ 2 * edgeWeight G w := by
  classical
  unfold edgeWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- Weighted Mantel's Theorem: for any triangle-free graph `G` and `w ≥ 0`,
`edgeWeight G w ≤ (1 / 2) * (totalWeight w) ^ 2`. -/
theorem weighted_mantel (G : SimpleGraph V) (hcf : G.CliqueFree 3)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    edgeWeight G w ≤ (1 / 2 : ℝ) * (totalWeight w) ^ 2 := by
  classical
  by_cases hV : Nonempty V
  · have huniv : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image Finset.univ (weightedDeg G w) huniv
    let A : Finset V := Finset.univ.filter (fun u => G.Adj v₀ u)
    let B : Finset V := Finset.univ.filter (fun u => ¬ G.Adj v₀ u)
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : A ∪ B = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hW : totalWeight w = (∑ x ∈ A, w x) + (∑ y ∈ B, w y) := by
      unfold totalWeight
      rw [← Finset.sum_union hdisj, hunion]
    have hdeg_v0 : weightedDeg G w v₀ = ∑ x ∈ A, w x := by
      unfold weightedDeg
      rw [← Finset.sum_filter]
    have hB_bound : ∑ y ∈ B, w y * weightedDeg G w y ≤ (∑ y ∈ B, w y) * (∑ x ∈ A, w x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← hdeg_v0]
      exact mul_le_mul_of_nonneg_left (hv₀ y (Finset.mem_univ y)) (hw y)
    have hA_no_adj : ∀ x ∈ A, ∀ x' ∈ A, ¬ G.Adj x x' := by
      intro x hx x' hx' hxx'
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      exact (cliqueFree_three_iff G).mp hcf v₀ x x' hx hxx' hx'
    have hA_eq : ∑ x ∈ A, w x * weightedDeg G w x =
        ∑ y ∈ B, w y * (∑ x ∈ A, if G.Adj y x then w x else 0) := by
      have h1 : ∀ x ∈ A, w x * weightedDeg G w x =
          ∑ y ∈ B, if G.Adj x y then w x * w y else 0 := by
        intro x hx
        unfold weightedDeg
        rw [Finset.mul_sum, ← hunion, Finset.sum_union hdisj]
        have hzero : ∑ y ∈ A, w x * (if G.Adj x y then w y else 0) = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          rw [if_neg (hA_no_adj x hx y hy), mul_zero]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxy : G.Adj x y
      · rw [if_pos hxy, if_pos hxy.symm]; ring
      · rw [if_neg hxy, if_neg (fun h => hxy h.symm), mul_zero]
    have hA_bound : ∑ x ∈ A, w x * weightedDeg G w x ≤ ∑ y ∈ B, w y * weightedDeg G w y := by
      rw [hA_eq]
      refine Finset.sum_le_sum fun y _ => ?_
      apply mul_le_mul_of_nonneg_left _ (hw y)
      unfold weightedDeg
      rw [← hunion, Finset.sum_union hdisj]
      have hB_nn : 0 ≤ ∑ x ∈ B, if G.Adj y x then w x else 0 :=
        Finset.sum_nonneg fun x _ => by split_ifs; exact hw x; exact le_rfl
      linarith
    have hE : edgeWeight G w = (∑ x ∈ A, w x * weightedDeg G w x) + (∑ y ∈ B, w y * weightedDeg G w y) := by
      rw [edgeWeight_eq_sum_weightedDeg, ← hunion, Finset.sum_union hdisj]
    have hsq : 0 ≤ ((∑ x ∈ A, w x) - (∑ y ∈ B, w y)) ^ 2 := sq_nonneg _
    rw [hW]
    nlinarith [hB_bound, hA_bound, hE, hsq]
  · rw [not_nonempty_iff] at hV
    simp [edgeWeight, totalWeight]

/-- Random cut bound: `D2 G w ≤ (1 / 4) * edgeWeight G w`. -/
theorem random_cut_bound (G : SimpleGraph V) {w : V → ℝ} (_hw : ∀ v, 0 ≤ w v) :
    D2 G w ≤ (1 / 4 : ℝ) * edgeWeight G w := by
  classical
  let N : ℕ := Fintype.card (V → Bool)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Fintype.card_pos
    exact Nat.cast_pos.mpr this
  have havg : ∑ f : V → Bool, badEdges G w f = (N : ℝ) * ((1 / 4 : ℝ) * edgeWeight G w) := by
    unfold badEdges edgeWeight
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∑ u : V, ∑ f : V → Bool, ∑ v : V, (if G.Adj u v ∧ f u = f v then w u * w v else 0) =
        ∑ u : V, ∑ v : V, ∑ f : V → Bool, (if G.Adj u v ∧ f u = f v then w u * w v else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hpair : ∀ u v : V,
        ∑ f : V → Bool, (if G.Adj u v ∧ f u = f v then w u * w v else 0) =
        (N : ℝ) * (1 / 2 : ℝ) * (if G.Adj u v then w u * w v else 0) := by
      intro u v
      by_cases huv : G.Adj u v
      · have hne : u ≠ v := huv.ne
        rw [if_pos huv]
        have hcnt : ((Finset.univ : Finset (V → Bool)).filter (fun f => f u = f v)).card * 2 = N := by
          let flip : (V → Bool) → (V → Bool) := fun f x => if x = u then !f u else f x
          have hbij : ((Finset.univ : Finset (V → Bool)).filter (fun f => f u = f v)).card =
              ((Finset.univ : Finset (V → Bool)).filter (fun f => f u ≠ f v)).card := by
            refine Finset.card_bij (fun f _ => flip f) ?_ ?_ ?_
            · intro f hf
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
              simp [flip, hne.symm, hf]
            · intro f₁ _ f₂ _ heq
              funext x
              have hx := congrFun heq x
              by_cases hxu : x = u
              · subst hxu; simp only [flip, ↓reduceIte] at hx
                cases h1 : f₁ x <;> cases h2 : f₂ x <;> simp_all
              · simpa [flip, hxu] using hx
            · intro g hg
              refine ⟨flip g, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
                have : (!g u) = g v := by cases hgu : g u <;> cases hgv : g v <;> simp_all
                simp [flip, hne.symm, this]
              · funext x
                by_cases hxu : x = u
                · subst hxu; simp [flip]
                · simp [flip, hxu]
          have hdisj : Disjoint
              ((Finset.univ : Finset (V → Bool)).filter (fun f => f u = f v))
              ((Finset.univ : Finset (V → Bool)).filter (fun f => f u ≠ f v)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
          have hunion := Finset.filter_union_filter_not_eq (s := (Finset.univ : Finset (V → Bool))) (p := fun f => f u = f v)
          have htot : ((Finset.univ : Finset (V → Bool)).filter (fun f => f u = f v)).card +
              ((Finset.univ : Finset (V → Bool)).filter (fun f => f u ≠ f v)).card = N := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
          omega
        have hsum : ∑ f : V → Bool, (if G.Adj u v ∧ f u = f v then w u * w v else 0) =
            (((Finset.univ : Finset (V → Bool)).filter (fun f => f u = f v)).card : ℝ) * (w u * w v) := by
          have : ∀ f : V → Bool, (if G.Adj u v ∧ f u = f v then w u * w v else 0) =
              (if f u = f v then w u * w v else 0) := fun f => by simp [huv]
          simp_rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum]
        have hcntR : (((Finset.univ : Finset (V → Bool)).filter (fun f => f u = f v)).card : ℝ) * 2 = (N : ℝ) := by
          exact_mod_cast hcnt
        rw [← hcntR]
        ring
      · simp [huv]
    simp_rw [hpair, ← Finset.mul_sum]
    ring
  have hle : (N : ℝ) * D2 G w ≤ ∑ f : V → Bool, badEdges G w f := by
    calc (N : ℝ) * D2 G w = ∑ _f : V → Bool, D2 G w := by simp [N]
      _ ≤ ∑ f : V → Bool, badEdges G w f := Finset.sum_le_sum fun f _ => D2_le_badEdges G w f
  rw [havg] at hle
  nlinarith

/-- Continuity of `badEdges G · f` as a function of `w : V → ℝ`. -/
lemma continuous_badEdges (G : SimpleGraph V) (f : V → Bool) :
    Continuous (fun w : V → ℝ => badEdges G w f) := by
  classical
  unfold badEdges
  refine continuous_const.mul (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_)
  by_cases h : G.Adj u v ∧ f u = f v
  · simp only [if_pos h]
    exact (continuous_apply u).mul (continuous_apply v)
  · simp only [if_neg h]
    exact continuous_const

/-- Continuity of finite pointwise minimum of continuous functions. -/
private lemma continuous_min'_image {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (F : α → X → ℝ) (hF : ∀ a ∈ s, Continuous (F a)) :
    Continuous (fun x : X => (s.image (fun a => F a x)).min' (hs.image _)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x : X => ((insert a t).image (fun b => F b x)).min' (hs.image _)) =
          fun x : X => min (F a x) ((t.image (fun b => F b x)).min' (ht.image _)) := by
        funext x
        simp only [Finset.image_insert]
        exact Finset.min'_insert _ _ (ht.image _)
      rw [heq]
      exact (hF a (Finset.mem_insert_self a t)).min
        (ih ht fun b hb => hF b (Finset.mem_insert_of_mem hb))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have heq : (fun x : X => ((insert a (∅ : Finset α)).image (fun b => F b x)).min' (hs.image _)) = F a := by
        funext x; simp
      rw [heq]
      exact hF a (Finset.mem_singleton_self a)

/-- Continuity of `D2 G ·` as a function of `w : V → ℝ`. -/
lemma continuous_D2 (G : SimpleGraph V) : Continuous (fun w : V → ℝ => D2 G w) := by
  classical
  unfold D2
  exact continuous_min'_image (Finset.univ : Finset (V → Bool)) Finset.univ_nonempty
    (fun f w => badEdges G w f) fun f _ => continuous_badEdges G f

/-- Continuity of `totalWeight`. -/
lemma continuous_totalWeight : Continuous (fun w : V → ℝ => totalWeight w) :=
  continuous_finsetSum _ fun v _ => continuous_apply v

/-- Continuity of `edgeWeight G`. -/
lemma continuous_edgeWeight (G : SimpleGraph V) : Continuous (fun w : V → ℝ => edgeWeight G w) := by
  classical
  unfold edgeWeight
  refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
  by_cases h : G.Adj u v
  · simp only [if_pos h]; exact (continuous_apply u).mul (continuous_apply v)
  · simp only [if_neg h]; exact continuous_const

open scoped Classical in
/-- Bridge from weighted `D2` bound to the unweighted Erdős Problem 23 statement. -/
theorem erdos_23_of_weighted
    (hmain : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → D2 G w ≤ (1 / 25 : ℝ) * (totalWeight w) ^ 2) :
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        ∃ (H : SimpleGraph V),
          H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  intro n V _ hcard G hcf
  have hD2 := hmain V G hcf (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have hW : totalWeight (fun _ : V => (1 : ℝ)) = 5 * (n : ℝ) := by
    unfold totalWeight
    simp [hcard]
  rw [hW] at hD2
  obtain ⟨f, hf⟩ := exists_optimal_coloring G (fun _ => (1 : ℝ))
  let s : Set V := {v | f v = false}
  let t : Set V := {v | f v = true}
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    intro v hvs hvt
    simp [s, t] at hvs hvt
    rw [hvs] at hvt
    cases hvt
  let H : SimpleGraph V := G.between s t
  refine ⟨H, SimpleGraph.between_le, SimpleGraph.between_isBipartite hdisj, ?_⟩
  rw [← Nat.cast_le (α := ℝ)]
  -- Count removed edges: an edge s(u,v) of G is in G.edgeFinset \ H.edgeFinset iff f u = f v
  have hcard_eq : ((G.edgeFinset \ H.edgeFinset).card : ℝ) = badEdges G (fun _ => (1 : ℝ)) f := by
    let B : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ f u = f v
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hset : G.edgeFinset \ H.edgeFinset = B.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          H, SimpleGraph.between_adj, B, s, t, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨huv, hnot⟩
          refine ⟨huv, ?_⟩
          cases hfu : f u <;> cases hfv : f v
          · rfl
          · exfalso; exact hnot ⟨huv, Or.inl ⟨hfu, hfv⟩⟩
          · exfalso; exact hnot ⟨huv, Or.inr ⟨hfu, hfv⟩⟩
          · rfl
        · rintro ⟨huv, heq⟩
          refine ⟨huv, ?_⟩
          rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> rw [heq] at h1 <;> rw [h1] at h2 <;> cases h2
    rw [hset]
    have hdeg := SimpleGraph.sum_degrees_eq_twice_card_edges B
    have hsum_deg : (∑ u : V, (B.degree u : ℝ)) =
        ∑ u : V, ∑ v : V, if G.Adj u v ∧ f u = f v then (1 : ℝ) * 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
      simp only [mul_one, Finset.sum_boole]
      congr 2
      ext v
      simp [B]
    have hdegR : (∑ u : V, (B.degree u : ℝ)) = 2 * (B.edgeFinset.card : ℝ) := by
      exact_mod_cast hdeg
    unfold badEdges
    rw [← hsum_deg, hdegR]
    ring
  rw [Nat.cast_pow]
  have hcard_eq' : (G.edgeFinset \ @SimpleGraph.edgeFinset V H (@SimpleGraph.fintypeEdgeSet V H Sym2.instFintype fun a b => Classical.propDecidable (H.Adj a b))).card =
      (G.edgeFinset \ H.edgeFinset).card := by
    congr 2; ext e; simp
  rw [hcard_eq', hcard_eq, hf]
  linarith

end BasicLemmas

section Maximizer

/-- A normalized triangle-free counterexample maximizing `D2 G w` on the probability simplex,
restricted to its strictly positive support. -/
structure CounterexampleMaximizer where
  V : Type
  [fintype : Fintype V]
  [nonempty : Nonempty V]
  G : SimpleGraph V
  cf : G.CliqueFree 3
  w : V → ℝ
  w_pos : ∀ v, 0 < w v
  w_sum : totalWeight w = 1
  γ : ℝ
  γ_eq : γ = D2 G w
  γ_gt : (1 / 25 : ℝ) < γ
  is_max : ∀ w' : V → ℝ, (∀ v, 0 ≤ w' v) → D2 G w' ≤ γ * (totalWeight w') ^ 2

attribute [instance] CounterexampleMaximizer.fintype CounterexampleMaximizer.nonempty

/-- Existence of a `CounterexampleMaximizer` if weighted Erdős 23 fails. -/
theorem exists_counterexampleMaximizer
    (V : Type) [Fintype V] (G : SimpleGraph V) (hcf : G.CliqueFree 3)
    (w₀ : V → ℝ) (hw₀ : ∀ v, 0 ≤ w₀ v)
    (hfail : (1 / 25 : ℝ) * (totalWeight w₀) ^ 2 < D2 G w₀) :
    Nonempty CounterexampleMaximizer := by
  classical
  have hW₀_pos : 0 < totalWeight w₀ := by
    by_contra hle
    have hW₀_zero : totalWeight w₀ = 0 := le_antisymm (not_lt.mp hle) (totalWeight_nonneg hw₀)
    have hw_zero : ∀ v, w₀ v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw₀ u)).mp hW₀_zero v (Finset.mem_univ v)
    have hD2_zero : D2 G w₀ = 0 := by
      have hle0 := D2_le_badEdges G w₀ (fun _ => false)
      have hb0 : badEdges G w₀ (fun _ => false) = 0 := by
        unfold badEdges; simp [hw_zero]
      exact le_antisymm (hle0.trans_eq hb0) (D2_nonneg G hw₀)
    nlinarith
  -- Compact simplex Δ = {w | (∀ v, 0 ≤ w v) ∧ totalWeight w = 1}
  let Δ : Set (V → ℝ) := {w | (∀ v, 0 ≤ w v) ∧ totalWeight w = 1}
  have hΔ_nonempty : Δ.Nonempty := by
    refine ⟨fun v => w₀ v / totalWeight w₀, fun v => div_nonneg (hw₀ v) hW₀_pos.le, ?_⟩
    unfold totalWeight
    rw [← Finset.sum_div]
    exact div_self hW₀_pos.ne'
  have hΔ_compact : IsCompact Δ := by
    have hbox : IsCompact (Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Δ ⊆ Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1 := by
      intro w ⟨hw, hsum⟩ v _
      refine ⟨hw v, ?_⟩
      calc w v ≤ ∑ u : V, w u := Finset.single_le_sum (fun u _ => hw u) (Finset.mem_univ v)
        _ = 1 := hsum
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {w : V → ℝ | ∀ v, 0 ≤ w v} := by
        have : {w : V → ℝ | ∀ v, 0 ≤ w v} = ⋂ v : V, {w : V → ℝ | 0 ≤ w v} := by ext; simp
        rw [this]
        exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
      have h2 : IsClosed {w : V → ℝ | totalWeight w = 1} :=
        isClosed_eq continuous_totalWeight continuous_const
      exact h1.inter h2
    exact hbox.of_isClosed_subset hclosed hsub
  obtain ⟨w_max, hw_max_mem, hw_max⟩ :=
    hΔ_compact.exists_isMaxOn hΔ_nonempty (continuous_D2 G).continuousOn
  have hγ_gt : (1 / 25 : ℝ) < D2 G w_max := by
    let w_norm : V → ℝ := fun v => (totalWeight w₀)⁻¹ * w₀ v
    have hwn_mem : w_norm ∈ Δ := by
      refine ⟨fun v => mul_nonneg (inv_nonneg.mpr hW₀_pos.le) (hw₀ v), ?_⟩
      rw [totalWeight_smul, inv_mul_cancel₀ hW₀_pos.ne']
    have hle : D2 G w_norm ≤ D2 G w_max := hw_max hwn_mem
    dsimp only [w_norm] at hle
    rw [D2_smul G w₀] at hle
    have hpos2 : (0 : ℝ) < (totalWeight w₀) ^ 2 := sq_pos_of_pos hW₀_pos
    have hstrict : (1 / 25 : ℝ) < (totalWeight w₀)⁻¹ ^ 2 * D2 G w₀ := by
      rw [inv_pow, inv_mul_eq_div, lt_div_iff₀ hpos2]
      linarith
    exact hstrict.trans_le hle
  -- Restrict to strictly positive support V0 = {v : V // 0 < w_max v}
  let V0 : Type := {v : V // 0 < w_max v}
  let G0 : SimpleGraph V0 := G.induce {v : V | 0 < w_max v}
  let w0 : V0 → ℝ := fun v => w_max v.1
  have hV0_nonempty : Nonempty V0 := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hzero : ∀ v : V, w_max v = 0 := fun v =>
      le_antisymm (not_lt.mp fun hpos => (hne.false ⟨v, hpos⟩)) (hw_max_mem.1 v)
    have : totalWeight w_max = 0 := by unfold totalWeight; simp [hzero]
    linarith [hw_max_mem.2]
  have hcf0 : G0.CliqueFree 3 := by
    rw [cliqueFree_three_iff] at hcf ⊢
    intro u v x huv hvx hux
    exact hcf u.1 v.1 x.1 huv hvx hux
  have hw0_sum : totalWeight w0 = 1 := by
    rw [← hw_max_mem.2]
    unfold totalWeight
    have h1 : ∑ v : V, w_max v = ∑ v ∈ Finset.univ.filter (fun v : V => 0 < w_max v), w_max v := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hw_max_mem.1 v)
    rw [h1]
    refine Finset.sum_bij (fun (v : V0) _ => v.1) ?_ ?_ ?_ ?_
    · intro v _; simp [v.2]
    · intro a _ b _ h; exact Subtype.ext h
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  -- Extending any weight w' on V0 by 0 outside V0 preserves totalWeight and badEdges
  have hD2_ext : ∀ w' : V0 → ℝ, (∀ v, 0 ≤ w' v) →
      let w_ext : V → ℝ := fun v => if h : 0 < w_max v then w' ⟨v, h⟩ else 0
      totalWeight w_ext = totalWeight w' ∧ D2 G w_ext = D2 G0 w' := by
    intro w' hw' w_ext
    have hWext : totalWeight w_ext = totalWeight w' := by
      unfold totalWeight
      have h1 : ∑ v : V, w_ext v = ∑ v ∈ Finset.univ.filter (fun v : V => 0 < w_max v), w_ext v := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnot => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        simp [w_ext, hnot]
      rw [h1]
      symm
      refine Finset.sum_bij (fun (v : V0) _ => v.1) ?_ ?_ ?_ ?_
      · intro v _; simp [v.2]
      · intro a _ b _ h; exact Subtype.ext h
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
      · intro v _; simp [w_ext, v.2]
    have hbad_eq : ∀ f : V → Bool, badEdges G w_ext f = badEdges G0 w' (fun v => f v.1) := by
      intro f
      unfold badEdges
      congr 1
      have h1 : ∑ u : V, ∑ v : V, (if G.Adj u v ∧ f u = f v then w_ext u * w_ext v else 0) =
          ∑ u ∈ Finset.univ.filter (fun u : V => 0 < w_max u),
            ∑ v ∈ Finset.univ.filter (fun v : V => 0 < w_max v),
              if G.Adj u v ∧ f u = f v then w_ext u * w_ext v else 0 := by
        have ha : ∑ u : V, ∑ v : V, (if G.Adj u v ∧ f u = f v then w_ext u * w_ext v else 0) =
            ∑ u ∈ Finset.univ.filter (fun u : V => 0 < w_max u),
              ∑ v : V, if G.Adj u v ∧ f u = f v then w_ext u * w_ext v else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset (fun u : V => 0 < w_max u) Finset.univ) fun u _ hnu => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnu
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [w_ext, hnu]
        rw [ha]
        refine Finset.sum_congr rfl fun u _ => ?_
        symm
        refine Finset.sum_subset (Finset.filter_subset (fun v : V => 0 < w_max v) Finset.univ) fun v _ hnv => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnv
        simp [w_ext, hnv]
      rw [h1]
      symm
      refine Finset.sum_bij (fun (u : V0) _ => u.1) ?_ ?_ ?_ ?_
      · intro u _; simp [u.2]
      · intro a _ b _ h; exact Subtype.ext h
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
      · intro u _
        refine Finset.sum_bij (fun (v : V0) _ => v.1) ?_ ?_ ?_ ?_
        · intro v _; simp [v.2]
        · intro a _ b _ h; exact Subtype.ext h
        · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
        · intro v _
          simp only [G0, SimpleGraph.induce_adj, w_ext, u.2, v.2, ↓reduceDIte, Subtype.eta]
    have hD2eq : D2 G w_ext = D2 G0 w' := by
      apply le_antisymm
      · obtain ⟨f0, hf0⟩ := exists_optimal_coloring G0 w'
        let f : V → Bool := fun v => if h : 0 < w_max v then f0 ⟨v, h⟩ else false
        have hf_res : (fun v : V0 => f v.1) = f0 := by
          funext v; simp [f, v.2]
        calc D2 G w_ext ≤ badEdges G w_ext f := D2_le_badEdges _ _ f
          _ = badEdges G0 w' (fun v => f v.1) := hbad_eq f
          _ = D2 G0 w' := by rw [hf_res, hf0]
      · obtain ⟨f, hf⟩ := exists_optimal_coloring G w_ext
        rw [← hf, hbad_eq f]
        exact D2_le_badEdges G0 w' _
    exact ⟨hWext, hD2eq⟩
  have hD2_w0 : D2 G0 w0 = D2 G w_max := by
    have h := (hD2_ext w0 (fun v => v.2.le)).2
    have heq : (fun v : V => if h : 0 < w_max v then w0 ⟨v, h⟩ else 0) = w_max := by
      funext v
      by_cases hv : 0 < w_max v
      · simp [w0, hv]
      · simp only [dif_neg hv]
        exact (le_antisymm (not_lt.mp hv) (hw_max_mem.1 v)).symm
    rw [heq] at h
    exact h.symm
  refine ⟨⟨V0, G0, hcf0, w0, fun v => v.2, hw0_sum, D2 G0 w0, rfl, by rw [hD2_w0]; exact hγ_gt, ?_⟩⟩
  intro w' hw'
  let w_ext : V → ℝ := fun v => if h : 0 < w_max v then w' ⟨v, h⟩ else 0
  have hw_ext_nn : ∀ v, 0 ≤ w_ext v := fun v => by
    dsimp [w_ext]; split_ifs with h; exact hw' ⟨v, h⟩; exact le_rfl
  obtain ⟨hWext, hD2eq⟩ := hD2_ext w' hw'
  by_cases hWpos : 0 < totalWeight w'
  · let w_norm : V → ℝ := fun v => (totalWeight w')⁻¹ * w_ext v
    have hwn_mem : w_norm ∈ Δ := by
      refine ⟨fun v => mul_nonneg (inv_nonneg.mpr hWpos.le) (hw_ext_nn v), ?_⟩
      rw [totalWeight_smul, hWext, inv_mul_cancel₀ hWpos.ne']
    have hle : D2 G w_norm ≤ D2 G w_max := hw_max hwn_mem
    dsimp only [w_norm] at hle
    rw [D2_smul G w_ext, hD2eq, ← hD2_w0, inv_pow, inv_mul_eq_div,
      div_le_iff₀ (sq_pos_of_pos hWpos)] at hle
    exact hle
  · have hW0 : totalWeight w' = 0 := le_antisymm (not_lt.mp hWpos) (totalWeight_nonneg hw')
    have hw'0 : ∀ v, w' v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw' u)).mp hW0 v (Finset.mem_univ v)
    have hD2_0 : D2 G0 w' = 0 := by
      have hle0 := D2_le_badEdges G0 w' (fun _ => false)
      have hb0 : badEdges G0 w' (fun _ => false) = 0 := by unfold badEdges; simp [hw'0]
      exact le_antisymm (hle0.trans_eq hb0) (D2_nonneg G0 hw')
    rw [hD2_0, hW0]; simp

/-- Minimum degree property of a `CounterexampleMaximizer`: `4 * γ ≤ weightedDeg G w v`. -/
theorem CounterexampleMaximizer.min_deg (M : CounterexampleMaximizer) (v : M.V) :
    4 * M.γ ≤ weightedDeg M.G M.w v := by
  classical
  -- For any ε ∈ (0, M.w v), perturb w_ε = M.w - ε e_v
  have hstep : ∀ ε : ℝ, 0 < ε → ε < M.w v → 2 * M.γ - M.γ * ε ≤ (1 / 2 : ℝ) * weightedDeg M.G M.w v := by
    intro ε hε_pos hε_lt
    let wε : M.V → ℝ := fun u => if u = v then M.w v - ε else M.w u
    have hwε_nn : ∀ u, 0 ≤ wε u := fun u => by
      dsimp [wε]; split_ifs with h
      · linarith
      · exact (M.w_pos u).le
    have hWε : totalWeight wε = 1 - ε := by
      have h1 : totalWeight wε + ε = totalWeight M.w := by
        unfold totalWeight
        have : ∑ u : M.V, (M.w u - wε u) = ε := by
          have : ∀ u : M.V, M.w u - wε u = if u = v then ε else 0 := fun u => by
            dsimp [wε]; split_ifs with h
            · subst h; ring
            · ring
          simp [this]
        rw [Finset.sum_sub_distrib] at this
        linarith
      linarith [M.w_sum]
    have hD2ε : D2 M.G wε ≤ M.γ * (1 - ε) ^ 2 := by
      rw [← hWε]
      exact M.is_max wε hwε_nn
    obtain ⟨f, hf⟩ := exists_optimal_coloring M.G wε
    -- Flip f at v to get f'
    let f' : M.V → Bool := fun u => if u = v then !f v else f u
    -- Difference between badEdges G w f and badEdges G wε f
    have hdiff_bad : ∀ g : M.V → Bool,
        badEdges M.G M.w g - badEdges M.G wε g =
        ε * ∑ u : M.V, if M.G.Adj v u ∧ g u = g v then M.w u else 0 := by
      intro g
      unfold badEdges
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ x : M.V,
          (∑ y : M.V, if M.G.Adj x y ∧ g x = g y then M.w x * M.w y else 0) -
          (∑ y : M.V, if M.G.Adj x y ∧ g x = g y then wε x * wε y else 0) =
          (if x = v then ε * ∑ y : M.V, if M.G.Adj v y ∧ g y = g v then M.w y else 0 else 0) +
          (if M.G.Adj v x ∧ g x = g v then ε * M.w x else 0) := by
        intro x
        rw [← Finset.sum_sub_distrib]
        by_cases hxv : x = v
        · subst hxv
          rw [if_pos rfl, if_neg (fun h => M.G.loopless.irrefl x h.1), add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hyv : y = x
          · subst hyv; simp
          · by_cases hxy : M.G.Adj x y ∧ g x = g y
            · have hxy' : M.G.Adj x y ∧ g y = g x := ⟨hxy.1, hxy.2.symm⟩
              rw [if_pos hxy, if_pos hxy, if_pos hxy']
              simp [wε, hyv]; ring
            · have hxy' : ¬ (M.G.Adj x y ∧ g y = g x) := fun h => hxy ⟨h.1, h.2.symm⟩
              rw [if_neg hxy, if_neg hxy, if_neg hxy']; ring
        · rw [if_neg hxv, zero_add]
          have hsum_single : ∑ y : M.V,
              ((if M.G.Adj x y ∧ g x = g y then M.w x * M.w y else 0) -
               (if M.G.Adj x y ∧ g x = g y then wε x * wε y else 0)) =
              (if M.G.Adj x v ∧ g x = g v then M.w x * M.w v else 0) -
              (if M.G.Adj x v ∧ g x = g v then wε x * wε v else 0) := by
            refine Finset.sum_eq_single v (fun y _ hyv => ?_) (fun h => (h (Finset.mem_univ v)).elim)
            simp [wε, hxv, hyv]
          rw [hsum_single]
          by_cases hxv_adj : M.G.Adj v x ∧ g x = g v
          · have h' : M.G.Adj x v ∧ g x = g v := ⟨hxv_adj.1.symm, hxv_adj.2⟩
            rw [if_pos h', if_pos h', if_pos hxv_adj]
            simp [wε, hxv]; ring
          · have h' : ¬ (M.G.Adj x v ∧ g x = g v) := fun h => hxv_adj ⟨h.1.symm, h.2⟩
            rw [if_neg h', if_neg h', if_neg hxv_adj]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : ∑ x : M.V, (if x = v then ε * ∑ y : M.V, if M.G.Adj v y ∧ g y = g v then M.w y else 0 else 0) =
          ε * ∑ y : M.V, if M.G.Adj v y ∧ g y = g v then M.w y else 0 := by simp
      have hs2 : ∑ x : M.V, (if M.G.Adj v x ∧ g x = g v then ε * M.w x else 0) =
          ε * ∑ x : M.V, if M.G.Adj v x ∧ g x = g v then M.w x else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hs1, hs2]; ring
    -- Similarly compare badEdges G wε f and badEdges G wε f'
    have hopt_v : ∑ u : M.V, (if M.G.Adj v u ∧ f u = f v then M.w u else 0) ≤
        (1 / 2 : ℝ) * weightedDeg M.G M.w v := by
      have hff' : badEdges M.G wε f ≤ badEdges M.G wε f' := by
        rw [hf]; exact D2_le_badEdges M.G wε f'
      have hdiff_flip : badEdges M.G wε f' - badEdges M.G wε f =
          (M.w v - ε) * ((∑ u : M.V, if M.G.Adj v u ∧ f u ≠ f v then M.w u else 0) -
                         (∑ u : M.V, if M.G.Adj v u ∧ f u = f v then M.w u else 0)) := by
        unfold badEdges
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        have hterm : ∀ x : M.V,
            (∑ y : M.V, if M.G.Adj x y ∧ f' x = f' y then wε x * wε y else 0) -
            (∑ y : M.V, if M.G.Adj x y ∧ f x = f y then wε x * wε y else 0) =
            (if x = v then (M.w v - ε) * ((∑ y : M.V, if M.G.Adj v y ∧ f y ≠ f v then M.w y else 0) -
                                          (∑ y : M.V, if M.G.Adj v y ∧ f y = f v then M.w y else 0)) else 0) +
            ((if M.G.Adj v x ∧ f x ≠ f v then (M.w v - ε) * M.w x else 0) -
             (if M.G.Adj v x ∧ f x = f v then (M.w v - ε) * M.w x else 0)) := by
          intro x
          rw [← Finset.sum_sub_distrib]
          by_cases hxv : x = v
          · subst hxv
            rw [if_pos rfl, if_neg (fun h => M.G.loopless.irrefl x h.1), if_neg (fun h => M.G.loopless.irrefl x h.1),
              sub_zero, add_zero, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hyv : y = x
            · subst hyv; simp
            · have hf'x : f' x = !f x := by simp [f']
              have hf'y : f' y = f y := by simp [f', hyv]
              have hne_iff : f' x = f' y ↔ f y ≠ f x := by
                rw [hf'x, hf'y]
                cases f x <;> cases f y <;> decide
              by_cases hadj : M.G.Adj x y
              · by_cases heq : f y = f x
                · rw [if_neg (by simp [hne_iff, heq]), if_pos ⟨hadj, heq.symm⟩,
                      if_neg (by simp [heq]), if_pos ⟨hadj, heq⟩]
                  simp [wε, hyv]
                · rw [if_pos ⟨hadj, hne_iff.mpr heq⟩, if_neg (fun h => heq h.2.symm),
                      if_pos ⟨hadj, heq⟩, if_neg (by simp [heq])]
                  simp [wε, hyv]
              · simp [hadj]
          · rw [if_neg hxv, zero_add]
            have hsingle : ∑ y : M.V,
                ((if M.G.Adj x y ∧ f' x = f' y then wε x * wε y else 0) -
                 (if M.G.Adj x y ∧ f x = f y then wε x * wε y else 0)) =
                (if M.G.Adj x v ∧ f' x = f' v then wε x * wε v else 0) -
                (if M.G.Adj x v ∧ f x = f v then wε x * wε v else 0) := by
              refine Finset.sum_eq_single v (fun y _ hyv => ?_) (fun h => (h (Finset.mem_univ v)).elim)
              simp [f', hxv, hyv]
            rw [hsingle]
            have hf'x : f' x = f x := by simp [f', hxv]
            have hf'v : f' v = !f v := by simp [f']
            have hne_iff : f' x = f' v ↔ f x ≠ f v := by
              rw [hf'x, hf'v]; cases f x <;> cases f v <;> decide
            by_cases hadj : M.G.Adj v x
            · by_cases heq : f x = f v
              · rw [if_neg (by simp [hne_iff, heq]), if_pos ⟨hadj.symm, heq⟩,
                    if_neg (by simp [heq]), if_pos ⟨hadj, heq⟩]
                simp [wε, hxv]; ring
              · rw [if_pos ⟨hadj.symm, hne_iff.mpr heq⟩, if_neg (by simp [heq]),
                    if_pos ⟨hadj, heq⟩, if_neg (by simp [heq])]
                simp [wε, hxv]; ring
            · have hadj' : ¬ M.G.Adj x v := fun h => hadj h.symm
              simp [hadj, hadj']
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : ∑ x : M.V, (if x = v then (M.w v - ε) * ((∑ y : M.V, if M.G.Adj v y ∧ f y ≠ f v then M.w y else 0) -
            (∑ y : M.V, if M.G.Adj v y ∧ f y = f v then M.w y else 0)) else 0) =
            (M.w v - ε) * ((∑ y : M.V, if M.G.Adj v y ∧ f y ≠ f v then M.w y else 0) -
            (∑ y : M.V, if M.G.Adj v y ∧ f y = f v then M.w y else 0)) := by simp
        have hs2 : ∑ x : M.V, (if M.G.Adj v x ∧ f x ≠ f v then (M.w v - ε) * M.w x else 0) =
            (M.w v - ε) * ∑ x : M.V, if M.G.Adj v x ∧ f x ≠ f v then M.w x else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        have hs3 : ∑ x : M.V, (if M.G.Adj v x ∧ f x = f v then (M.w v - ε) * M.w x else 0) =
            (M.w v - ε) * ∑ x : M.V, if M.G.Adj v x ∧ f x = f v then M.w x else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        rw [hs1, hs2, hs3]; ring
      have hpos : 0 < M.w v - ε := sub_pos.mpr hε_lt
      have hnn : 0 ≤ (∑ u : M.V, if M.G.Adj v u ∧ f u ≠ f v then M.w u else 0) -
          (∑ u : M.V, if M.G.Adj v u ∧ f u = f v then M.w u else 0) := by
        have hmul : 0 ≤ (M.w v - ε) * ((∑ u : M.V, if M.G.Adj v u ∧ f u ≠ f v then M.w u else 0) -
            (∑ u : M.V, if M.G.Adj v u ∧ f u = f v then M.w u else 0)) := by
          linarith
        exact nonneg_of_mul_nonneg_right hmul hpos
      have hsum_deg : (∑ u : M.V, if M.G.Adj v u ∧ f u = f v then M.w u else 0) +
          (∑ u : M.V, if M.G.Adj v u ∧ f u ≠ f v then M.w u else 0) = weightedDeg M.G M.w v := by
        rw [← Finset.sum_add_distrib]
        unfold weightedDeg
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h1 : M.G.Adj v u <;> by_cases h2 : f u = f v <;> simp [h1, h2]
      linarith
    have hγ_le : M.γ ≤ badEdges M.G M.w f := by
      rw [M.γ_eq]; exact D2_le_badEdges M.G M.w f
    have h1 := hdiff_bad f
    have h2 : badEdges M.G M.w f ≤ M.γ * (1 - ε) ^ 2 + ε * ((1 / 2 : ℝ) * weightedDeg M.G M.w v) := by
      have := mul_le_mul_of_nonneg_left hopt_v hε_pos.le
      linarith
    have h3 : 2 * M.γ * ε - M.γ * ε ^ 2 ≤ ε * ((1 / 2 : ℝ) * weightedDeg M.G M.w v) := by nlinarith
    have h4 : ε * (2 * M.γ - M.γ * ε) ≤ ε * ((1 / 2 : ℝ) * weightedDeg M.G M.w v) := by linarith
    exact le_of_mul_le_mul_left h4 hε_pos
  -- Let ε → 0⁺
  by_contra hlt
  push Not at hlt
  have hγ_pos : 0 < M.γ := by linarith [M.γ_gt]
  let δ := (4 * M.γ - weightedDeg M.G M.w v) / (4 * M.γ)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
  let ε := min (M.w v / 2) δ
  have hε_pos : 0 < ε := lt_min (half_pos (M.w_pos v)) hδ_pos
  have hε_lt : ε < M.w v := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (M.w_pos v))
  have hε_le : ε ≤ δ := min_le_right _ _
  have hbound := hstep ε hε_pos hε_lt
  have hMε : M.γ * ε ≤ (4 * M.γ - weightedDeg M.G M.w v) / 4 := by
    have : M.γ * ε ≤ M.γ * δ := mul_le_mul_of_nonneg_left hε_le hγ_pos.le
    have hsimp : M.γ * δ = (4 * M.γ - weightedDeg M.G M.w v) / 4 := by
      dsimp [δ]; field_simp
    linarith
  linarith

/-- Maximum degree property of a `CounterexampleMaximizer`: `weightedDeg G w v ≤ 3 / 5`. -/
theorem CounterexampleMaximizer.max_deg (M : CounterexampleMaximizer) (v : M.V) :
    weightedDeg M.G M.w v ≤ 3 / 5 := by
  classical
  -- Put N(v) on `true` and V \ N(v) on `false`
  let f : M.V → Bool := fun u => decide (M.G.Adj v u)
  let wB : M.V → ℝ := fun u => if M.G.Adj v u then 0 else M.w u
  have hwB_nn : ∀ u, 0 ≤ wB u := fun u => by dsimp [wB]; split_ifs; exact le_rfl; exact (M.w_pos u).le
  have hWB : totalWeight wB = 1 - weightedDeg M.G M.w v := by
    have hadd : totalWeight wB + weightedDeg M.G M.w v = totalWeight M.w := by
      unfold totalWeight weightedDeg
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by dsimp [wB]; split_ifs <;> ring
    linarith [M.w_sum]
  have hbad_eq : badEdges M.G M.w f = (1 / 2 : ℝ) * edgeWeight M.G wB := by
    unfold badEdges edgeWeight
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : M.G.Adj x y
    · by_cases hvx : M.G.Adj v x <;> by_cases hvy : M.G.Adj v y
      · exfalso; exact (cliqueFree_three_iff M.G).mp M.cf v x y hvx hxy hvy
      · simp [f, wB, hxy, hvx, hvy]
      · simp [f, wB, hxy, hvx, hvy]
      · simp [f, wB, hxy, hvx, hvy]
    · simp [hxy]
  have hmantel := weighted_mantel M.G M.cf hwB_nn
  have hγ_le : M.γ ≤ (1 / 4 : ℝ) * (1 - weightedDeg M.G M.w v) ^ 2 := by
    calc M.γ = D2 M.G M.w := M.γ_eq
      _ ≤ badEdges M.G M.w f := D2_le_badEdges M.G M.w f
      _ = (1 / 2 : ℝ) * edgeWeight M.G wB := hbad_eq
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (totalWeight wB) ^ 2) := by linarith
      _ = (1 / 4 : ℝ) * (1 - weightedDeg M.G M.w v) ^ 2 := by rw [hWB]; ring
  have h1m_nn : 0 ≤ 1 - weightedDeg M.G M.w v := by
    rw [← hWB]; exact totalWeight_nonneg hwB_nn
  nlinarith [M.γ_gt]

lemma CounterexampleMaximizer.rho_gt (M : CounterexampleMaximizer) :
    (4 / 25 : ℝ) < edgeWeight M.G M.w := by
  have h := random_cut_bound M.G (fun v => (M.w_pos v).le)
  linarith [M.γ_eq, M.γ_gt]

lemma CounterexampleMaximizer.rho_le (M : CounterexampleMaximizer) :
    edgeWeight M.G M.w ≤ 1 / 2 := by
  have h := weighted_mantel M.G M.cf (fun v => (M.w_pos v).le)
  rw [M.w_sum] at h
  linarith

end Maximizer

end Erdos23
