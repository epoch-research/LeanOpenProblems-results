import Submission.Power

/-!
## Deleting isolated vertices and leaves from a forbidden graph

Prune low-degree vertices from the host by removing all their incident edges.
The host keeps its original vertex type; when extending a copy we may have to
move an isolated vertex of that copy into the host's support first.
-/

open SimpleGraph Finset Filter Asymptotics Topology

namespace Erdos713

section Host

variable {V W : Type*} [Fintype V] [Fintype W]

open scoped Classical in
lemma prune_host (G : SimpleGraph V) (q : ℕ) :
    ∃ J : SimpleGraph V, J ≤ G ∧ G.edgeFinset.card ≤ J.edgeFinset.card + q * Fintype.card V ∧
      ∀ x ∈ J.support, q ≤ J.degree x := by
  let val (A : SimpleGraph V) : ℤ := A.edgeFinset.card - (q : ℤ) * Fintype.card A.support
  let D : Finset (SimpleGraph V) := {A : SimpleGraph V | A ≤ G}
  obtain ⟨J,hJ,hm⟩ := exists_max_image D (val) ⟨G, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  refine ⟨J, (mem_filter.mp hJ).2, ?_, ?_⟩
  · have h := hm G (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)
    have h₁ : Fintype.card G.support ≤ Fintype.card V := Fintype.card_subtype_le _
    have h₂ := Nat.mul_le_mul_left q h₁
    unfold val at h
    zify at h₂ ⊢
    linarith [show 0 ≤ (q : ℤ) * Fintype.card J.support by positivity]
  · intro x hx
    have hb := hm _ (mem_filter.mpr ⟨mem_univ _, (J.deleteIncidenceSet_le x).trans
      (mem_filter.mp hJ).2⟩)
    have hs := J.card_support_deleteIncidenceSet hx
    have hpos : 0 < Fintype.card J.support := Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
    have ht : q * (Fintype.card (J.deleteIncidenceSet x).support + 1) ≤
        q * Fintype.card J.support := Nat.mul_le_mul_left _ (by omega)
    have hb' : ((J.deleteIncidenceSet x).edgeFinset.card : ℤ) -
        (q : ℤ) * Fintype.card (J.deleteIncidenceSet x).support ≤
        (J.edgeFinset.card : ℤ) - (q : ℤ) * Fintype.card J.support := by
      unfold val at hb
      convert! hb using 6
    have he : J.edgeFinset.card ≤ (J.deleteIncidenceSet x).edgeFinset.card + J.degree x := by
      rw [card_edgeFinset_deleteIncidenceSet]; omega
    zify at ht he ⊢
    linarith

open scoped Classical in
private lemma fresh_neighbor {B : SimpleGraph W} {G : SimpleGraph V}
    (f : B.Copy G) {x : V} (h : Fintype.card W < G.degree x) :
    ∃ y : V, G.Adj x y ∧ ∀ a, f a ≠ y := by
  have hc : (univ.image f).card < (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]
    exact card_image_le.trans_lt (by rw [card_univ]; exact h)
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨y, (G.mem_neighborFinset x y).mp hy, fun a e => hy' (mem_image.mpr ⟨a,mem_univ _,e⟩)⟩

open scoped Classical in
private lemma move_copy_to_support {B : SimpleGraph W} {G : SimpleGraph V}
    (f : B.Copy G) (a : W) (x : V) (hx : Fintype.card W < G.degree x) :
    ∃ g : B.Copy G, g a ∈ G.support := by
  by_cases h : f a ∈ G.support
  · exact ⟨f,h⟩
  obtain ⟨y,hy,hn⟩ := fresh_neighbor f hx
  let r := Equiv.swap (f a) y
  have hr {u v} (huv : B.Adj u v) : r (f u) = f u := by
    apply Equiv.swap_apply_of_ne_of_ne _ (hn u)
    intro he
    exact h ((G.mem_support).mpr ⟨f v, he ▸ f.toHom.map_adj huv⟩)
  let g : B.Copy G := ⟨⟨r ∘ f, by
    intro u v h
    change G.Adj (r (f u)) (r (f v))
    rw [hr h, hr h.symm]
    exact f.toHom.map_adj h⟩, r.injective.comp f.injective⟩
  refine ⟨g, ?_⟩
  change Equiv.swap (f a) y (f a) ∈ G.support
  rw [Equiv.swap_apply_left]
  exact G.neighborSet_subset_support _ hy

open scoped Classical in
lemma extend_leaf {B : SimpleGraph W} {G : SimpleGraph V} (x : W)
    (hx : B.degree x ≤ 1) (hG : G ≠ ⊥) (hd : ∀ v ∈ G.support, Fintype.card W ≤ G.degree v)
    (h : B.induce {x}ᶜ ⊑ G) : B ⊑ G := by
  let S := ({x} : Set W)ᶜ
  obtain ⟨f⟩ := h
  obtain ⟨v,w,hvw⟩ := ne_bot_iff_exists_adj.mp hG
  have hv := (G.mem_support).mpr ⟨w,hvw⟩
  have hl : Fintype.card S < Fintype.card W := by
    have hc := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨x⟩)
    unfold S
    rw [Fintype.card_compl_set, @Fintype.card_unique ({x} : Set W)]; omega
  have hr : ∃ g : (B.induce S).Copy G, ∃ z, z ∈ G.support ∧
      ∀ u : S, B.Adj x u → g u = z := by
    by_cases hp : 0 < B.degree x
    · obtain ⟨u,hu,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (show B.degree x = 1 by omega)
      let t : S := ⟨u,hu.ne.symm⟩
      obtain ⟨g,hg⟩ := move_copy_to_support f t v (hl.trans_le (hd v hv))
      exact ⟨g,g t,hg, fun u' hu' => congrArg g (Subtype.ext (huniq _ hu'))⟩
    · exact ⟨f,v,hv, fun u hu => (hp ((B.degree_pos_iff_exists_adj x).mpr ⟨u,hu⟩)).elim⟩
  obtain ⟨g,z,hz,hz'⟩ := hr
  obtain ⟨y,hy,hn⟩ := fresh_neighbor g (hl.trans_le (hd z hz))
  let j : W → V := fun a => if e : a = x then y else g ⟨a,e⟩
  have hx' : j x = y := dif_pos rfl
  have hu (a : W) (ha : a ≠ x) : j a = g ⟨a,ha⟩ := dif_neg ha
  have hmap {a : W} (ha : B.Adj x a) : G.Adj (j x) (j a) := by
    rw [hx', hu a ha.ne.symm, hz' _ ha]
    exact hy.symm
  refine ⟨⟨⟨j, ?_⟩, ?_⟩⟩
  · intro a b hab
    by_cases ha : a = x
    · subst a; exact hmap hab
    by_cases hb : b = x
    · subst b; exact (hmap hab.symm).symm
    rw [hu _ ha,hu _ hb]
    exact g.toHom.map_adj (induce_adj.mpr hab)
  · intro a b hab
    change j a = j b at hab
    by_cases ha : a = x
    · subst a
      by_contra h
      rw [hx', hu _ (Ne.symm h)] at hab
      exact hn _ hab.symm
    by_cases hb : b = x
    · subst b
      rw [hx', hu _ ha] at hab
      exact (hn _ hab).elim
    rw [hu _ ha,hu _ hb] at hab
    exact congrArg Subtype.val (g.injective hab)

end Host

section Pruning

variable {W : Type*} [Fintype W] {B : SimpleGraph W} {α c : ℝ}

open scoped Classical in
lemma extremal_leaf (x : W) (hx : B.degree x ≤ 1) (n : ℕ) :
    extremalNumber n B ≤ extremalNumber n (B.induce {x}ᶜ) + Fintype.card W * n := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hf
  obtain ⟨J,hj,he,hd⟩ := prune_host G (Fintype.card W)
  have he' : G.edgeFinset.card ≤ J.edgeFinset.card + Fintype.card W * Fintype.card (Fin n) := by
    convert! he using 5
  apply he'.trans (Nat.add_le_add_right ?_ _)
  by_cases h : J = ⊥
  · have hz : J.edgeFinset = ∅ := by ext a; simp only [mem_edgeFinset, h]; simp
    rw [hz, card_empty]; exact Nat.zero_le _
  apply card_edgeFinset_le_extremalNumber
  intro hf'
  exact hf ((extend_leaf x hx h hd hf').mono_right hj)

lemma shrink_equivalent {f g : ℕ → ℝ} {b : ℝ} (hc : 0 < c) (hα : 1 < α)
    (hf : f ~[atTop] (fun n => c * (n : ℝ) ^ α))
    (hle : ∀ n, g n ≤ f n) (hbound : ∀ n, f n ≤ g n + b * (n : ℝ)) :
    g ~[atTop] (fun n => c * (n : ℝ) ^ α) := by
  have hne : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have hlim : Tendsto (fun n : ℕ => b * (n : ℝ) / ((n : ℝ) ^ (1:ℝ))) atTop (𝓝 b) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.rpow_one, mul_div_cancel_right₀ _ (by positivity)]
  have hb := tendsto_normalize_at_larger_power hα hlim
  have ht := (isEquivalent_iff_tendsto_one hne).mp hf
  rw [isEquivalent_iff_tendsto_one hne]
  have hl := ht.sub (hb.div_const c)
  rw [zero_div, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply]
    rw [div_div, mul_comm ((n:ℝ)^α), ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [hbound n]) (by positivity)
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (hle n) (by positivity)

open scoped Classical in
lemma leaf_equivalent (x : W) (hx : B.degree x ≤ 1) (hα : 1 < α) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n B : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α)) :
    (fun n : ℕ => (extremalNumber n (B.induce {x}ᶜ) : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α) := by
  apply shrink_equivalent (b := Fintype.card W) hc hα hf
  · intro n
    exact_mod_cast (Copy.induce B {x}ᶜ).isContained.extremalNumber_le (n := n)
  · intro n
    exact_mod_cast extremal_leaf x hx n

end Pruning

section Core

variable {W : Type*} [Fintype W] {B : SimpleGraph W} {α c : ℝ}

omit [Fintype W] in
lemma nonempty_of_equivalent (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n B : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α)) :
    Nonempty W := by
  by_contra! h
  obtain ⟨n,hn⟩ := ((tendsto_normalize hc hf).eventually_const_lt hc).exists
  have he : extremalNumber n B ≤ 0 := by
    rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hg
    exact (hg IsContained.of_isEmpty).elim
  simp [Nat.eq_zero_of_le_zero he] at hn

open scoped Classical in
/-- A superlinear asymptotic equivalent is already attained by a subgraph of
minimum degree at least two, with the same leading coefficient. -/
theorem exists_core (hα : 1 < α) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n B : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α)) :
    ∃ k : ℕ, ∃ J : SimpleGraph (Fin k), J ⊑ B ∧ 0 < k ∧ (∀ x, 2 ≤ J.degree x) ∧
      (fun n : ℕ => (extremalNumber n J : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α) := by
  obtain ⟨q,hq⟩ := (show ∃ k : ℕ, Fintype.card W = k from ⟨_,rfl⟩)
  induction q using Nat.strong_induction_on generalizing W with
  | h q ih =>
    have hW := nonempty_of_equivalent hc hf
    have hq' : 0 < Fintype.card W := Fintype.card_pos
    by_cases hd : ∀ x, 2 ≤ B.degree x
    · let e := Fintype.equivFin W
      let J := B.map e
      have h : B ≃g J := .map e B
      refine ⟨_,J,h.isContained',hq',fun i => ?_, ?_⟩
      · obtain ⟨x,rfl⟩ := h.surjective i
        rw [h.degree_eq]; exact hd x
      · simp_rw [← extremalNumber_congr_right h]
        exact hf
    · push Not at hd
      obtain ⟨x,hx⟩ := hd
      have hf' := leaf_equivalent x (by omega : B.degree x ≤ 1) hα hc hf
      have hl : Fintype.card ({x}ᶜ : Set W) < q := by
        rw [Fintype.card_compl_set, @Fintype.card_unique ({x} : Set W)]
        omega
      obtain ⟨k,J,hj,hrest⟩ := ih _ hl hf' rfl
      exact ⟨k,J,hj.trans (Copy.induce B {x}ᶜ).isContained,hrest⟩

open scoped Classical in
lemma forest_leaf [Nonempty W] (h : B.IsAcyclic) : ∃ x, B.degree x ≤ 1 := by
  cases subsingleton_or_nontrivial W with
  | inl hW =>
    obtain ⟨x⟩ := (inferInstance : Nonempty W)
    exact ⟨x, (degree_lt_card_verts x).le.trans (Fintype.card_le_one_iff_subsingleton.mpr hW)⟩
  | inr hW =>
    obtain ⟨T,hT,_,ht⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top h
    obtain ⟨x,hx⟩ := ht.exists_vert_degree_one_of_nontrivial
    exact ⟨x,(degree_le_of_le hT).trans hx.le⟩

/-- The only possible exponent of a forest in the given interval is one. -/
theorem exponent_forest (h : B.IsAcyclic) (hα : 1 ≤ α) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n B : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α)) :
    α = 1 := by
  classical
  by_contra hne
  obtain ⟨k,J,⟨f⟩,hk,hd,_⟩ := exists_core (hα.lt_of_ne (Ne.symm hne)) hc hf
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨x,hx⟩ := forest_leaf (h.comap f.toHom f.injective)
  exact (show ¬2 ≤ (1:ℕ) by decide) ((hd x).trans hx)

end Core

open scoped Classical in
/-- A counterexample can be taken to have minimum degree at least two. -/
theorem core_reduction {q : ℕ} {G : SimpleGraph (Fin q)} {α c : ℝ}
    (hb : G.IsBipartite) (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α))
    (hi : α ∉ Set.range ((↑) : ℚ → ℝ)) :
    ∃ k ≤ q, ∃ J : SimpleGraph (Fin k), J ⊑ G ∧ J.IsBipartite ∧ 2 ≤ J.edgeFinset.card ∧
      (∀ x, 2 ≤ J.degree x) ∧ ¬ J.IsAcyclic ∧
      (fun n : ℕ => (extremalNumber n J : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α) := by
  have hα' : 1 < α := hα.1.lt_of_ne fun he => hi ⟨1, by push_cast; exact he⟩
  obtain ⟨k,J,⟨f⟩,hk,hd,hf'⟩ := exists_core hα' hc hf
  have hle := Fintype.card_le_of_injective _ f.injective
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  exact ⟨k,hle,J,⟨f⟩,Colorable.of_hom f.toHom hb,
    (hd ⟨0,hk⟩).trans (J.degree_le_card_edgeFinset _),hd,
    fun h => hα'.ne' (exponent_forest h hα.1 hc hf'), hf'⟩

end Erdos713
