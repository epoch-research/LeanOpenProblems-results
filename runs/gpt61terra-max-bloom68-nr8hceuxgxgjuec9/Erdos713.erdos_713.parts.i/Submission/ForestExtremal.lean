import Submission.LinearExtremal

/-!
# Linear extremal bounds for forests

A finite forest has a vertex of degree at most one.  Removing such a vertex
and extending a partial copy greedily embeds the forest in any sufficiently
large graph whose minimum degree is at least the order of the forest minus one.
Deleting low-degree vertices then bounds the extremal number linearly.
-/

open Filter SimpleGraph
open scoped Topology

namespace Indep713Forest

universe u v

open scoped Classical in
/-- A nonempty finite forest has a vertex of degree at most one.  A spanning
    tree of the complete graph supplies a leaf, even for disconnected forests. -/
theorem exists_degree_le_one {W : Type u} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) (hH : H.IsAcyclic) : ∃ x, H.degree x ≤ 1 := by
  classical
  by_cases hs : Subsingleton W
  · let : Subsingleton W := hs
    obtain ⟨x⟩ := ‹Nonempty W›
    exact ⟨x, by simp⟩
  · let : Nontrivial W := not_subsingleton_iff_nontrivial.mp hs
    have ht : (⊤ : SimpleGraph W).Connected := SimpleGraph.connected_top
    obtain ⟨T, hHT, _, hT⟩ := ht.exists_isTree_le_of_le_of_isAcyclic le_top hH
    obtain ⟨x, hx⟩ := hT.exists_vert_degree_one_of_nontrivial
    exact ⟨x, (SimpleGraph.degree_le_of_le hHT).trans (by rw [hx])⟩

open scoped Classical in
/-- The complement of a singleton in a nonempty finite type has one fewer
    element. -/
lemma card_compl_singleton_add_one {W : Type u} [Fintype W] (x : W) :
    Fintype.card ({x}ᶜ : Set W) + 1 = Fintype.card W := by
  classical
  have h := Fintype.card_compl_set ({x} : Set W)
  have hp : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨x⟩
  have hs : Fintype.card ({x} : Set W) = 1 := Fintype.card_ofSubsingleton ⟨x, by simp⟩
  rw [hs] at h
  omega

open scoped Classical in
/-- Extend a copy after deleting a vertex with at most one neighbor. -/
theorem extend_copy_of_degree_le_one {W : Type u} {V : Type v} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (x : W) (hx : H.degree x ≤ 1)
    (hcard : Fintype.card W ≤ Fintype.card V)
    (hdeg : ∀ v, Fintype.card W - 1 ≤ G.degree v)
    (f : (H.induce ({x}ᶜ : Set W)).Copy G) : Nonempty (H.Copy G) := by
  classical
  let used : Finset V := Finset.univ.image (fun z : ({x}ᶜ : Set W) => f z)
  have hused : used.card + 1 = Fintype.card W := by
    dsimp [used]
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun z => f z) from f.injective),
      Finset.card_univ]
    exact card_compl_singleton_add_one x
  have hchoose : ∃ y : V, y ∉ used ∧
      ∀ z : ({x}ᶜ : Set W), H.Adj x z.val → G.Adj y (f z) := by
    by_cases hneighbor : ∃ p, H.Adj x p
    · have hpos : 0 < H.degree x := (H.degree_pos_iff_exists_adj x).2 hneighbor
      have hdegree : H.degree x = 1 := by omega
      obtain ⟨p, hp, hp_unique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdegree
      let p' : ({x}ᶜ : Set W) := ⟨p, by simpa using hp.ne.symm⟩
      have hpused : f p' ∈ used := Finset.mem_image.mpr ⟨p', Finset.mem_univ _, rfl⟩
      let avoid := used.erase (f p')
      have havoid : avoid.card + 2 = Fintype.card W := by
        dsimp [avoid]
        rw [Finset.card_erase_of_mem hpused]
        have hpusedpos : 0 < used.card := Finset.card_pos.mpr ⟨f p', hpused⟩
        omega
      have hlt : avoid.card < (G.neighborFinset (f p')).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        have hh := hdeg (f p')
        omega
      obtain ⟨y, hy, hyavoid⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hadj : G.Adj (f p') y := (G.mem_neighborFinset (f p') y).mp hy
      have hyused : y ∉ used := by
        intro hyused
        apply hyavoid
        exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hyused⟩
      refine ⟨y, hyused, ?_⟩
      intro z hz
      have hzp : z = p' := Subtype.ext (hp_unique z.val hz)
      subst z
      exact hadj.symm
    · have hlt : used.card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]
        omega
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨y, hy, fun z hz => (hneighbor ⟨z.val, hz⟩).elim⟩
  obtain ⟨y, hyused, hyadj⟩ := hchoose
  let f' (z : W) : V := if hz : z = x then y else f ⟨z, by simpa using hz⟩
  have f'_at : f' x = y := by simp [f']
  have f'_other (z : W) (hz : z ≠ x) : f' z = f ⟨z, by simpa using hz⟩ := by
    simp [f', hz]
  have hinj : Function.Injective f' := by
    intro a b hab
    by_cases ha : a = x
    · subst a
      by_cases hb : b = x
      · exact hb.symm
      · have hm : f ⟨b, by simpa using hb⟩ ∈ used :=
          Finset.mem_image.mpr ⟨⟨b, by simpa using hb⟩, Finset.mem_univ _, rfl⟩
        rw [f'_at, f'_other b hb] at hab
        exact (hyused (hab ▸ hm)).elim
    · by_cases hb : b = x
      · subst b
        have hm : f ⟨a, by simpa using ha⟩ ∈ used :=
          Finset.mem_image.mpr ⟨⟨a, by simpa using ha⟩, Finset.mem_univ _, rfl⟩
        rw [f'_other a ha, f'_at] at hab
        exact (hyused (hab ▸ hm)).elim
      · rw [f'_other a ha, f'_other b hb] at hab
        exact congrArg Subtype.val (f.injective hab)
  have hpres : ∀ a b, H.Adj a b → G.Adj (f' a) (f' b) := by
    intro a b hab
    by_cases ha : a = x
    · subst a
      have hb : b ≠ x := hab.ne.symm
      rw [f'_at, f'_other b hb]
      exact hyadj ⟨b, by simpa using hb⟩ hab
    · by_cases hb : b = x
      · subst b
        rw [f'_other a ha, f'_at]
        exact (hyadj ⟨a, by simpa using ha⟩ hab.symm).symm
      · rw [f'_other a ha, f'_other b hb]
        exact f.toHom.map_adj hab
  exact ⟨⟨⟨f', fun {_ _} h => hpres _ _ h⟩, hinj⟩⟩

open scoped Classical in
/-- Every finite forest embeds (as a not necessarily induced subgraph) in a
    sufficiently large finite host of minimum degree at least `|W| - 1`. -/
theorem forest_copy_of_min_degree {W : Type u} {V : Type v} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (hH : H.IsAcyclic)
    (hcard : Fintype.card W ≤ Fintype.card V)
    (hdeg : ∀ v, Fintype.card W - 1 ≤ G.degree v) : Nonempty (H.Copy G) := by
  classical
  have aux : ∀ n : ℕ, ∀ (X : Type u) [Fintype X] (F : SimpleGraph X),
      Fintype.card X = n → F.IsAcyclic → Fintype.card X ≤ Fintype.card V →
      (∀ v, Fintype.card X - 1 ≤ G.degree v) → Nonempty (F.Copy G) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X _ F hn hF hc hd
      by_cases hnempty : Nonempty X
      · let : Nonempty X := hnempty
        obtain ⟨x, hx⟩ := exists_degree_le_one F hF
        let Y := ({x}ᶜ : Set X)
        have hY : Fintype.card Y + 1 = Fintype.card X := card_compl_singleton_add_one x
        have hlt : Fintype.card Y < n := by omega
        have hcY : Fintype.card Y ≤ Fintype.card V := by omega
        have hdY : ∀ v, Fintype.card Y - 1 ≤ G.degree v := by
          intro v
          have hh := hd v
          omega
        obtain ⟨f⟩ := ih (Fintype.card Y) hlt Y (F.induce Y) rfl
          (hF.induce Y) hcY hdY
        exact extend_copy_of_degree_le_one F G x hx hc hd f
      · let : IsEmpty X := not_nonempty_iff.mp hnempty
        let f : X → V := fun x => isEmptyElim x
        have hf : Function.Injective f := by
          intro a
          exact isEmptyElim a
        refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
        intro a b
        exact isEmptyElim a
  exact aux (Fintype.card W) W H rfl hH hcard hdeg

open scoped Classical in
/-- A forest-free graph has at most `(|W| - 2) * |V|` edges.  In any
    nonempty remaining host there is a vertex of degree less than `|W| - 1`;
    otherwise the greedy embedding would give a forbidden copy. -/
theorem card_edges_le_of_forest_free {W : Type u} {V : Type v} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (hH : H.IsAcyclic) (G : SimpleGraph V) (hfree : H.Free G) :
    G.edgeFinset.card ≤ (Fintype.card W - 2) * Fintype.card V := by
  classical
  have aux : ∀ n : ℕ, ∀ (X : Type v) [Fintype X] (F : SimpleGraph X),
      Fintype.card X = n → H.Free F →
      F.edgeFinset.card ≤ (Fintype.card W - 2) * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X _ F hn hfreeF
      by_cases hX : Nonempty X
      · obtain ⟨v₀⟩ := hX
        have hex : ∃ x : X, F.degree x < Fintype.card W - 1 := by
          by_contra h
          have hd : ∀ x, Fintype.card W - 1 ≤ F.degree x := by
            simpa only [not_exists, not_lt] using h
          have hc : Fintype.card W ≤ Fintype.card X := by
            have hlt := F.degree_lt_card_verts v₀
            have hd₀ := hd v₀
            omega
          exact hfreeF (forest_copy_of_min_degree H F hH hc hd)
        obtain ⟨x, hx⟩ := hex
        let Y := ({x}ᶜ : Set X)
        have hY : Fintype.card Y + 1 = Fintype.card X := card_compl_singleton_add_one x
        have hlt : Fintype.card Y < n := by omega
        have hfreeY : H.Free (F.induce Y) := by
          intro hcopy
          exact hfreeF (hcopy.trans ⟨Copy.induce F Y⟩)
        have hrec := ih (Fintype.card Y) hlt Y (F.induce Y) rfl hfreeY
        have hedge : (F.induce Y).edgeFinset.card = F.edgeFinset.card - F.degree x := by
          rw [F.card_edgeFinset_induce_compl_singleton, F.card_edgeFinset_deleteIncidenceSet]
        have hrec' : (F.induce Y).edgeFinset.card ≤
            (Fintype.card W - 2) * Fintype.card Y := by
          convert hrec using 1
          congr 1
        rw [hedge] at hrec'
        have hdle := F.degree_le_card_edgeFinset x
        have hx' : F.degree x ≤ Fintype.card W - 2 := by omega
        have hproduct : (Fintype.card W - 2) * n =
            (Fintype.card W - 2) * Fintype.card Y + (Fintype.card W - 2) := by
          rw [← hn, ← hY, Nat.mul_add, Nat.mul_one]
        rw [hproduct]
        omega
      · let : IsEmpty X := not_nonempty_iff.mp hX
        convert Nat.zero_le ((Fintype.card W - 2) * n) using 1
        apply Finset.card_eq_zero.mpr
        ext ⟨a, b⟩
        exact isEmptyElim a
  exact aux (Fintype.card V) V G rfl hfree

open scoped Classical in
/-- The standard linear extremal bound, valid also for empty forests and
    forests with isolated vertices. -/
theorem forest_extremal_le {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hH : H.IsAcyclic) (n : ℕ) :
    extremalNumber n H ≤ (Fintype.card W - 2) * n := by
  classical
  have hbound : extremalNumber (Fintype.card (Fin n)) H ≤
      (Fintype.card W - 2) * n := by
    apply (extremalNumber_le_iff (V := Fin n) H _).2
    intro G _ hfree
    have h := card_edges_le_of_forest_free H hH G hfree
    simp only [Fintype.card_fin] at h
    convert h using 1
    congr 1
    ext e
    simp only [mem_edgeFinset]
  simpa only [Fintype.card_fin] using hbound

open scoped Classical in
/-- The extremal number of a finite forest is `O(n)`. -/
theorem forest_extremal_bigO {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hH : H.IsAcyclic) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound ((Fintype.card W - 2 : ℕ) : ℝ)
  filter_upwards with n
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ (extremalNumber n H : ℝ) from Nat.cast_nonneg _),
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _)]
  exact_mod_cast forest_extremal_le H hH n

open scoped Classical in
/-- The density limit for a forest with at least two edges exists, is at
    least one half, and provides a positive linear equivalent. -/
theorem forest_linear_equivalent {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hH : H.IsAcyclic) (he : 2 ≤ H.edgeFinset.card) :
    ∃ c : ℝ, (1 / 2 : ℝ) ≤ c ∧
      Tendsto (Indep713All.density H) atTop (𝓝 c) ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => c * (n : ℝ)) :=
  Indep713All.linear_equivalent_of_bigO H he (forest_extremal_bigO H hH)

open scoped Classical in
/-- The exponent in the power-law conclusion can be taken to be precisely
    one, and the coefficient is at least one half. -/
theorem forest_power_valid_one {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hH : H.IsAcyclic) (he : 2 ≤ H.edgeFinset.card) :
    ∃ c : ℝ, (1 / 2 : ℝ) ≤ c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ (1 : ℝ)) := by
  obtain ⟨c, hc, _, hequiv⟩ := forest_linear_equivalent H hH he
  exact ⟨c, hc, by simpa only [Real.rpow_one] using hequiv⟩

open scoped Classical in
/-- Erdős 713's power-law conclusion holds for every finite forest with at
    least two edges; the exponent can be chosen to be exactly one. -/
theorem forest_power_valid {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hH : H.IsAcyclic) (he : 2 ≤ H.edgeFinset.card) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  Indep713All.linear_power_valid_of_bigO H he (forest_extremal_bigO H hH)

end Indep713Forest

open scoped Classical in
/-- The `Fin q` formulation of the forest case, with the same existential
    conclusion as `Erdos713.erdos_713.parts.i`. -/
theorem forest_power_valid (q : ℕ) (H : SimpleGraph (Fin q))
    (hH : H.IsAcyclic) (he : 2 ≤ H.edgeFinset.card) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  Indep713Forest.forest_power_valid H hH he

