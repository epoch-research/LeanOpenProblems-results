import Submission.CounterexampleResearch

/-!
# Forests and Erdős 713

All statements in this file are independent of `Submission.Spec`.  We work with
non-induced copies: the embedding maps edges to edges but need not preserve nonedges.
-/

open Filter SimpleGraph Asymptotics Topology
open scoped BigOperators

namespace Erdos713Forest

open scoped Classical in
/-- Every nonempty finite forest has a vertex of degree at most one. -/
theorem forest_exists_degree_le_one {V : Type*} [Fintype V] [Nonempty V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) : ∃ v, F.degree v ≤ 1 := by
  classical
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length F
  have hunique : ∀ w, F.Adj u w → w = p.snd := by
    intro w huw
    have hw : w ∈ p.support := by
      by_contra hn
      have hlong : (p.cons huw.symm).IsPath := hp.cons hn
      have hlen := hmax w v (p.cons huw.symm) hlong
      simp only [Walk.length_cons] at hlen
      omega
    exact hF.eq_snd_of_adj_start hp huw hw
  refine ⟨u, ?_⟩
  rw [← F.card_neighborFinset_eq_degree, Finset.card_le_one]
  intro x hx y hy
  exact (hunique x (by simpa using hx)).trans (hunique y (by simpa using hy)).symm


universe u v

open scoped Classical in
/-- A finite forest of at most `k` vertices can be greedily embedded in any
finite host with at least `k` vertices and minimum degree at least `k - 1`. -/
theorem greedy_forest_embedding_aux {V : Type v} [Fintype V] (X : SimpleGraph V)
    [DecidableRel X.Adj] (k : ℕ) (hV : k ≤ Fintype.card V) (hdeg : ∀ v, k - 1 ≤ X.degree v) :
    ∀ m : ℕ, ∀ (U : Type u) [Fintype U] (F : SimpleGraph U),
      Fintype.card U = m → m ≤ k → F.IsAcyclic →
      ∃ e : U ↪ V, ∀ a b, F.Adj a b → X.Adj (e a) (e b) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U _ F hm hmK hF
    by_cases hm0 : m = 0
    · have : IsEmpty U := Fintype.card_eq_zero_iff.mp (by omega)
      refine ⟨Function.Embedding.ofIsEmpty, ?_⟩
      intro a
      exact isEmptyElim a
    · have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x, hx⟩ := forest_exists_degree_le_one F hF
      have hunique : ∀ a b, F.Adj x a → F.Adj x b → a = b := by
        rw [← F.card_neighborFinset_eq_degree, Finset.card_le_one] at hx
        intro a b ha hb
        exact hx a (by simpa using ha) b (by simpa using hb)
      let S : Set U := {x}ᶜ
      let F' : SimpleGraph S := F.induce S
      have hcard : Fintype.card S + 1 = Fintype.card U := by
        change Fintype.card {y : U // y ≠ x} + 1 = Fintype.card U
        rw [← Fintype.card_option]
        exact Fintype.card_congr (Equiv.optionSubtypeNe x)
      have hsmall : Fintype.card S < m := by omega
      obtain ⟨f, hf⟩ := ih (Fintype.card S) hsmall S F' rfl (by omega)
        (hF.induce S)
      let used : Finset V := Finset.univ.map f
      have hused : used.card = Fintype.card S := by simp [used]
      have hfree_range (w : V) (hw : w ∉ used) : w ∉ Set.range f := by
        rintro ⟨z, rfl⟩
        exact hw (Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩)
      obtain ⟨w, hwfree, hwadj⟩ : ∃ w : V, w ∉ Set.range f ∧
          ∀ z : S, F.Adj x z → X.Adj w (f z) := by
        by_cases hn : ∃ z, F.Adj x z
        · obtain ⟨z, hz⟩ := hn
          have hzx : z ≠ x := hz.ne'
          let z' : S := ⟨z, by simpa [S] using hzx⟩
          have hzmem : f z' ∈ used := Finset.mem_map.mpr ⟨z', Finset.mem_univ _, rfl⟩
          -- The image of `z'` is already used but is not a neighbor of itself.
          have hlt : (used.erase (f z')).card < (X.neighborFinset (f z')).card := by
            rw [Finset.card_erase_of_mem hzmem, hused, X.card_neighborFinset_eq_degree]
            have hd := hdeg (f z')
            have hp : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨z'⟩
            omega
          obtain ⟨w, hw, hwfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          have hadj : X.Adj (f z') w := (X.mem_neighborFinset _ _).mp hw
          have hwfree' : w ∉ used := by
            intro hwused
            exact hwfree (Finset.mem_erase.mpr ⟨hadj.ne', hwused⟩)
          refine ⟨w, hfree_range w hwfree', ?_⟩
          intro t ht
          have ht' : (t : U) = z := hunique t z ht hz
          have htz : t = z' := Subtype.ext ht'
          subst t
          exact hadj.symm
        · have hlt : used.card < (Finset.univ : Finset V).card := by
            rw [hused, Finset.card_univ]
            omega
          obtain ⟨w, _, hwfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          refine ⟨w, hfree_range w hwfree, ?_⟩
          intro z hz
          exact (hn ⟨z, hz⟩).elim
      let e : U ↪ V := (Equiv.optionSubtypeNe x).symm.toEmbedding |>.trans
        (f.optionElim w hwfree)
      have he_x : e x = w := by
        change (f.optionElim w hwfree) ((Equiv.optionSubtypeNe x).symm x) = w
        rw [Equiv.optionSubtypeNe_symm_self]
        rfl
      have he_s (z : S) : e z = f z := by
        have hz : (z : U) ≠ x := z.property
        change (f.optionElim w hwfree) ((Equiv.optionSubtypeNe x).symm z.val) = f z
        rw [Equiv.optionSubtypeNe_symm_of_ne hz]
        rfl
      refine ⟨e, ?_⟩
      intro a b hab
      by_cases ha : a = x
      · subst a
        have hb : b ≠ x := hab.ne'
        let b' : S := ⟨b, by simpa [S] using hb⟩
        change X.Adj (e x) (e (b' : U))
        rw [he_x, he_s b']
        exact hwadj b' hab
      · by_cases hb : b = x
        · subst b
          let a' : S := ⟨a, by simpa [S] using ha⟩
          change X.Adj (e (a' : U)) (e x)
          rw [he_x, he_s a']
          exact (hwadj a' hab.symm).symm
        · let a' : S := ⟨a, by simpa [S] using ha⟩
          let b' : S := ⟨b, by simpa [S] using hb⟩
          have hab' : F'.Adj a' b' := hab
          change X.Adj (e (a' : U)) (e (b' : U))
          rw [he_s a', he_s b']
          exact hf a' b' hab'


open scoped Classical in
/-- Greedy non-induced forest embedding at the optimal elementary minimum-degree threshold. -/
theorem forest_contained_of_min_degree {U V : Type*} [Fintype U] [Fintype V]
    (F : SimpleGraph U) (X : SimpleGraph V) [DecidableRel X.Adj] (hF : F.IsAcyclic)
    (hcard : Fintype.card U ≤ Fintype.card V)
    (hdeg : ∀ v, Fintype.card U - 1 ≤ X.degree v) : F ⊑ X := by
  classical
  obtain ⟨e, he⟩ := greedy_forest_embedding_aux X (Fintype.card U) hcard hdeg
    (Fintype.card U) U F rfl le_rfl hF
  let hom : F →g X := ⟨e, by intro a b hab; exact he a b hab⟩
  exact ⟨⟨hom, e.injective⟩⟩

open scoped Classical in
/-- The elementary forest Turán bound, via low-degree deletion and greedy embedding. -/
theorem forest_extremal_le (q : ℕ) (F : SimpleGraph (Fin q)) (hq : 2 ≤ q)
    (hF : F.IsAcyclic) (n : ℕ) :
    extremalNumber n F ≤ (q - 2) * n := by
  classical
  induction n with
  | zero =>
    have h := extremalNumber_le_iff (V := Fin 0) F 0
    apply h.mpr
    intro X _ _
    have hc := X.card_edgeFinset_le_card_choose_two
    simpa using hc
  | succ n ih =>
    have h := extremalNumber_le_iff (V := Fin (n + 1)) F ((q - 2) * (n + 1))
    simp only [Fintype.card_fin] at h
    apply h.mpr
    intro X _ hfree
    have hlow : ∃ v, X.degree v < q - 1 := by
      by_contra hn
      push Not at hn
      let v : Fin (n + 1) := ⟨0, by omega⟩
      have hv := X.degree_lt_card_verts v
      have hqv : Fintype.card (Fin q) ≤ Fintype.card (Fin (n + 1)) := by
        simp only [Fintype.card_fin] at hv ⊢
        have hmin := hn v
        omega
      have hd : ∀ v, Fintype.card (Fin q) - 1 ≤ X.degree v := by simpa using hn
      exact hfree (forest_contained_of_min_degree F X hF hqv hd)
    obtain ⟨v, hv⟩ := hlow
    have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hfree v
    rw [X.card_edgeFinset_deleteIncidenceSet] at hdel
    simp only [Fintype.card_fin, Nat.add_sub_cancel] at hdel
    have hinc := X.degree_le_card_edgeFinset v
    rw [Nat.mul_succ]
    omega


open scoped Classical in
/-- Any positive-coefficient power asymptotic for a finite forest has exponent one.
The two-edge and lower-exponent hypotheses follow automatically from the asymptotic. -/
theorem forest_power_exponent_eq_one (q : ℕ) (F : SimpleGraph (Fin q))
    (hF : F.IsAcyclic) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 1 := by
  have hedges := Erdos713Research.equivalent_forces_two_edges q F a c hc heq
  have hq : 2 ≤ q := by
    have := Erdos713Research.at_least_three_vertices q F hedges
    omega
  have ha := Erdos713Research.positive_power_exponent_at_least_one q F hc heq
  apply Erdos713Research.linear_growth_forces_unit_exponent
    (fun n : ℕ => (extremalNumber n F : ℝ)) ((q - 2 : ℕ) : ℝ) ha hc
  · intro n
    positivity
  · filter_upwards with n
    have h := forest_extremal_le q F hq hF n
    exact_mod_cast h
  · exact heq

open scoped Classical in
/-- The rationality conclusion in `Spec.lean` holds for every finite forest.
In fact the exponent is one; bipartiteness, the edge-count assumption and the interval
restriction need not be assumed separately. -/
theorem forest_rationality (q : ℕ) (F : SimpleGraph (Fin q))
    (hF : F.IsAcyclic) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a ∈ Set.range ((↑) : ℚ → ℝ) := by
  rw [forest_power_exponent_eq_one q F hF hc heq]
  exact ⟨1, by norm_num⟩

end Erdos713Forest
