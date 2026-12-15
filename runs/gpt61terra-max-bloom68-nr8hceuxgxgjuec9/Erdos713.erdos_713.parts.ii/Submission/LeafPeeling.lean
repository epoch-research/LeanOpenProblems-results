import Mathlib

/-!
# Deleting a leaf from a forbidden graph

Copies here are the ordinary (not necessarily induced) copies used by
`SimpleGraph.extremalNumber`.  The forbidden graph obtained by deleting the
vertex *is* an induced subgraph.  This file is independent of `Submission.Spec`.
-/

open SimpleGraph Filter Asymptotics Topology
open scoped BigOperators

namespace LeafPeeling

universe u v

/-- The graph induced by all vertices except `x`. -/
def deleteVertex {U : Type u} (H : SimpleGraph U) (x : U) :
    SimpleGraph {y : U // y ≠ x} :=
  H.induce {y | y ≠ x}

open scoped Classical in
/-- A copy of the induced graph with one degree-at-most-one vertex removed
extends greedily to a copy of the whole graph in a host of sufficient order
and minimum degree.  Copies are not required to reflect nonedges. -/
theorem extend_leaf_copy {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    (H : SimpleGraph U) [DecidableRel H.Adj] (x : U) (hx : H.degree x ≤ 1)
    (G : SimpleGraph V)
    (hcard : Fintype.card U ≤ Fintype.card V)
    (hdeg : ∀ v, Fintype.card U - 1 ≤ G.degree v)
    (hcopy : deleteVertex H x ⊑ G) : H ⊑ G := by
  classical
  have hunique : ∀ a b, H.Adj x a → H.Adj x b → a = b := by
    rw [← H.card_neighborFinset_eq_degree, Finset.card_le_one] at hx
    intro a b ha hb
    exact hx a (by simpa using ha) b (by simpa using hb)
  let S : Set U := {y | y ≠ x}
  have hcardS : Fintype.card S + 1 = Fintype.card U := by
    change Fintype.card {y : U // y ≠ x} + 1 = Fintype.card U
    rw [← Fintype.card_option]
    exact Fintype.card_congr (Equiv.optionSubtypeNe x)
  obtain ⟨f⟩ := hcopy
  let fe : S ↪ V := f.toEmbedding
  let used : Finset V := Finset.univ.map fe
  have hused : used.card = Fintype.card S := by simp [used]
  have hfree_range (w : V) (hw : w ∉ used) : w ∉ Set.range fe := by
    rintro ⟨z, rfl⟩
    exact hw (Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩)
  obtain ⟨w, hwfree, hwadj⟩ : ∃ w : V, w ∉ Set.range fe ∧
      ∀ z : S, H.Adj x z → G.Adj w (fe z) := by
    by_cases hn : ∃ z, H.Adj x z
    · obtain ⟨z, hz⟩ := hn
      have hzx : z ≠ x := hz.ne'
      let z' : S := ⟨z, by simpa [S] using hzx⟩
      have hzmem : fe z' ∈ used := Finset.mem_map.mpr ⟨z', Finset.mem_univ _, rfl⟩
      have hlt : (used.erase (fe z')).card < (G.neighborFinset (fe z')).card := by
        rw [Finset.card_erase_of_mem hzmem, hused, G.card_neighborFinset_eq_degree]
        have hd := hdeg (fe z')
        have hp : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨z'⟩
        omega
      obtain ⟨w, hw, hwfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hadj : G.Adj (fe z') w := (G.mem_neighborFinset _ _).mp hw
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
    (fe.optionElim w hwfree)
  have he_x : e x = w := by
    change (fe.optionElim w hwfree) ((Equiv.optionSubtypeNe x).symm x) = w
    rw [Equiv.optionSubtypeNe_symm_self]
    rfl
  have he_s (z : S) : e z = fe z := by
    have hz : (z : U) ≠ x := z.property
    change (fe.optionElim w hwfree) ((Equiv.optionSubtypeNe x).symm z.val) = fe z
    rw [Equiv.optionSubtypeNe_symm_of_ne hz]
    rfl
  let hom : H →g G := ⟨e, by
    intro a b hab
    by_cases ha : a = x
    · subst a
      have hb : b ≠ x := hab.ne'
      let b' : S := ⟨b, by simpa [S] using hb⟩
      change G.Adj (e x) (e (b' : U))
      rw [he_x, he_s b']
      exact hwadj b' hab
    · by_cases hb : b = x
      · subst b
        let a' : S := ⟨a, by simpa [S] using ha⟩
        change G.Adj (e (a' : U)) (e x)
        rw [he_x, he_s a']
        exact (hwadj a' hab.symm).symm
      · let a' : S := ⟨a, by simpa [S] using ha⟩
        let b' : S := ⟨b, by simpa [S] using hb⟩
        have hab' : (deleteVertex H x).Adj a' b' := hab
        change G.Adj (e (a' : U)) (e (b' : U))
        rw [he_s a', he_s b']
        exact f.toHom.map_adj hab'⟩
  exact ⟨⟨hom, e.injective⟩⟩


open scoped Classical in
/-- A copy in a graph can be relocated to its support when the support has
at least as many vertices as the pattern.  Non-isolated pattern vertices stay
put; isolated pattern vertices may be moved. -/
theorem copy_into_support {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (F : SimpleGraph A) (G : SimpleGraph B)
    (hcard : Fintype.card A ≤ Fintype.card G.support) (hcopy : F ⊑ G) :
    F ⊑ G.induce G.support := by
  classical
  obtain ⟨f⟩ := hcopy
  let s : Finset A := F.support.toFinset
  let t : Finset B := G.support.toFinset
  have hst : s.image (fun a => f a) ⊆ t := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have ha' : a ∈ F.support := by simpa [s] using ha
    obtain ⟨a', haa'⟩ := F.mem_support.mp ha'
    have h := (f.toHom.map_adj haa').mem_support_left
    simpa [t] using h
  have hscard : (s.image (fun a => f a)).card ≤ Fintype.card A := by
    calc
      _ ≤ s.card := Finset.card_image_le
      _ ≤ Fintype.card A := Finset.card_le_univ s
  have htcard : Fintype.card A ≤ t.card := by
    simpa [t] using hcard
  obtain ⟨t', hst', ht't, ht'card⟩ :=
    Finset.exists_subsuperset_card_eq hst hscard htcard
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq
    (s := s) (f := fun a => f a) ht'card.symm hst' f.injective.injOn
  let g : A → G.support := fun a => ⟨e a, by
    have hmem : (e a : B) ∈ t' := (e a).property
    have := ht't hmem
    simpa [t] using this⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply e.injective
    apply Subtype.ext
    have hval : (g a : B) = (g b : B) := congrArg (fun z : G.support => (z : B)) hab
    exact hval
  let hom : F →g G.induce G.support := ⟨g, by
    intro a b hab
    have ha : a ∈ s := by simpa [s] using hab.mem_support_left
    have hb : b ∈ s := by simpa [s] using hab.mem_support_right
    change G.Adj (e a : B) (e b : B)
    rw [he a ha, he b hb]
    exact f.toHom.map_adj hab⟩
  exact ⟨⟨hom, hg⟩⟩


open scoped Classical in
/-- If every non-isolated host vertex has the required degree, then a nonempty
host support in an `H`-free graph is already free of the peeled graph.  The
conclusion concerns the entire host, including its isolated vertices. -/
theorem free_deleted_of_support_min_degree
    {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    (H : SimpleGraph U) [DecidableRel H.Adj] (x : U) (hx : H.degree x ≤ 1) (G : SimpleGraph V)
    (hnonempty : G.support.Nonempty)
    (hdeg : ∀ z ∈ G.support, Fintype.card U - 1 ≤ G.degree z)
    (hfree : H.Free G) : (deleteVertex H x).Free G := by
  classical
  let T : Set V := G.support
  let Y : SimpleGraph T := G.induce T
  obtain ⟨z, hz⟩ := hnonempty
  let z' : T := ⟨z, hz⟩
  have hd : Fintype.card U - 1 ≤ Y.degree z' := by
    change Fintype.card U - 1 ≤ (G.induce G.support).degree z'
    rw [G.degree_induce_support]
    exact hdeg z hz
  have hsize := Y.degree_lt_card_verts z'
  have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨x⟩
  have hbig : Fintype.card U ≤ Fintype.card T := by omega
  have hS : Fintype.card {y : U // y ≠ x} + 1 = Fintype.card U := by
    rw [← Fintype.card_option]
    exact Fintype.card_congr (Equiv.optionSubtypeNe x)
  have hJcard : Fintype.card {y : U // y ≠ x} ≤ Fintype.card T := by omega
  have hYdeg : ∀ y : T, Fintype.card U - 1 ≤ Y.degree y := by
    intro y
    change Fintype.card U - 1 ≤ (G.induce G.support).degree y
    rw [G.degree_induce_support]
    exact hdeg y y.property
  intro hJ
  have hJY : deleteVertex H x ⊑ Y := copy_into_support _ _ hJcard hJ
  have hHY : H ⊑ Y := extend_leaf_copy H x hx Y hbig hYdeg hJY
  exact hfree (hHY.trans ⟨Copy.induce G T⟩)


set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- Low-degree pruning on the fixed host vertex set.  The stronger support
bound avoids assuming monotonicity of `extremalNumber` in the host order;
such monotonicity can fail for forbidden graphs with isolated vertices. -/
theorem edge_bound_of_free_leaf {U : Type u} {V : Type v}
    [Fintype U] [Fintype V] (H : SimpleGraph U) [DecidableRel H.Adj] (x : U)
    (hx : H.degree x ≤ 1) (G : SimpleGraph V) (hfree : H.Free G) :
    G.edgeFinset.card ≤ extremalNumber (Fintype.card V) (deleteVertex H x) +
      (Fintype.card U - 2) * Fintype.card G.support := by
  classical
  have aux : ∀ m : ℕ, ∀ X : SimpleGraph V,
      Fintype.card X.support = m → H.Free X →
      X.edgeFinset.card ≤ extremalNumber (Fintype.card V) (deleteVertex H x) +
        (Fintype.card U - 2) * Fintype.card X.support := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro X hm hXfree
      by_cases hlow : ∃ z ∈ X.support, X.degree z < Fintype.card U - 1
      · obtain ⟨z, hz, hdegz⟩ := hlow
        let Y := X.deleteIncidenceSet z
        let : DecidableRel Y.Adj := fun _ _ => Classical.propDecidable _
        have hpos : 0 < Fintype.card X.support :=
          Fintype.card_pos_iff.mpr ⟨⟨z, hz⟩⟩
        have hsub : Fintype.card Y.support + 1 ≤ Fintype.card X.support := by
          have h := X.card_support_deleteIncidenceSet hz
          simp only [Set.fintypeCard_eq_ncard] at h hpos ⊢
          change Y.support.ncard ≤ X.support.ncard - 1 at h
          omega
        have hYsmall : Fintype.card Y.support < m := by omega
        have hYfree : H.Free Y := by
          intro h
          exact hXfree (h.mono_right (X.deleteIncidenceSet_le z))
        have hrec := ih (Fintype.card Y.support) hYsmall Y (Fintype.card_congr (Equiv.refl _)) hYfree
        have hedge : Y.edgeFinset.card = X.edgeFinset.card - X.degree z := by
          have h := X.card_edgeFinset_deleteIncidenceSet z
          simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at h ⊢
          exact h
        have hdeg_edge := X.degree_le_card_edgeFinset z
        have hdeg_le : X.degree z ≤ Fintype.card U - 2 := by omega
        have hmul := Nat.mul_le_mul_left (Fintype.card U - 2) hsub
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · by_cases hnonempty : X.support.Nonempty
        · have hdeg : ∀ z ∈ X.support, Fintype.card U - 1 ≤ X.degree z := by
            intro z hz
            by_contra h
            exact hlow ⟨z, hz, Nat.lt_of_not_ge h⟩
          have hJfree := free_deleted_of_support_min_degree H x hx X hnonempty hdeg hXfree
          have h := card_edgeFinset_le_extremalNumber hJfree
          omega
        · have hs : X.support = ∅ := Set.not_nonempty_iff_eq_empty.mp hnonempty
          have hb : X = ⊥ := (support_eq_bot_iff (G := X)).mp hs
          have he : X.edgeFinset = ∅ := edgeFinset_eq_empty.mpr hb
          rw [he, Finset.card_empty]
          exact Nat.zero_le _
  exact aux (Fintype.card G.support) G (Fintype.card_congr (Equiv.refl _)) hfree


open scoped Classical in
/-- Deleting a degree-at-most-one vertex changes the extremal number by at
most `(card U - 2) * n`; the lower inequality is containment.  This includes
isolated vertices, tiny forbidden graphs and all host orders. -/
theorem extremal_delete_bounds {U : Type u} [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (x : U) (hx : H.degree x ≤ 1) (n : ℕ) :
    extremalNumber n (deleteVertex H x) ≤ extremalNumber n H ∧
    extremalNumber n H ≤ extremalNumber n (deleteVertex H x) +
      (Fintype.card U - 2) * n := by
  classical
  constructor
  · have h : deleteVertex H x ⊑ H := ⟨Copy.induce H {y | y ≠ x}⟩
    exact h.extremalNumber_le
  · have h := extremalNumber_le_iff (V := Fin n) H
        (extremalNumber n (deleteVertex H x) + (Fintype.card U - 2) * n)
    simp only [Fintype.card_fin] at h
    apply h.mpr
    intro G _ hfree
    have hb := edge_bound_of_free_leaf H x hx G hfree
    have hs : Fintype.card G.support ≤ n := by
      have h := Finset.card_le_univ G.support.toFinset
      simpa using h
    have htoll := Nat.mul_le_mul_left (Fintype.card U - 2) hs
    simp only [Fintype.card_fin] at hb
    simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hb ⊢
    simp only [Set.fintypeCard_eq_ncard] at htoll
    omega

open scoped Classical in
/-- A convenient relaxed form with the whole order of the forbidden graph
as the linear coefficient. -/
theorem extremal_delete_bounds_order {U : Type u} [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (x : U) (hx : H.degree x ≤ 1) (n : ℕ) :
    extremalNumber n (deleteVertex H x) ≤ extremalNumber n H ∧
    extremalNumber n H ≤ extremalNumber n (deleteVertex H x) + Fintype.card U * n := by
  have h := extremal_delete_bounds H x hx n
  have hm := Nat.mul_le_mul_right n (Nat.sub_le (Fintype.card U) 2)
  omega




/-- A linear function is little-o of any superlinear real power with nonzero
coefficient. -/
theorem linear_isLittleO_power (K : ℕ) {a c : ℝ} (ha : 1 < a) (hc : c ≠ 0) :
    (fun n : ℕ => (K : ℝ) * (n : ℝ)) =o[atTop] (fun n : ℕ => c * (n : ℝ) ^ a) := by
  apply (isLittleO_iff_tendsto' ?_).2
  · have hneg : (1 : ℝ) - a = -(a - 1) := by ring
    have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht' : Tendsto (fun n : ℕ => ((K : ℝ) / c) * (n : ℝ) ^ ((1 : ℝ) - a))
        atTop (𝓝 0) := by
      simpa only [hneg, mul_zero, Function.comp_apply] using ht.const_mul ((K : ℝ) / c)
    apply ht'.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.rpow_sub hn', Real.rpow_one]
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    intro hzero
    exact (mul_ne_zero hc (ne_of_gt (Real.rpow_pos_of_pos hn' a)) hzero).elim

/-- A nonnegative linear gap is negligible on any scale on which its linear
upper bound is negligible. -/
theorem linear_gap_difference_isLittleO (f g : ℕ → ℕ) (K : ℕ)
    (hgap : ∀ n, f n ≤ g n ∧ g n ≤ f n + K * n) {r : ℕ → ℝ}
    (hlin : (fun n : ℕ => (K : ℝ) * (n : ℝ)) =o[atTop] r) :
    (fun n : ℕ => (g n : ℝ) - (f n : ℝ)) =o[atTop] r := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hlin.bound hε] with n hn
  have hlo : (f n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast (hgap n).1
  have hup : (g n : ℝ) ≤ (f n : ℝ) + (K : ℝ) * (n : ℝ) := by
    exact_mod_cast (hgap n).2
  have hd : ‖(g n : ℝ) - (f n : ℝ)‖ ≤ ‖(K : ℝ) * (n : ℝ)‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo),
      abs_of_nonneg (by positivity)]
    linarith
  exact hd.trans hn


/-- Two natural sequences at linear additive distance are asymptotically
equivalent whenever the smaller sequence itself is superlinear. -/
theorem equivalent_of_linear_gap_superlinear (f g : ℕ → ℕ) (K : ℕ)
    (hgap : ∀ n, f n ≤ g n ∧ g n ≤ f n + K * n)
    (hsuper : (fun n : ℕ => (n : ℝ)) =o[atTop] (fun n => (f n : ℝ))) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (g n : ℝ))
      (fun n => (f n : ℝ)) := by
  have hlin := hsuper.const_mul_left (K : ℝ)
  have hdiff := linear_gap_difference_isLittleO f g K hgap hlin
  exact hdiff


/-- The same conclusion holds if it is the larger sequence that is known to be
superlinear. -/
theorem equivalent_of_linear_gap_superlinear_right (f g : ℕ → ℕ) (K : ℕ)
    (hgap : ∀ n, f n ≤ g n ∧ g n ≤ f n + K * n)
    (hsuper : (fun n : ℕ => (n : ℝ)) =o[atTop] (fun n => (g n : ℝ))) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (g n : ℝ))
      (fun n => (f n : ℝ)) := by
  have hlin := hsuper.const_mul_left (K : ℝ)
  have hdiff := linear_gap_difference_isLittleO f g K hgap hlin
  have heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (f n : ℝ))
      (fun n => (g n : ℝ)) := by
    change (fun n : ℕ => (f n : ℝ) - (g n : ℝ)) =o[atTop] (fun n => (g n : ℝ))
    simpa only [neg_sub] using hdiff.neg_left
  exact heq.symm

/-- A linear gap cannot change a sharp superlinear power law, for any nonzero
coefficient. -/
theorem power_iff_of_linear_gap_ne_zero (f g : ℕ → ℕ) (K : ℕ)
    (hgap : ∀ n, f n ≤ g n ∧ g n ≤ f n + K * n) {a c : ℝ}
    (ha : 1 < a) (hc : c ≠ 0) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (g n : ℝ))
        (fun n => c * (n : ℝ) ^ a) ↔
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (f n : ℝ))
        (fun n => c * (n : ℝ) ^ a) := by
  have hdiff := linear_gap_difference_isLittleO f g K hgap (linear_isLittleO_power K ha hc)
  constructor
  · intro hg
    have h := hg.sub_isLittleO hdiff
    apply h.congr_left
    filter_upwards [] with n
    simp only [Pi.sub_apply]
    ring
  · intro hf
    have h := hf.add_isLittleO hdiff
    apply h.congr_left
    filter_upwards [] with n
    simp only [Pi.add_apply]
    ring

open scoped Classical in
/-- Leaf deletion preserves a sharp superlinear power asymptotic, in both
directions and with exactly the same coefficient and exponent. -/
theorem extremal_delete_power_iff {U : Type u} [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (x : U) (hx : H.degree x ≤ 1) {a c : ℝ} (ha : 1 < a) (hc : c ≠ 0) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n => c * (n : ℝ) ^ a) ↔
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n (deleteVertex H x) : ℝ))
        (fun n => c * (n : ℝ) ^ a) := by
  exact power_iff_of_linear_gap_ne_zero
    (fun n => extremalNumber n (deleteVertex H x)) (fun n => extremalNumber n H)
    (Fintype.card U - 2) (extremal_delete_bounds H x hx) ha hc



open scoped Classical in
/-- More generally, whenever the peeled graph has superlinear extremal number,
the two extremal-number sequences are themselves asymptotically equivalent. -/
theorem extremal_delete_equivalent_of_superlinear {U : Type u} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (x : U) (hx : H.degree x ≤ 1)
    (hsuper : (fun n : ℕ => (n : ℝ)) =o[atTop]
      (fun n => (extremalNumber n (deleteVertex H x) : ℝ))) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n => (extremalNumber n (deleteVertex H x) : ℝ)) := by
  exact equivalent_of_linear_gap_superlinear
    (fun n => extremalNumber n (deleteVertex H x)) (fun n => extremalNumber n H)
    (Fintype.card U - 2) (extremal_delete_bounds H x hx) hsuper


open scoped Classical in
/-- The same direct equivalence follows from superlinear growth of the
original forbidden graph's extremal number. -/
theorem extremal_delete_equivalent_of_original_superlinear {U : Type u} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (x : U) (hx : H.degree x ≤ 1)
    (hsuper : (fun n : ℕ => (n : ℝ)) =o[atTop]
      (fun n => (extremalNumber n H : ℝ))) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n => (extremalNumber n (deleteVertex H x) : ℝ)) := by
  exact equivalent_of_linear_gap_superlinear_right
    (fun n => extremalNumber n (deleteVertex H x)) (fun n => extremalNumber n H)
    (Fintype.card U - 2) (extremal_delete_bounds H x hx) hsuper

open scoped Classical in
/-- A finite sequence of deletions of vertices of degree at most one.  The
index records the sum of the one-step linear coefficients. -/
inductive PeelsTo : {A B : Type u} → SimpleGraph A → SimpleGraph B → ℕ → Prop
  | refl {A : Type u} (H : SimpleGraph A) : PeelsTo H H 0
  | step {A B : Type u} [Fintype A] (H : SimpleGraph A) [DecidableRel H.Adj] (x : A)
      (hx : H.degree x ≤ 1) {J : SimpleGraph B} {K : ℕ}
      (tail : PeelsTo (deleteVertex H x) J K) :
      PeelsTo H J ((Fintype.card A - 2) + K)

open scoped Classical in
/-- Every iterated peeling is an induced containment in the original graph. -/
theorem PeelsTo.induced {A B : Type u} {H : SimpleGraph A} {J : SimpleGraph B}
    {K : ℕ} (h : PeelsTo H J K) : J ⊴ H := by
  induction h with
  | refl H => exact IsIndContained.refl H
  | step H x hx h ih =>
      exact ih.trans ⟨SimpleGraph.Embedding.induce {y | y ≠ x}⟩

open scoped Classical in
/-- Linear error accumulates additively along an arbitrary finite peeling. -/
theorem PeelsTo.extremal_bounds {A B : Type u} {H : SimpleGraph A}
    {J : SimpleGraph B} {K : ℕ} (h : PeelsTo H J K) (n : ℕ) :
    extremalNumber n J ≤ extremalNumber n H ∧
    extremalNumber n H ≤ extremalNumber n J + K * n := by
  induction h with
  | refl H => simp
  | step H x hx h ih =>
      have hs := extremal_delete_bounds H x hx n
      constructor
      · exact ih.1.trans hs.1
      · simp only [Nat.add_mul]
        omega



set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- The total cost of any peeling is bounded in terms of the order of the
initial graph alone. -/
theorem PeelsTo.cost_le_order_mul {A B : Type u} {H : SimpleGraph A}
    {J : SimpleGraph B} {K : ℕ} (h : PeelsTo H J K) :
    ∀ [Fintype A], K ≤ Fintype.card A * (Fintype.card A - 2) := by
  classical
  induction h with
  | refl H =>
      intro _
      simp
  | @step A B instA H instH x hx J K tail ih =>
      intro instA'
      let S : Type u := {y : A // y ≠ x}
      have hcard : Fintype.card S + 1 = Fintype.card A := by
        change Fintype.card {y : A // y ≠ x} + 1 = Fintype.card A
        rw [← Fintype.card_option]
        exact Fintype.card_congr (Equiv.optionSubtypeNe x)
      have hcost : K ≤ Fintype.card S * (Fintype.card S - 2) := ih
      have hsame : @Fintype.card A instA = @Fintype.card A instA' :=
        @Fintype.card_congr A A instA instA' (Equiv.refl A)
      rw [hsame]
      have hsle : Fintype.card S ≤ Fintype.card A := by omega
      have hmul := Nat.mul_le_mul_left (Fintype.card S)
        (Nat.sub_le_sub_right hsle 2)
      calc
        (Fintype.card A - 2) + K ≤
            (Fintype.card A - 2) + Fintype.card S * (Fintype.card S - 2) :=
          Nat.add_le_add_left hcost _
        _ ≤ (Fintype.card A - 2) + Fintype.card S * (Fintype.card A - 2) :=
          Nat.add_le_add_left hmul _
        _ = (Fintype.card S + 1) * (Fintype.card A - 2) := by ring
        _ = Fintype.card A * (Fintype.card A - 2) := by rw [hcard]


open scoped Classical in
/-- A coarser but convenient order-squared estimate for the accumulated cost. -/
theorem PeelsTo.cost_le_square {A B : Type u} {H : SimpleGraph A}
    {J : SimpleGraph B} {K : ℕ} (h : PeelsTo H J K) :
    ∀ [Fintype A], K ≤ (Fintype.card A) ^ 2 := by
  intro _
  calc
    K ≤ Fintype.card A * (Fintype.card A - 2) := h.cost_le_order_mul
    _ ≤ Fintype.card A * Fintype.card A :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = (Fintype.card A) ^ 2 := by rw [pow_two]

open scoped Classical in
/-- Any finite sequence of leaf and isolated-vertex deletions preserves every
sharp superlinear power law, including its leading coefficient. -/
theorem PeelsTo.power_iff {A B : Type u} {H : SimpleGraph A}
    {J : SimpleGraph B} {K : ℕ} (h : PeelsTo H J K) {a c : ℝ}
    (ha : 1 < a) (hc : c ≠ 0) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n => c * (n : ℝ) ^ a) ↔
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n J : ℝ))
        (fun n => c * (n : ℝ) ^ a) := by
  exact power_iff_of_linear_gap_ne_zero
    (fun n => extremalNumber n J) (fun n => extremalNumber n H) K
    (h.extremal_bounds) ha hc


open scoped Classical in
/-- No peeling can remove a vertex belonging to an induced subgraph of
minimum degree at least two: every such graph remains induced in the result. -/
theorem PeelsTo.preserve_min_degree_two
    {A B W : Type u} [Fintype W] {H : SimpleGraph A} {J : SimpleGraph B}
    {K : SimpleGraph W} {C : ℕ} (h : PeelsTo H J C)
    (hK : ∀ w, 2 ≤ K.degree w) : K ⊴ H → K ⊴ J := by
  classical
  induction h with
  | refl H => exact id
  | step H x hx tail ih =>
      rintro ⟨f⟩
      have hne : ∀ w, f w ≠ x := by
        intro w hw
        have hdeg := f.toCopy.degree_le w
        change K.degree w ≤ H.degree (f w) at hdeg
        rw [hw] at hdeg
        have hk := hK w
        omega
      let g : K ↪g deleteVertex H x := {
        toFun := fun w => ⟨f w, hne w⟩
        inj' := by
          intro a b hab
          apply f.injective
          exact congrArg Subtype.val hab
        map_rel_iff' := by
          intro a b
          exact f.map_adj_iff }
      exact ih ⟨g⟩


set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- Repeated peeling terminates at a finite graph of minimum degree at least
2 (or the empty graph).  The surviving graph is induced in the original. -/
theorem exists_terminal_peeling {U : Type u} [Fintype U] (H : SimpleGraph U) :
    ∃ (W : Type u) (inst : Fintype W) (J : SimpleGraph W) (C : ℕ),
      letI : Fintype W := inst
      PeelsTo H J C ∧ ∀ w, 2 ≤ J.degree w := by
  classical
  have aux : ∀ m : ℕ, ∀ (A : Type u) [Fintype A] (F : SimpleGraph A),
      Fintype.card A = m →
      ∃ (W : Type u) (inst : Fintype W) (J : SimpleGraph W) (C : ℕ),
        letI : Fintype W := inst
        PeelsTo F J C ∧ ∀ w, 2 ≤ J.degree w := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A _ F hm
      by_cases hlow : ∃ x, F.degree x ≤ 1
      · obtain ⟨x, hx⟩ := hlow
        let B : Type u := {y : A // y ≠ x}
        have hB : Fintype.card B + 1 = Fintype.card A := by
          change Fintype.card {y : A // y ≠ x} + 1 = Fintype.card A
          rw [← Fintype.card_option]
          exact Fintype.card_congr (Equiv.optionSubtypeNe x)
        have hsmall : Fintype.card B < m := by omega
        obtain ⟨W, instW, J, C, htail, hmin⟩ :=
          ih (Fintype.card B) hsmall B (deleteVertex F x) rfl
        refine ⟨W, instW, J, (Fintype.card A - 2) + C, ?_, hmin⟩
        exact PeelsTo.step F x hx htail
      · refine ⟨A, inferInstance, F, 0, PeelsTo.refl F, ?_⟩
        intro x
        have hx : ¬F.degree x ≤ 1 := fun h => hlow ⟨x, h⟩
        omega
  exact aux (Fintype.card U) U H rfl


open scoped Classical in
/-- The union of two induced subgraphs of minimum degree at least two again
has minimum degree at least two. -/
theorem min_degree_two_induce_union {U : Type u} [Fintype U] (H : SimpleGraph U)
    (S T : Set U)
    (hS : ∀ v : S, 2 ≤ (H.induce S).degree v)
    (hT : ∀ v : T, 2 ≤ (H.induce T).degree v) :
    ∀ v : ↥(S ∪ T), 2 ≤ (H.induce (S ∪ T)).degree v := by
  classical
  intro v
  rcases v.property with hv | hv
  · let w : S := ⟨v, hv⟩
    let f : H.induce S ↪g H.induce (S ∪ T) :=
      H.induceHomOfLE Set.subset_union_left
    have hd := f.toCopy.degree_le w
    change (H.induce S).degree w ≤ (H.induce (S ∪ T)).degree v at hd
    exact (hS w).trans hd
  · let w : T := ⟨v, hv⟩
    let f : H.induce T ↪g H.induce (S ∪ T) :=
      H.induceHomOfLE Set.subset_union_right
    have hd := f.toCopy.degree_le w
    change (H.induce T).degree w ≤ (H.induce (S ∪ T)).degree v at hd
    exact (hT w).trans hd

open scoped Classical in
/-- The (possibly empty) maximal induced subgraph of minimum degree at least
2, specified as a vertex set. -/
noncomputable def IsTwoCore {U : Type u} [Fintype U] (H : SimpleGraph U) (S : Set U) : Prop :=
  (∀ v : S, 2 ≤ (H.induce S).degree v) ∧
  ∀ T : Set U, (∀ v : T, 2 ≤ (H.induce T).degree v) → T ⊆ S

/-- The maximal 2-core vertex set, when it exists, is unique. -/
theorem IsTwoCore.unique {U : Type u} [Fintype U] {H : SimpleGraph U} {S T : Set U}
    (hS : IsTwoCore H S) (hT : IsTwoCore H T) : S = T := by
  exact Set.Subset.antisymm (hT.2 S hS.1) (hS.2 T hT.1)


set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- Every finite graph has a unique maximal 2-core, obtained by peeling, and
its extremal number differs from that of the original graph by a linear term. -/
theorem exists_two_core_extremal_bound {U : Type u} [Fintype U] (H : SimpleGraph U) :
    ∃ (S : Set U) (C : ℕ), IsTwoCore H S ∧
      C ≤ Fintype.card U * (Fintype.card U - 2) ∧
      ∀ n : ℕ, extremalNumber n (H.induce S) ≤ extremalNumber n H ∧
        extremalNumber n H ≤ extremalNumber n (H.induce S) + C * n := by
  classical
  obtain ⟨W, instW, J, C, hpeel, hmin⟩ := exists_terminal_peeling H
  let : Fintype W := instW
  obtain ⟨S, ⟨e⟩⟩ := isIndContained_iff_exists_iso_induce.mp hpeel.induced
  have hS : ∀ v : S, 2 ≤ (H.induce S).degree v := by
    intro v
    have hv : 2 ≤ (H.induce S).degree (e (e.symm v)) := by
      rw [e.degree_eq]
      exact hmin (e.symm v)
    simpa using hv
  have hmax : ∀ T : Set U, (∀ v : T, 2 ≤ (H.induce T).degree v) → T ⊆ S := by
    intro T hT
    have hUnion := min_degree_two_induce_union H S T hS hT
    have hKJ : H.induce (S ∪ T) ⊴ J :=
      hpeel.preserve_min_degree_two hUnion ⟨SimpleGraph.Embedding.induce (S ∪ T)⟩
    obtain ⟨f⟩ := hKJ
    have hcard : Fintype.card ↥(S ∪ T) ≤ Fintype.card W :=
      Fintype.card_le_of_embedding f.toEmbedding
    have hcard' : Fintype.card W = Fintype.card S := Fintype.card_congr e.toEquiv
    have hncard : (S ∪ T).ncard ≤ S.ncard := by
      have h := hcard.trans hcard'.le
      simpa only [Set.fintypeCard_eq_ncard] using h
    have heq : S = S ∪ T := Set.eq_of_subset_of_ncard_le Set.subset_union_left hncard
    intro v hv
    have hv' : v ∈ S ∪ T := Or.inr hv
    rwa [← heq] at hv'
  refine ⟨S, C, ⟨hS, hmax⟩, hpeel.cost_le_order_mul, ?_⟩
  intro n
  have hp := hpeel.extremal_bounds n
  rw [extremalNumber_congr_right e] at hp
  exact hp



/-- The 2-core vertex set exists and is unique. -/
theorem exists_unique_two_core {U : Type u} [Fintype U] (H : SimpleGraph U) :
    ∃! S : Set U, IsTwoCore H S := by
  obtain ⟨S, C, hS, hC, hbound⟩ := exists_two_core_extremal_bound H
  exact ⟨S, hS, fun T hT => hT.unique hS⟩

open scoped Classical in
/-- The explicit linear-gap conclusion applies to the unique 2-core,
irrespective of the order in which vertices were peeled. -/
theorem two_core_extremal_bounds {U : Type u} [Fintype U] (H : SimpleGraph U)
    (S : Set U) (hS : IsTwoCore H S) (n : ℕ) :
    extremalNumber n (H.induce S) ≤ extremalNumber n H ∧
    extremalNumber n H ≤ extremalNumber n (H.induce S) +
      (Fintype.card U * (Fintype.card U - 2)) * n := by
  obtain ⟨T, C, hT, hC, hbound⟩ := exists_two_core_extremal_bound H
  have heq : S = T := hS.unique hT
  subst T
  have hb := hbound n
  have hm := Nat.mul_le_mul_right n hC
  exact ⟨hb.1, by omega⟩


open scoped Classical in
/-- A graph and its 2-core are asymptotically equivalent whenever the core's
extremal-number sequence is superlinear, independently of any power-law form. -/
theorem two_core_equivalent_of_superlinear {U : Type u} [Fintype U]
    (H : SimpleGraph U) (S : Set U) (hS : IsTwoCore H S)
    (hsuper : (fun n : ℕ => (n : ℝ)) =o[atTop]
      (fun n => (extremalNumber n (H.induce S) : ℝ))) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n => (extremalNumber n (H.induce S) : ℝ)) := by
  exact equivalent_of_linear_gap_superlinear
    (fun n => extremalNumber n (H.induce S)) (fun n => extremalNumber n H)
    (Fintype.card U * (Fintype.card U - 2)) (two_core_extremal_bounds H S hS) hsuper


open scoped Classical in
/-- Superlinear growth of the original extremal number also implies direct
equivalence with the 2-core's extremal number. -/
theorem two_core_equivalent_of_original_superlinear {U : Type u} [Fintype U]
    (H : SimpleGraph U) (S : Set U) (hS : IsTwoCore H S)
    (hsuper : (fun n : ℕ => (n : ℝ)) =o[atTop]
      (fun n => (extremalNumber n H : ℝ))) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n => (extremalNumber n (H.induce S) : ℝ)) := by
  exact equivalent_of_linear_gap_superlinear_right
    (fun n => extremalNumber n (H.induce S)) (fun n => extremalNumber n H)
    (Fintype.card U * (Fintype.card U - 2)) (two_core_extremal_bounds H S hS) hsuper

open scoped Classical in
/-- A finite graph and its (possibly empty) 2-core have the same sharp power
asymptotics above exponent one, with the same leading constant, in both
directions. -/
theorem two_core_power_iff {U : Type u} [Fintype U] (H : SimpleGraph U)
    (S : Set U) (hS : IsTwoCore H S) {a c : ℝ} (ha : 1 < a) (hc : c ≠ 0) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n => c * (n : ℝ) ^ a) ↔
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n (H.induce S) : ℝ))
        (fun n => c * (n : ℝ) ^ a) := by
  exact power_iff_of_linear_gap_ne_zero
    (fun n => extremalNumber n (H.induce S)) (fun n => extremalNumber n H)
    (Fintype.card U * (Fintype.card U - 2)) (two_core_extremal_bounds H S hS) ha hc


namespace Examples

/-- A triangle with one attached leaf.  This tests an attached, rather than
merely disjoint, leaf. -/
def paw : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧
    ((a.val < 3 ∧ b.val < 3) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0))
  symm.symm := by
    intro a b h
    rcases h with ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    tauto
  loopless.irrefl := by
    intro a h
    exact h.1 rfl

instance : DecidableRel paw.Adj := fun a b => by
  change Decidable (a ≠ b ∧
    ((a.val < 3 ∧ b.val < 3) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)))
  infer_instance

/-- The pendant vertex is adjacent to the triangle and has degree exactly one. -/
theorem paw_attached_leaf : paw.Adj 3 0 ∧ paw.Adj 0 1 ∧ paw.Adj 1 2 ∧
    paw.Adj 2 0 ∧ paw.degree 3 = 1 := by
  decide

open scoped Classical in
/-- The general estimate specializes to an actual attached leaf. -/
theorem paw_extremal_bounds (n : ℕ) :
    extremalNumber n (deleteVertex paw 3) ≤ extremalNumber n paw ∧
    extremalNumber n paw ≤ extremalNumber n (deleteVertex paw 3) + 2 * n := by
  have hx : paw.degree 3 ≤ 1 := paw_attached_leaf.2.2.2.2.le
  simpa using extremal_delete_bounds paw 3 hx n


/-- Deleting the leaf from the paw leaves a triangle, on the induced subtype. -/
theorem paw_deleted_eq_top : deleteVertex paw 3 = ⊤ := by
  ext a b
  have ha : a.val.val < 3 := Fin.val_lt_last a.property
  have hb : b.val.val < 3 := Fin.val_lt_last b.property
  change (a.val ≠ b.val ∧
    ((a.val.val < 3 ∧ b.val.val < 3) ∨
      (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0))) ↔ a ≠ b
  constructor
  · intro h he
    exact h.1 (congrArg Subtype.val he)
  · intro h
    refine ⟨fun he => h (Subtype.ext he), Or.inl ⟨ha, hb⟩⟩

/-- The induced graph is the usual complete graph on three vertices. -/
def paw_deleted_iso_triangle : deleteVertex paw 3 ≃g completeGraph (Fin 3) := by
  rw [paw_deleted_eq_top]
  exact SimpleGraph.Iso.completeGraph (finSuccAboveEquiv (3 : Fin 4)).symm

/-- In particular, the triangle and the triangle with an attached leaf have
the same extremal number up to `2n`. -/
theorem paw_triangle_extremal_bounds (n : ℕ) :
    extremalNumber n (completeGraph (Fin 3)) ≤ extremalNumber n paw ∧
    extremalNumber n paw ≤ extremalNumber n (completeGraph (Fin 3)) + 2 * n := by
  have h := paw_extremal_bounds n
  rw [extremalNumber_congr_right paw_deleted_iso_triangle] at h
  exact h


/-- All three vertices of the triangle have degree two. -/
theorem triangle_min_degree : ∀ v : Fin 3, 2 ≤ (completeGraph (Fin 3)).degree v := by
  decide

open scoped Classical in
/-- In the attached-leaf example, the 2-core is precisely the triangle. -/
theorem paw_two_core : IsTwoCore paw {v | v ≠ (3 : Fin 4)} := by
  constructor
  · intro v
    have hv := triangle_min_degree (paw_deleted_iso_triangle v)
    have he := paw_deleted_iso_triangle.degree_eq v
    change (completeGraph (Fin 3)).degree (paw_deleted_iso_triangle v) =
      (deleteVertex paw 3).degree v at he
    rw [he] at hv
    simp only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at hv ⊢
    exact hv
  · intro T hT v hv
    change v ≠ 3
    intro he
    subst v
    let z : T := ⟨3, hv⟩
    have hd := (SimpleGraph.Embedding.induce (G := paw) T).toCopy.degree_le z
    change (paw.induce T).degree z ≤ paw.degree 3 at hd
    have hm := hT z
    have hp := paw_attached_leaf.2.2.2.2
    simp only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at hd hm hp
    omega

/-- The attached leaf does not change a superlinear equivalent power law. -/
theorem paw_triangle_power_iff {a c : ℝ} (ha : 1 < a) (hc : c ≠ 0) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n paw : ℝ))
        (fun n => c * (n : ℝ) ^ a) ↔
    Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n (completeGraph (Fin 3)) : ℝ))
        (fun n => c * (n : ℝ) ^ a) := by
  exact power_iff_of_linear_gap_ne_zero
    (fun n => extremalNumber n (completeGraph (Fin 3)))
    (fun n => extremalNumber n paw) 2 paw_triangle_extremal_bounds ha hc



open scoped Classical in
/-- Deleting an isolated vertex is also covered; the forbidden graph may even
have no edges. -/
theorem edgeless_peel_bounds (n : ℕ) :
    extremalNumber n (deleteVertex (⊥ : SimpleGraph (Fin 3)) 2) ≤
        extremalNumber n (⊥ : SimpleGraph (Fin 3)) ∧
    extremalNumber n (⊥ : SimpleGraph (Fin 3)) ≤
      extremalNumber n (deleteVertex (⊥ : SimpleGraph (Fin 3)) 2) + n := by
  have h := extremal_delete_bounds (⊥ : SimpleGraph (Fin 3)) 2 (by
    rw [← card_neighborFinset_eq_degree, neighborFinset_bot]
    simp) n
  simpa using h

open scoped Classical in
/-- Regression test for isolated vertices: the extremal sequence need not be
monotone in the host order, even for a fixed finite forbidden graph. -/
theorem isolated_vertices_can_break_monotonicity :
    ¬ Monotone (fun n => extremalNumber n (⊥ : SimpleGraph (Fin 3))) := by
  classical
  have hfree : (⊥ : SimpleGraph (Fin 3)).Free (⊤ : SimpleGraph (Fin 2)) := by
    rintro ⟨f⟩
    have h := Fintype.card_le_of_embedding f.toEmbedding
    simp at h
  have hlo : 1 ≤ extremalNumber 2 (⊥ : SimpleGraph (Fin 3)) := by
    have h := card_edgeFinset_le_extremalNumber hfree
    have hedge : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    simp only [hedge, Fintype.card_fin] at h
    exact h
  have hzero : extremalNumber 3 (⊥ : SimpleGraph (Fin 3)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    have h := extremalNumber_le_iff (V := Fin 3) (⊥ : SimpleGraph (Fin 3)) 0
    simp only [Fintype.card_fin] at h
    apply h.mpr
    intro G _ hG
    have hcopy : (⊥ : SimpleGraph (Fin 3)) ⊑ G :=
      bot_isContained_iff_card_le.mpr (by simp)
    exact (hG hcopy).elim
  intro hmono
  have h := hmono (show 2 ≤ 3 by decide)
  change extremalNumber 2 (⊥ : SimpleGraph (Fin 3)) ≤
    extremalNumber 3 (⊥ : SimpleGraph (Fin 3)) at h
  rw [hzero] at h
  omega

end Examples

end LeafPeeling



/-! The following compile-time checks audit the foundational dependencies of
    the main results.  No theorem depends on an admitted or custom axiom. -/

/-- info: 'LeafPeeling.extremal_delete_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.extremal_delete_bounds

/-- info: 'LeafPeeling.extremal_delete_bounds_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.extremal_delete_bounds_order

/-- info: 'LeafPeeling.extremal_delete_power_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.extremal_delete_power_iff

/-- info: 'LeafPeeling.PeelsTo.extremal_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.PeelsTo.extremal_bounds

/-- info: 'LeafPeeling.PeelsTo.cost_le_order_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.PeelsTo.cost_le_order_mul

/-- info: 'LeafPeeling.PeelsTo.power_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.PeelsTo.power_iff

/-- info: 'LeafPeeling.exists_unique_two_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.exists_unique_two_core

/-- info: 'LeafPeeling.two_core_extremal_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.two_core_extremal_bounds

/-- info: 'LeafPeeling.two_core_power_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.two_core_power_iff

/-- info: 'LeafPeeling.two_core_equivalent_of_original_superlinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.two_core_equivalent_of_original_superlinear

/-- info: 'LeafPeeling.Examples.paw_two_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.Examples.paw_two_core

/-- info: 'LeafPeeling.Examples.paw_triangle_extremal_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.Examples.paw_triangle_extremal_bounds

/-- info: 'LeafPeeling.Examples.edgeless_peel_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeafPeeling.Examples.edgeless_peel_bounds
