import Submission.Merge

/-!
# Rooted forest supports and the missing leaf

A witness for `rootedSupport G T r x s` is an injective homomorphism, not necessarily an
induced embedding. Its root has image `x` and all its other images belong to `s`.
-/

open Finset SimpleGraph
noncomputable section
namespace ESscore

universe u
variable {m : ℕ} {α : Type u}

/-- Copies of the guest with prescribed root image and allowed nonroot images. -/
def rootedSupport (G : SimpleGraph (V m)) (T : SimpleGraph α) (r : α) : Pred m :=
  fun x s ↦ ∃ f : T.Copy G, f r = x ∧ ∀ a, a ≠ r → f a ∈ s

lemma rootedSupport_mono (G : SimpleGraph (V m)) (T : SimpleGraph α) (r : α) (x : V m) :
    Monotone (rootedSupport G T r x) := by
  intro s t hst
  rintro ⟨f, hf, hs⟩
  exact ⟨f, hf, fun a ha ↦ hst (hs a ha)⟩

/-- The support condition for hanging the root of `A` below a new parent. -/
private def hang (G : SimpleGraph (V m)) (A : Pred m) : Pred m :=
  fun x s ↦ ∃ y ∈ s, G.Adj x y ∧ A y (s.erase y)

private lemma hang_mono (G : SimpleGraph (V m)) (A : Pred m) (hA : ∀ x, Monotone (A x))
    (x : V m) : Monotone (hang G A x) := by
  intro s t hst
  rintro ⟨y, hy, hxy, ha⟩
  exact ⟨y, hst hy, hxy, hA y (erase_subset_erase y hst) ha⟩

/-- Paste copies on the two sides of a partition, checking only disjointness and cross edges. -/
private lemma paste_copies {β : Type*} {G : SimpleGraph β} {T : SimpleGraph α} (U : Set α)
    (L : (T.induce U).Copy G) (R : (T.induce Uᶜ).Copy G)
    (apart : ∀ i j, L i ≠ R j)
    (cross : ∀ (i : U) (j : ↥(Uᶜ : Set α)), T.Adj i j → G.Adj (L i) (R j)) :
    ∃ f : T.Copy G, (∀ i : U, f i = L i) ∧ (∀ j : ↥(Uᶜ : Set α), f j = R j) := by
  classical
  let f (v : α) := if hv : v ∈ U then L ⟨v, hv⟩ else R ⟨v, hv⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · have h : L ⟨i, hi⟩ = L ⟨j, hj⟩ := by simpa [f, hi, hj] using hij
      exact congrArg Subtype.val (L.injective h)
    · exact (apart ⟨i, hi⟩ ⟨j, hj⟩ (by simpa [f, hi, hj] using hij)).elim
    · exact (apart ⟨j, hj⟩ ⟨i, hi⟩ (by simpa [f, hi, hj] using hij.symm)).elim
    · have h : R ⟨i, hi⟩ = R ⟨j, hj⟩ := by simpa [f, hi, hj] using hij
      exact congrArg Subtype.val (R.injective h)
  have hmap {i j : α} (hij : T.Adj i j) : G.Adj (f i) (f j) := by
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp only [f, hi, hj, dif_pos]
    · exact L.toHom.map_adj (v := ⟨i, hi⟩) (w := ⟨j, hj⟩) hij
    · exact cross ⟨i, hi⟩ ⟨j, hj⟩ hij
    · exact (cross ⟨j, hj⟩ ⟨i, hi⟩ hij.symm).symm
    · exact R.toHom.map_adj (v := ⟨i, hi⟩) (w := ⟨j, hj⟩) hij
  refine ⟨⟨⟨f, hmap⟩, hinj⟩, ?_, ?_⟩
  · intro i
    exact dif_pos i.property
  · intro j
    exact dif_neg j.property

/-- In a nontrivial forest we can split off a nonempty side `U` not containing `r`, with
at most one cross edge, ending at `b` on that side and at `r` on the other. -/
private lemma exists_branch [Nontrivial α] {T : SimpleGraph α} (hT : T.IsAcyclic) (r : α) :
    ∃ (b : α) (U : Set α), b ∈ U ∧ r ∉ U ∧
      ∀ ⦃i j : α⦄, i ∈ U → j ∉ U → T.Adj i j → i = b ∧ j = r := by
  classical
  by_cases hn : ∃ b, T.Adj b r
  · obtain ⟨b, hbr⟩ := hn
    let D := T.deleteEdges {s(b, r)}
    let U : Set α := {v | D.Reachable b v}
    have hb : b ∈ U := Reachable.refl b
    have hr : r ∉ U := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT hbr)
    refine ⟨b, U, hb, hr, ?_⟩
    intro i j hi hj hij
    have he : s(i, j) = s(b, r) := by
      by_contra hne
      have hd : D.Adj i j := deleteEdges_adj.mpr ⟨hij, hne⟩
      exact hj ((show D.Reachable b i from hi).trans hd.reachable)
    rcases Sym2.eq_iff.mp he with h | ⟨hi', _⟩
    · exact h
    · exact (hr (hi' ▸ hi)).elim
  · obtain ⟨b, hb⟩ := exists_ne r
    refine ⟨b, {r}ᶜ, hb, by simp, ?_⟩
    intro i j _ hj hij
    have he : j = r := by simpa using hj
    exact (hn ⟨i, he ▸ hij⟩).elim

/-- The merge across a cut uses the whole hanging branch in `s` and the nonroot part of
its complement in `t`. Thus the only possible cross edge is already accounted for. -/
private lemma join_branch {G : SimpleGraph (V m)} {T : SimpleGraph α} {U : Set α}
    (b : U) (r : ↥(Uᶜ : Set α))
    (cut : ∀ ⦃i j : α⦄, i ∈ U → j ∉ U → T.Adj i j → i = b.val ∧ j = r.val)
    {x : V m} {s t : Finset (V m)} (hxs : x ∉ s) (_hxt : x ∉ t) (hd : Disjoint s t)
    (ha : hang G (rootedSupport G (T.induce U) b) x s)
    (hc : rootedSupport G (T.induce Uᶜ) r x t) : rootedSupport G T r.val x (s ∪ t) := by
  rcases ha with ⟨y, hy, hxy, f, hfb, hfs⟩
  rcases hc with ⟨g, hgr, hgt⟩
  have hf (i : U) : f i ∈ s := by
    by_cases hi : i = b
    · simpa only [hi, hfb] using hy
    · exact mem_of_mem_erase (hfs i hi)
  have apart (i : U) (j : ↥(Uᶜ : Set α)) : f i ≠ g j := by
    intro he
    have hs : g j ∈ s := he ▸ hf i
    by_cases hj : j = r
    · exact hxs (by simpa only [hj, hgr] using hs)
    · exact (Finset.disjoint_left.mp hd) hs (hgt j hj)
  have cross (i : U) (j : ↥(Uᶜ : Set α)) (h : T.Adj i j) : G.Adj (f i) (g j) := by
    obtain ⟨hi, hj⟩ := cut i.property j.property h
    rw [show i = b from Subtype.ext hi, show j = r from Subtype.ext hj, hfb, hgr]
    exact hxy.symm
  obtain ⟨F, hL, hR⟩ := paste_copies U f g apart cross
  refine ⟨F, (hR r).trans hgr, ?_⟩
  intro v hv
  by_cases h : v ∈ U
  · rw [hL ⟨v, h⟩]
    exact mem_union_left _ (hf _)
  · rw [hR ⟨v, h⟩]
    exact mem_union_right _ (hgt _ (fun eq ↦ hv (congrArg Subtype.val eq)))

private def constCopy {β : Type*} [Subsingleton α] (T : SimpleGraph α) (G : SimpleGraph β)
    (x : β) : T.Copy G :=
  ⟨⟨fun _ ↦ x, fun {a b} h ↦ (h.ne (Subsingleton.elim a b)).elim⟩,
    fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- If all edges incident with `leaf` go to `p`, a copy of the rest of the guest rooted
at `x`, avoiding its neighbor `y`, extends to a full copy by sending `leaf` to `y`.
Consequently there is no such rooted support when the full guest is absent. -/
theorem missing_leaf_exclusion (G : SimpleGraph (V m)) (T : SimpleGraph α) (leaf : α)
    (p : ↥({leaf}ᶜ : Set α)) (only_adj : ∀ a, T.Adj leaf a → a = p.val)
    (habs : ¬ T.IsContained G) :
    ∀ x y, G.Adj x y → ∀ s, x ∉ s → y ∉ s → ¬ rootedSupport G (T.induce {leaf}ᶜ) p x s := by
  intro x y hxy s _hxs hys
  rintro ⟨g, hgp, hgs⟩
  let f := constCopy (T.induce ({leaf} : Set α)) G y
  have apart (i : ↥({leaf} : Set α)) (j : ↥({leaf}ᶜ : Set α)) : f i ≠ g j := by
    change y ≠ g j
    by_cases hj : j = p
    · rw [hj, hgp]
      exact hxy.ne.symm
    · intro he
      exact hys (he.symm ▸ hgs j hj)
  have cross (i : ↥({leaf} : Set α)) (j : ↥({leaf}ᶜ : Set α)) (hij : T.Adj i j) :
      G.Adj (f i) (g j) := by
    have hi : i.val = leaf := i.property
    have ha : T.Adj leaf j := by simpa only [hi] using hij
    have hj : j = p := Subtype.ext (only_adj j ha)
    rw [hj, hgp]
    exact hxy.symm
  obtain ⟨F, _, _⟩ := paste_copies {leaf} f g apart cross
  exact habs ⟨F⟩

section Cost
variable (G : SimpleGraph (V m))
variable (parent_rule : ∀ (A B : Pred m), (∀ x, Monotone (A x)) →
  (∀ {x : V m} {s : Finset (V m)}, x ∉ s → ∀ {z}, z ∈ s → G.Adj x z → A z (s.erase z) → B x s) →
    cost G B ≤ cost G A + Fintype.card (Ω m))
include parent_rule

/-- The rooted support of a forest costs at most one permutation mass per nonroot vertex.
The forest formulation makes both sides of the induction immediate induced subforests. -/
theorem cost_rooted_forest [Fintype α] (T : SimpleGraph α) (hT : T.IsAcyclic) (r : α) :
    cost G (rootedSupport G T r) ≤ (Fintype.card α - 1) * Fintype.card (Ω m) := by
  classical
  induction hn : Fintype.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    rcases subsingleton_or_nontrivial α with hs | hnt
    · have hp (x : V m) (s : Finset (V m)) : rootedSupport G T r x s :=
        ⟨constCopy T G x, rfl, fun i hi ↦ (hi (Subsingleton.elim i r)).elim⟩
      simp [cost, wait, hp]
    · obtain ⟨b, U, hb, hr, cut⟩ := exists_branch hT r
      let b' : U := ⟨b, hb⟩
      let r' : ↥(Uᶜ : Set α) := ⟨r, hr⟩
      let A := rootedSupport G (T.induce U) b'
      let C := rootedSupport G (T.induce Uᶜ) r'
      have hA : ∀ x, Monotone (A x) := rootedSupport_mono G _ _
      have hC : ∀ x, Monotone (C x) := rootedSupport_mono G _ _
      have hU : Fintype.card U < n := hn ▸ Fintype.card_subtype_lt (p := (· ∈ U)) hr
      have hV : Fintype.card ↥(Uᶜ : Set α) < n := hn ▸
        Fintype.card_subtype_lt (p := (· ∈ Uᶜ)) (x := b) (fun h ↦ h hb)
      have ha : cost G A ≤ (Fintype.card U - 1) * Fintype.card (Ω m) :=
        ih (Fintype.card U) hU (T.induce U) (hT.induce U) b' rfl
      have hc : cost G C ≤ (Fintype.card ↥(Uᶜ : Set α) - 1) * Fintype.card (Ω m) :=
        ih (Fintype.card ↥(Uᶜ : Set α)) hV (T.induce Uᶜ) (hT.induce Uᶜ) r' rfl
      have hhang : cost G (hang G A) ≤ cost G A + Fintype.card (Ω m) :=
        parent_rule A (hang G A) hA (by
          intro x s _ z hz hxy haz
          exact ⟨z, hz, hxy, haz⟩)
      have hsize : Fintype.card U - 1 + 1 + (Fintype.card ↥(Uᶜ : Set α) - 1) = n - 1 := by
        have := Fintype.card_compl_set U
        omega
      calc
        cost G (rootedSupport G T r) ≤ cost G (hang G A) + cost G C :=
          cost_merge G _ _ _ (hang_mono G A hA) hC (rootedSupport_mono G T r)
            (join_branch b' r' cut)
        _ ≤ ((Fintype.card U - 1) * Fintype.card (Ω m) + Fintype.card (Ω m)) +
            (Fintype.card ↥(Uᶜ : Set α) - 1) * Fintype.card (Ω m) := by omega
        _ = (n - 1) * Fintype.card (Ω m) := by
          simpa only [Nat.add_mul, Nat.one_mul] using congrArg (· * Fintype.card (Ω m)) hsize

/-- In particular the cost bound holds for a tree rooted at any prescribed vertex. -/
theorem cost_rooted_tree [Fintype α] (T : SimpleGraph α) (hT : T.IsTree) (r : α) :
    cost G (rootedSupport G T r) ≤ (Fintype.card α - 1) * Fintype.card (Ω m) :=
  cost_rooted_forest G parent_rule T hT.isAcyclic r

/-- For a missing tree on `k + 1` vertices, take the support of the tree with a leaf
deleted, rooted at that leaf's unique neighbor. -/
theorem tree_exclusion_of_card [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card α = k + 1) (T : SimpleGraph α) (hT : T.IsTree)
    (habs : ¬ T.IsContained G) :
    ∃ P : Pred m, cost G P ≤ (k - 1) * Fintype.card (Ω m) ∧
      ∀ x y, G.Adj x y → ∀ s, x ∉ s → y ∉ s → ¬ P x s := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨leaf, hd⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hp, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
  let r : ↥({leaf}ᶜ : Set α) := ⟨p, hp.ne.symm⟩
  have ht : (T.induce {leaf}ᶜ).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hd, hT.isAcyclic.induce _⟩
  have hsize : Fintype.card ↥({leaf}ᶜ : Set α) = k := by
    rw [Fintype.card_compl_set, hcard, Fintype.card_unique (α := ↥({leaf} : Set α))]
    omega
  refine ⟨rootedSupport G (T.induce {leaf}ᶜ) r, ?_, missing_leaf_exclusion G T leaf r huniq habs⟩
  simpa only [hsize] using cost_rooted_tree G parent_rule (T.induce {leaf}ᶜ) ht r

/-- The `Fin (k + 1)` form for the density argument. -/
theorem tree_exclusion {k : ℕ} (hk : 1 ≤ k) (T : SimpleGraph (Fin (k + 1)))
    (hT : T.IsTree) (habs : ¬ T.IsContained G) :
    ∃ P : Pred m, cost G P ≤ (k - 1) * Fintype.card (Ω m) ∧
      ∀ x y, G.Adj x y → ∀ s, x ∉ s → y ∉ s → ¬ P x s :=
  tree_exclusion_of_card G parent_rule hk (Fintype.card_fin _) T hT habs

end Cost
end ESscore
