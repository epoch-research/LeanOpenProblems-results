import Submission.Erdos548CoreHighRootReduction

/-!
A standard rooted greedy tree embedding lemma and a useful consequence for
hypothetical counterexamples.  These are independently proved special cases;
they do not establish the unrestricted Erdős--Sós conjecture.
-/

open SimpleGraph Erdos548LeafExtension Erdos548CoreHighRootReduction
open scoped Classical

namespace Erdos548RootedGreedy

universe u v

/-- A tree on `n` vertices embeds at any prescribed host root when every
host vertex has degree at least `n-1`. -/
theorem rooted_tree_embedding (n : ℕ) :
    ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      [DecidableEq V] [DecidableEq W]
      (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
      (hcard : Fintype.card V = n) (hT : T.IsTree)
      (hdeg : ∀ w : W, n - 1 ≤ G.degree w)
      (root : V) (image : W), ∃ f : T.Copy G, f root = image := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V W instV instW instDV instDW T G instT instG hcard hT hdeg root image
    classical
    have hnpos : 0 < n := by
      have hh : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
      omega
    by_cases hsingle : n ≤ 1
    · haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let f : T.Copy G := {
        toHom := ⟨fun _ => image, by
          intro x y hxy
          exact (hxy.ne (Subsingleton.elim x y)).elim⟩
        injective' := by intro x y h; exact Subsingleton.elim x y }
      exact ⟨f, rfl⟩
    · haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l₁, l₂, hne, hdeg₁, hdeg₂⟩ := hT.exists_ne_and_degree_eq_one
      have hex : ∃ leaf : V, leaf ≠ root ∧ T.degree leaf = 1 := by
        by_cases hh : l₁ = root
        · exact ⟨l₂, by intro he; apply hne; exact hh.trans he.symm, hdeg₂⟩
        · exact ⟨l₁, hh, hdeg₁⟩
      obtain ⟨leaf, hleafroot, hleaf⟩ := hex
      obtain ⟨parent, hparent, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp hleaf
      let V' := {x : V // x ≠ leaf}
      let T' : SimpleGraph V' := withoutVertex T leaf
      let root' : V' := ⟨root, hleafroot.symm⟩
      let parent' : V' := ⟨parent, hparent.ne'⟩
      have hT' : T'.IsTree := by
        change (T.induce {leaf}ᶜ).IsTree
        exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hleaf,
          hT.isAcyclic.induce _⟩
      have hV' : Fintype.card V' + 1 = n := by
        dsimp [V']
        rw [Fintype.card_subtype_compl (fun x : V => x = leaf), Fintype.card_subtype_eq]
        omega
      have hdeg' : ∀ w : W, Fintype.card V' - 1 ≤ G.degree w := by
        intro w
        have hh := hdeg w
        omega
      obtain ⟨f, hfroot⟩ := ih (Fintype.card V') (by omega) T' G rfl hT' hdeg' root' image
      let N : Finset W := G.neighborFinset (f parent')
      let used : Finset W := N.filter fun x => ∃ z : V', f z = x
      let allImages : Finset W := Finset.univ.image f
      have hmem : f parent' ∈ allImages :=
        Finset.mem_image.mpr ⟨parent', Finset.mem_univ _, rfl⟩
      have husedsub : used ⊆ allImages.erase (f parent') := by
        intro x hx
        obtain ⟨hxN, z, hz⟩ := Finset.mem_filter.mp hx
        have hadj : G.Adj (f parent') x := (G.mem_neighborFinset (f parent') x).mp hxN
        exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩⟩
      have himages : allImages.card = Fintype.card V' := by
        dsimp [allImages]
        have hi : Function.Injective (fun z => f z) := f.injective
        simpa using Finset.card_image_of_injective Finset.univ hi
      have hused : used.card ≤ Fintype.card V' - 1 := by
        have hh := Finset.card_le_card husedsub
        rw [Finset.card_erase_of_mem hmem, himages] at hh
        exact hh
      have hN : N.card = G.degree (f parent') := G.card_neighborFinset_eq_degree _
      have hlt : used.card < N.card := by
        have hh := hdeg (f parent')
        rw [hN]
        omega
      obtain ⟨w, hwN, hwUsed⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hwAdj : G.Adj (f parent') w := (G.mem_neighborFinset (f parent') w).mp hwN
      have hwFree : ∀ z : V', f z ≠ w := by
        intro z hz
        apply hwUsed
        exact Finset.mem_filter.mpr ⟨hwN, ⟨z, hz⟩⟩
      refine ⟨extendCopy T G leaf parent hparent hunique f w hwAdj hwFree, ?_⟩
      simpa [root', hleafroot.symm] using hfroot

/-- A tree with `k` edges embeds if the host has minimum degree at least
`k-1` and at least one vertex of degree at least `k`. -/
theorem tree_contained_of_min_degree_and_high {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hmin : ∀ w : W, k-1 ≤ G.degree w)
    (hhigh : ∃ w : W, k ≤ G.degree w) : T.IsContained G := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨leaf, _, _, hleaf, _⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨parent, hparent, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp hleaf
  let V' := {x : V // x ≠ leaf}
  let T' : SimpleGraph V' := withoutVertex T leaf
  let parent' : V' := ⟨parent, hparent.ne'⟩
  have hT' : T'.IsTree := by
    change (T.induce {leaf}ᶜ).IsTree
    exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hleaf,
      hT.isAcyclic.induce _⟩
  have hV' : Fintype.card V' = k := by
    dsimp [V']
    rw [Fintype.card_subtype_compl (fun x : V => x = leaf), Fintype.card_subtype_eq]
    omega
  obtain ⟨w, hw⟩ := hhigh
  have hmin' : ∀ x : W, Fintype.card V' - 1 ≤ G.degree x := by
    intro x
    rw [hV']
    exact hmin x
  obtain ⟨f, hf⟩ := rooted_tree_embedding (Fintype.card V') T' G rfl hT' hmin' parent' w
  have hroot : k ≤ G.degree (f ⟨parent, hparent.ne'⟩) := by
    change k ≤ G.degree (f parent')
    rw [hf]
    exact hw
  exact high_root_partial_extends T G leaf parent hparent hunique k hcard f hroot

/-- Strict average degree above `k-1` supplies a vertex of degree at least `k`. -/
theorem exists_high_degree_of_dense {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hdense : (k-1) * Fintype.card W < 2 * G.edgeFinset.card) :
    ∃ w : W, k ≤ G.degree w := by
  classical
  by_contra hn
  push Not at hn
  have hsum : (∑ w : W, G.degree w) ≤ (k-1) * Fintype.card W := by
    calc
      (∑ w : W, G.degree w) ≤ ∑ _w : W, (k-1) := by
        apply Finset.sum_le_sum
        intro w hw
        have hh := hn w
        omega
      _ = (k-1) * Fintype.card W := by simp [mul_comm]
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- The usual strict Erdős--Sós conclusion under the additional minimum
    degree assumption `δ(G) ≥ k-1`. -/
theorem dense_min_degree_tree_contained {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hmin : ∀ w : W, k-1 ≤ G.degree w)
    (hdense : (k-1) * Fintype.card W < 2 * G.edgeFinset.card) : T.IsContained G :=
  tree_contained_of_min_degree_and_high T G k hk hcard hT hmin
    (exists_high_degree_of_dense G k hk hdense)

/-- Every hypothetical strict-density counterexample, including a critical
core, has a vertex of degree at most `k-2`. -/
theorem counterexample_has_low_degree {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k)
    (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hdense : (k-1) * Fintype.card W < 2 * G.edgeFinset.card)
    (hfree : ¬ T.IsContained G) : ∃ w : W, G.degree w ≤ k-2 := by
  classical
  by_contra hn
  push Not at hn
  have hmin : ∀ w : W, k-1 ≤ G.degree w := by
    intro w
    have hh := hn w
    omega
  exact hfree (dense_min_degree_tree_contained T G k (by omega) hcard hT hmin hdense)

/-- A target-free critical host has a vertex in the narrow degree window
`ceil(k/2) ≤ degree ≤ k-2`.  The incidence hypothesis is the usual
minimal-positive-surplus core condition. -/
theorem critical_counterexample_degree_window {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k)
    (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hdense : (k-1) * Fintype.card W < 2 * G.edgeFinset.card)
    (hinc : ∀ A : Finset W, A.Nonempty →
      (k-1) * A.card < 2 * (Erdos548CriticalCore.incident G.edgeFinset
        Sym2.toFinset Finset.univ A).card)
    (hfree : ¬ T.IsContained G) :
    ∃ w : W, (k+1)/2 ≤ G.degree w ∧ G.degree w ≤ k-2 := by
  classical
  obtain ⟨w, hw⟩ := counterexample_has_low_degree T G k hk hcard hT hdense hfree
  have hi : ∀ A : Finset W, A ⊆ Finset.univ → A.Nonempty →
      (k-1) * A.card < 2 * (Erdos548CriticalCore.incident G.edgeFinset
        Sym2.toFinset Finset.univ A).card := by
    intro A _ hne
    exact hinc A hne
  have hlo := Erdos548CriticalCore.critical_implies_min_degree G Finset.univ k
    (by omega) hi w (Finset.mem_univ w)
  have heq : (Finset.univ.filter (G.Adj w)).card = G.degree w := by
    rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  rw [heq] at hlo
  exact ⟨w, hlo, hw⟩

/-- Such a core cannot exist when `k≤3`; this is a consequence of the
restriction, not a proof for arbitrary `k`. -/
theorem critical_counterexample_requires_k_ge_four {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k)
    (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hdense : (k-1) * Fintype.card W < 2 * G.edgeFinset.card)
    (hinc : ∀ A : Finset W, A.Nonempty →
      (k-1) * A.card < 2 * (Erdos548CriticalCore.incident G.edgeFinset
        Sym2.toFinset Finset.univ A).card)
    (hfree : ¬ T.IsContained G) : 4 ≤ k := by
  obtain ⟨w, hlo, hhi⟩ := critical_counterexample_degree_window T G k hk hcard hT
    hdense hinc hfree
  omega

/-- The low-degree vertex and the strengthened singleton incidence inequality
bound the core surplus: every hypothetical target-free core with `k≥3` has
`2|E|-(k-1)|V| ≤ k-3`. -/
theorem critical_counterexample_surplus_bound {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k)
    (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (hdense : (k-1) * Fintype.card W < 2 * G.edgeFinset.card)
    (hinc : ∀ A : Finset W, A.Nonempty →
      (k-1) * Fintype.card W +
        2 * (Erdos548CriticalCore.incident G.edgeFinset Sym2.toFinset Finset.univ A).card ≥
          2 * G.edgeFinset.card + (k-1) * A.card)
    (hfree : ¬ T.IsContained G) :
    2 * G.edgeFinset.card - (k-1) * Fintype.card W ≤ k-3 := by
  classical
  obtain ⟨w, hw⟩ := counterexample_has_low_degree T G k (by omega) hcard hT hdense hfree
  have hi := hinc {w} (Finset.singleton_nonempty w)
  rw [Erdos548CriticalCore.incident_singleton_card G Finset.univ w (Finset.mem_univ w)] at hi
  have heq : (Finset.univ.filter (G.Adj w)).card = G.degree w := by
    rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  rw [heq] at hi
  simp only [Finset.card_singleton, Nat.mul_one] at hi
  omega

/-- For `k=4` a hypothetical trimmed core has surplus one and therefore odd
order.  This is a structural restriction, not an existence claim. -/
theorem critical_k4_counterexample_odd_order {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) (hT : T.IsTree)
    (hdense : 3 * Fintype.card W < 2 * G.edgeFinset.card)
    (hinc : ∀ A : Finset W, A.Nonempty →
      3 * Fintype.card W +
        2 * (Erdos548CriticalCore.incident G.edgeFinset Sym2.toFinset Finset.univ A).card ≥
          2 * G.edgeFinset.card + 3 * A.card)
    (hfree : ¬ T.IsContained G) : Fintype.card W % 2 = 1 := by
  have hsur := critical_counterexample_surplus_bound T G 4 (by omega) hcard hT hdense hinc hfree
  omega

#print axioms rooted_tree_embedding
#print axioms tree_contained_of_min_degree_and_high
#print axioms dense_min_degree_tree_contained
#print axioms counterexample_has_low_degree
#print axioms critical_counterexample_degree_window
#print axioms critical_counterexample_requires_k_ge_four
#print axioms critical_counterexample_surplus_bound
#print axioms critical_k4_counterexample_odd_order

end Erdos548RootedGreedy
