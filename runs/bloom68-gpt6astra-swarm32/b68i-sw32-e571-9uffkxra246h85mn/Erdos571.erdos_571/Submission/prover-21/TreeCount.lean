import FormalConjecturesUtil

/-! Lower bounds for the number of labelled copies of a finite tree. -/

set_option maxHeartbeats 800000
open Finset Fintype

namespace Erdos571
namespace TreeCounting

variable {U V : Type*} {T : SimpleGraph U} {G : SimpleGraph V}

/-- Extend an embedding across a vertex whose unique neighbour has already been embedded. -/
noncomputable def extendLeaf (v u : U) (hu : T.Adj v u)
    (huniq : ∀ x, T.Adj v x → x = u)
    (f : SimpleGraph.Copy (T.induce {v}ᶜ) G) (w : V)
    (hw : G.Adj (f ⟨u, by simpa using hu.ne.symm⟩) w)
    (hnew : ∀ x, f x ≠ w) : SimpleGraph.Copy T G := by
  classical
  let g : U → V := fun x => if hx : x = v then w else f ⟨x, by simpa using hx⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : x = v
    · subst x
      have hy : y ≠ v := hxy.ne.symm
      have hyu : y = u := huniq y hxy
      subst y
      simpa [g, hy] using hw.symm
    · by_cases hy : y = v
      · subst y
        have hxu : x = u := huniq x hxy.symm
        subst x
        simpa [g, hx] using hw
      · simpa [g, hx, hy] using
          (f.toHom.map_adj (show (T.induce {v}ᶜ).Adj
            ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩ from hxy))
  · intro x y hxy
    change g x = g y at hxy
    by_cases hx : x = v
    · by_cases hy : y = v
      · exact hx.trans hy.symm
      · simp only [g, dif_pos hx, dif_neg hy] at hxy
        exact (hnew ⟨y, by simpa using hy⟩ hxy.symm).elim
    · by_cases hy : y = v
      · simp only [g, dif_neg hx, dif_pos hy] at hxy
        exact (hnew ⟨x, by simpa using hx⟩ hxy).elim
      · simp only [g, dif_neg hx, dif_neg hy] at hxy
        exact congrArg Subtype.val (f.injective hxy)

@[simp] lemma extendLeaf_at_leaf (v u : U) (hu : T.Adj v u)
    (huniq : ∀ x, T.Adj v x → x = u)
    (f : SimpleGraph.Copy (T.induce {v}ᶜ) G) (w : V)
    (hw : G.Adj (f ⟨u, by simpa using hu.ne.symm⟩) w)
    (hnew : ∀ x, f x ≠ w) : extendLeaf v u hu huniq f w hw hnew v = w := by
  classical
  change (if h : v = v then w else f ⟨v, by simp_all⟩) = w
  exact dif_pos rfl

@[simp] lemma extendLeaf_at_other (v u : U) (hu : T.Adj v u)
    (huniq : ∀ x, T.Adj v x → x = u)
    (f : SimpleGraph.Copy (T.induce {v}ᶜ) G) (w : V)
    (hw : G.Adj (f ⟨u, by simpa using hu.ne.symm⟩) w)
    (hnew : ∀ x, f x ≠ w) (x : ({v}ᶜ : Set U)) :
    extendLeaf v u hu huniq f w hw hnew x = f x := by
  classical
  have hx : (x : U) ≠ v := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using x.property
  change (if h : (x : U) = v then w else f ⟨x, by simp⟩) = f x
  simp only [dif_neg hx]


section Finite

variable [Fintype U] [Fintype V]

open scoped Classical

/-- A minimum-degree bound gives many possible images for a new leaf. -/
lemma card_leaf_choices (v u : U) (hu : T.Adj v u)
    (f : SimpleGraph.Copy (T.induce {v}ᶜ) G) (d : ℕ)
    (hdeg : ∀ w, d + Fintype.card ({v}ᶜ : Set U) ≤ G.degree w) :
    d ≤ Fintype.card {w : V //
      G.Adj (f ⟨u, by simpa using hu.ne.symm⟩) w ∧ w ∉ Set.range f} := by
  classical
  let r : ({v}ᶜ : Set U) := ⟨u, by simpa using hu.ne.symm⟩
  rw [Fintype.card_of_subtype
    (G.neighborFinset (f r) \ Finset.univ.image f) (by intro w; simp [r])]
  have hs := Finset.le_card_sdiff (Finset.univ.image f) (G.neighborFinset (f r))
  rw [Finset.card_image_of_injective _ (show Function.Injective f from f.injective), Finset.card_univ,
    G.card_neighborFinset_eq_degree] at hs
  exact (Nat.le_sub_of_add_le (hdeg (f r))).trans hs

/-- Deleting a leaf reduces the labelled-copy count by at most the number of available
images of that leaf. -/
lemma leaf_copy_count_lower (v u : U) (hu : T.Adj v u)
    (huniq : ∀ x, T.Adj v x → x = u) (d : ℕ)
    (hdeg : ∀ w, d + Fintype.card ({v}ᶜ : Set U) ≤ G.degree w) :
    d * G.labelledCopyCount (T.induce {v}ᶜ) ≤ G.labelledCopyCount T := by
  classical
  let r : ({v}ᶜ : Set U) := ⟨u, by simpa using hu.ne.symm⟩
  let C : SimpleGraph.Copy (T.induce {v}ᶜ) G → Type _ := fun f =>
    {w : V // G.Adj (f r) w ∧ w ∉ Set.range f}
  let ext : (Σ f, C f) → SimpleGraph.Copy T G := fun fw =>
    extendLeaf v u hu huniq fw.1 fw.2.1 fw.2.2.1
      (fun x hx => fw.2.2.2 ⟨x, hx⟩)
  have hext : Function.Injective ext := by
    rintro ⟨f, w⟩ ⟨g, z⟩ h
    have hfg : f = g := by
      apply SimpleGraph.Copy.ext
      intro x
      have hx := congrArg (fun k : SimpleGraph.Copy T G => k x) h
      simpa [ext] using hx
    subst g
    have hwz : w = z := by
      apply Subtype.ext
      have hv := congrArg (fun k : SimpleGraph.Copy T G => k v) h
      simpa [ext] using hv
    exact congrArg (Sigma.mk f) hwz
  have hcard := Fintype.card_le_of_injective ext hext
  change Fintype.card (Σ f, C f) ≤ G.labelledCopyCount T at hcard
  apply le_trans _ hcard
  rw [Fintype.card_sigma]
  have hsum : ∑ _f : SimpleGraph.Copy (T.induce {v}ᶜ) G, d =
      d * G.labelledCopyCount (T.induce {v}ᶜ) := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.mul_comm]
    apply congrArg (d * ·)
    unfold SimpleGraph.labelledCopyCount
    exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  rw [← hsum]
  apply Finset.sum_le_sum
  intro f _
  exact card_leaf_choices v u hu f d hdeg


lemma singleton_copy_count_lower [Subsingleton U] [Nonempty U] :
    Fintype.card V ≤ G.labelledCopyCount T := by
  classical
  let e : V → SimpleGraph.Copy T G := fun w =>
    ⟨⟨fun _ => w, fun {x y} hxy => (hxy.ne (Subsingleton.elim x y)).elim⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩
  have he : Function.Injective e := by
    intro w z h
    let u : U := Classical.choice inferInstance
    exact congrArg (fun f : SimpleGraph.Copy T G => f u) h
  have hc := Fintype.card_le_of_injective e he
  have heq : G.labelledCopyCount T = Fintype.card (SimpleGraph.Copy T G) := by
    unfold SimpleGraph.labelledCopyCount
    exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  exact hc.trans_eq heq.symm

universe u

/-- Quantitative greedy embedding of a tree.  A fixed minimum-degree surplus is available
at every stage after deletion of a leaf. -/
lemma tree_copy_count_lower_aux (n : ℕ) :
    ∀ (U : Type u) [Fintype U] (T : SimpleGraph U), Fintype.card U = n →
      T.IsTree → ∀ d : ℕ, (∀ w, d + n ≤ G.degree w) →
      Fintype.card V * d ^ (n - 1) ≤ G.labelledCopyCount T := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ T hcard hT d hdeg
    rcases subsingleton_or_nontrivial U with hsub | hnon
    · have := hsub
      have : Nonempty U := hT.connected.nonempty
      have hn : n = 1 := by
        rw [← hcard, Fintype.card_eq_one_iff]
        exact ⟨Classical.choice inferInstance, fun _ => Subsingleton.elim _ _⟩
      simpa [hn] using (singleton_copy_count_lower (T := T) (G := G))
    · have := hnon
      have hn : 1 < n := by
        rw [← hcard]
        exact Fintype.one_lt_card_iff_nontrivial.mpr hnon
      obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      have hcard' : Fintype.card ({v}ᶜ : Set U) = n - 1 := by
        rw [Fintype.card_compl_set, hcard]
        simp
      have hT' : (T.induce {v}ᶜ).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
      have hdeg' : ∀ w, d + (n - 1) ≤ G.degree w :=
        fun w => (Nat.add_le_add_left (Nat.sub_le n 1) d).trans (hdeg w)
      have hrec := ih (n - 1) (by omega) ({v}ᶜ : Set U) (T.induce {v}ᶜ)
        hcard' hT' d hdeg'
      have hleaf := leaf_copy_count_lower v u hu huniq d (G := G)
        (fun w => by simpa only [hcard'] using hdeg' w)
      have he : n - 1 = (n - 1 - 1) + 1 := by omega
      calc
        Fintype.card V * d ^ (n - 1) =
            d * (Fintype.card V * d ^ (n - 1 - 1)) := by
          conv_lhs => rw [he, pow_succ]
          ring
        _ ≤ d * G.labelledCopyCount (T.induce {v}ᶜ) := Nat.mul_le_mul_left d hrec
        _ ≤ G.labelledCopyCount T := hleaf

/-- A host of minimum degree at least `d + |T|` contains at least
`|G| * d^(|T|-1)` labelled copies of a finite tree `T`. -/
lemma tree_copy_count_lower (hT : T.IsTree) (d : ℕ)
    (hdeg : ∀ w, d + Fintype.card U ≤ G.degree w) :
    Fintype.card V * d ^ (Fintype.card U - 1) ≤ G.labelledCopyCount T := by
  exact tree_copy_count_lower_aux (Fintype.card U) U T rfl hT d hdeg


/-- If there are more labelled copies than root assignments times `p`, some root
assignment supports more than `p` distinct copies.  This makes no claim about overlap
between the images of the nonroot vertices. -/
lemma exists_many_rooted_copies (R : Set U) (p : ℕ)
    (hc : Fintype.card V ^ Fintype.card R * p < G.labelledCopyCount T) :
    ∃ r : R → V,
      p < Fintype.card {f : SimpleGraph.Copy T G // (fun x : R => f x) = r} := by
  classical
  let rootMap : SimpleGraph.Copy T G → (R → V) := fun f x => f x
  have hc' : Fintype.card (R → V) * p < Fintype.card (SimpleGraph.Copy T G) := by
    rw [Fintype.card_fun]
    convert hc using 1
    unfold SimpleGraph.labelledCopyCount
    exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  obtain ⟨r, hr⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card rootMap hc'
  refine ⟨r, ?_⟩
  simpa only [Fintype.card_subtype] using hr

/-- The elementary counting step in the Bukh--Conlon finite-family upper bound. -/
lemma tree_exists_many_rooted_copies (hT : T.IsTree) (R : Set U) (p d : ℕ)
    (hdeg : ∀ w, d + Fintype.card U ≤ G.degree w)
    (hc : Fintype.card V ^ Fintype.card R * p <
      Fintype.card V * d ^ (Fintype.card U - 1)) :
    ∃ r : R → V,
      p < Fintype.card {f : SimpleGraph.Copy T G // (fun x : R => f x) = r} :=
  exists_many_rooted_copies R p (hc.trans_le (tree_copy_count_lower hT d hdeg))

end Finite

end TreeCounting
end Erdos571
