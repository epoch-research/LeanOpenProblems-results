import Mathlib

/-! # Greedy lower count for labelled tree copies from minimum degree -/
namespace Family571
open SimpleGraph Finset Fintype
noncomputable section
open Classical

/-- Use any finite enumeration of copies; a local enumeration may come from an induced graph. -/
lemma labelledCount_eq_card {X V : Type} [Fintype X] [Fintype V] (T : SimpleGraph X)
    (G : SimpleGraph V) [c : Fintype (Copy T G)] : G.labelledCopyCount T = Fintype.card (Copy T G) :=
  congrArg (@Fintype.card (Copy T G)) (Subsingleton.elim _ _)

private def extendFun {X V : Type} {T : SimpleGraph X} {G : SimpleGraph V} (v : X)
    (f : Copy (T.induce {v}ᶜ) G) (z : V) (x : X) : V :=
  if h : x = v then z else f ⟨x,h⟩

private lemma leaf_step {X V : Type} [Fintype X] [Fintype V] (T : SimpleGraph X)
    (v : X) (hv : T.degree v = 1) (G : SimpleGraph V) (k : ℕ)
    (hd : ∀ z, k + Fintype.card (↥({v}ᶜ : Set X)) ≤ G.degree z) :
    G.labelledCopyCount (T.induce {v}ᶜ) * k ≤ G.labelledCopyCount T := by
  obtain ⟨u,hu,honly⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  let u' : ↥({v}ᶜ : Set X) := ⟨u,hu.ne.symm⟩
  let Tr := T.induce {v}ᶜ
  let S (f : Copy Tr G) := G.neighborFinset (f u') \ univ.image f
  have hcard (f : Copy Tr G) : k ≤ (S f).card := by
    have hh := Finset.card_le_card_sdiff_add_card (s := G.neighborFinset (f u')) (t := univ.image f)
    rw [card_neighborFinset_eq_degree,
      card_image_of_injective _ (show Function.Injective (⇑f) from f.injective), card_univ] at hh
    exact Nat.le_of_add_le_add_right ((hd (f u')).trans hh)
  let extCopy (f : Copy Tr G) (z : ↥(S f)) : Copy T G := by
    have adj : G.Adj (f u') z.val := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp z.prop).1
    have fresh (x : ↥({v}ᶜ : Set X)) : f x ≠ z.val := fun he ↦
      (mem_sdiff.mp z.prop).2 (he ▸ mem_image_of_mem _ (mem_univ x))
    refine ⟨⟨extendFun v f z.val,?_⟩,?_⟩
    · intro x y hxy
      by_cases ex : x = v
      · subst x
        obtain rfl := honly y hxy
        simpa [extendFun, hu.ne.symm, u'] using adj.symm
      by_cases ey : y = v
      · subst y
        obtain rfl := honly x hxy.symm
        simpa [extendFun, hu.ne.symm, u'] using adj
      simpa [extendFun,ex,ey] using f.toHom.map_adj (show Tr.Adj ⟨x,ex⟩ ⟨y,ey⟩ from hxy)
    · intro x y he
      change extendFun v f z x = extendFun v f z y at he
      by_cases ex : x = v <;> by_cases ey : y = v
      · exact ex.trans ey.symm
      · exact ((fresh ⟨y,ey⟩) (by simpa [extendFun,ex,ey] using he.symm)).elim
      · exact ((fresh ⟨x,ex⟩) (by simpa [extendFun,ex,ey] using he)).elim
      · exact congrArg Subtype.val (f.injective (show f ⟨x,ex⟩ = f ⟨y,ey⟩ by simpa [extendFun,ex,ey] using he))
  let Φ (p : Σ f : Copy Tr G, ↥(S f)) := extCopy p.1 p.2
  have hinj : Function.Injective Φ := by
    rintro ⟨f,z⟩ ⟨g,w⟩ he
    have hh : f = g := by
      ext x
      have hh := DFunLike.congr_fun he x.val
      change extendFun v f z x = extendFun v g w x at hh
      simpa [extendFun, show x.val ≠ v from x.prop] using hh
    subst g
    have hh := DFunLike.congr_fun he v
    change extendFun v f z v = extendFun v f w v at hh
    have : z.val = w.val := by simpa [extendFun] using hh
    cases Subtype.ext this
    rfl
  calc
    _ = ∑ _ : Copy Tr G, k := by
      rw [sum_const,card_univ,smul_eq_mul]
      exact congrArg (· * k) (labelledCount_eq_card Tr G)
    _ ≤ ∑ f : Copy Tr G, (S f).card := sum_le_sum fun f _ ↦ hcard f
    _ = Fintype.card (Σ f : Copy Tr G, ↥(S f)) := by simp [Fintype.card_sigma]
    _ ≤ _ := Fintype.card_le_of_injective Φ hinj

/-- If every host vertex has at least `k + b` neighbours, there are at least
`|V(G)| k^b` distinct injective homomorphisms from any `b`-edge tree. -/
theorem tree_count {X V : Type} [Fintype X] [Fintype V] (T : SimpleGraph X) (ht : T.IsTree)
    (G : SimpleGraph V) (k : ℕ) (hd : ∀ z, k + T.edgeFinset.card ≤ G.degree z) :
    Fintype.card V * k ^ T.edgeFinset.card ≤ G.labelledCopyCount T := by
  have hc := ht.card_edgeFinset
  cases subsingleton_or_nontrivial X with
  | inl hs =>
    have hn := ht.nonempty
    have hx := Classical.choice hn
    have hb : T.edgeFinset.card = 0 := by
      have := Fintype.card_le_one_iff.mpr (@Subsingleton.elim X hs); omega
    rw [hb,pow_zero,mul_one]
    let f (z : V) : Copy T G :=
      ⟨⟨fun _ ↦ z,fun {x y} h ↦ (h.ne (Subsingleton.elim x y)).elim⟩,fun _ _ _ ↦ Subsingleton.elim ..⟩
    exact Fintype.card_le_of_injective f fun x y he ↦ DFunLike.congr_fun he hx
  | inr hn =>
    obtain ⟨v,hv⟩ := ht.exists_vert_degree_one_of_nontrivial
    let Tr := T.induce {v}ᶜ
    have ht' : Tr.IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv,ht.isAcyclic.induce _⟩
    have hsize : Fintype.card (↥({v}ᶜ : Set X)) = T.edgeFinset.card := by
      rw [Fintype.card_compl_set, @Fintype.card_unique (↥({v} : Set X))]; omega
    have hE : Tr.edgeFinset.card + 1 = T.edgeFinset.card := ht'.card_edgeFinset.trans hsize
    calc
      _ = (Fintype.card V * k ^ Tr.edgeFinset.card) * k := by rw [← hE,pow_succ,mul_assoc]
      _ ≤ G.labelledCopyCount Tr * k := by
        apply Nat.mul_le_mul_right _ (tree_count Tr ht' G k ?_)
        intro z
        have hle : Tr.edgeFinset.card ≤ T.edgeFinset.card := by omega
        convert! (Nat.add_le_add_left hle k).trans (hd z)
      _ ≤ _ := leaf_step T v hv G k (by simpa only [hsize] using hd)
termination_by Fintype.card X
decreasing_by omega

end
end Family571
