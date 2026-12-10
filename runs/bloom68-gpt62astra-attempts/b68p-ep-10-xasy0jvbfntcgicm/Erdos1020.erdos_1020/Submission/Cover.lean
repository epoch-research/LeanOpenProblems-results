import Submission.Counting
import Submission.Shift

/-! # The matching bound for families with a small cover

If all edges meet a `k`-set, the edges meeting it exactly once correspond
to `k` cross-dependent layers. In the sum of their complements at least one
whole layer is missing. Together with the edges avoiding the cover, this
proves the star bound, even though the cover has one more vertex than the star.
-/

namespace Erdos1020.Cover
open Finset Shift

private def row {I V : Type*} [DecidableEq V] {t : ℕ} (p : I × Fin t ↪ V) (i : I) : Finset V :=
  univ.image (fun j => p (i,j))

private lemma row_card {I V : Type*} [DecidableEq V] {t : ℕ} (p : I × Fin t ↪ V) (i : I) :
    (row p i).card = t := by
  rw [row, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (p.injective h))]; simp

private abbrev pairs (I V : Type*) [Fintype I] [Fintype V] (t : ℕ) :=
  (univ : Finset I) ×ˢ (univ.powersetCard t : Finset (Finset V))

/-- A packing that assigns one disjoint `t`-set to each label must include a
missing pair (label, set). Therefore at least `choose |V| t` pairs are missing. -/
private theorem missing_layer {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {t : ℕ} (hi : 0 < Fintype.card I) (fit : Fintype.card I*t ≤ Fintype.card V)
    (E : Finset (I × Finset V))
    (hEU : E ⊆ pairs I V t) (hmiss : ∀ p : I × Fin t ↪ V, ∃ i, (i,row p i) ∉ E) :
    (Fintype.card V).choose t ≤ (pairs I V t \ E).card := by
  classical
  let U := pairs I V t
  change _ ≤ (U \ E).card
  change E ⊆ U at hEU
  let P := I × Fin t ↪ V
  let R (a : I × Finset V) (p : P) := a.2 = row p a.1
  have hp : Nonempty P := Function.Embedding.nonempty_of_card_le (by simpa [P] using fit)
  have tot (p : P) : (U.bipartiteBelow R p).card = Fintype.card I := by
    rw [← Finset.card_univ]
    symm
    apply card_nbij (fun i => (i,row p i)) _ (fun _ _ _ _ h => congrArg Prod.fst h) _
    · intro i _
      exact (mem_bipartiteBelow R).mpr ⟨mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr
        ⟨subset_univ _, row_card p i⟩⟩, rfl⟩
    · rintro ⟨i,a⟩ h
      exact ⟨i, mem_univ _, Prod.ext rfl ((mem_bipartiteBelow R).mp h).2.symm⟩
  have cap (p : P) : (E.bipartiteBelow R p).card ≤ Fintype.card I-1 := by
    have sub : E.bipartiteBelow R p ⊆ U.bipartiteBelow R p := fun a ha => (mem_bipartiteBelow R).mpr
      ⟨hEU ((mem_bipartiteBelow R).mp ha).1, ((mem_bipartiteBelow R).mp ha).2⟩
    obtain ⟨i,hi⟩ := hmiss p
    have strict : E.bipartiteBelow R p ⊂ U.bipartiteBelow R p := by
      apply ssubset_of_subset_of_ne sub
      intro eq
      have h : (i,row p i) ∈ U.bipartiteBelow R p := (mem_bipartiteBelow R).mpr
        ⟨mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr ⟨subset_univ _, row_card p i⟩⟩, rfl⟩
      exact hi ((mem_bipartiteBelow R).mp (eq ▸ h)).1
    have := card_lt_card strict
    rw [tot] at this; omega
  have hc (a : I × Finset V) (ha : a ∈ U) (b : I × Finset V) (hb : b ∈ U) :
      (univ.bipartiteAbove R a).card = (univ.bipartiteAbove R b).card := by
    have h (x : I × Finset V) (hx : x ∈ U) : x.2.card = t :=
      (mem_powersetCard.mp (mem_product.mp hx).2).2
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq a.2 b.2 ((h a ha).trans (h b hb).symm)
    let e := Equiv.swap a.1 b.1
    let γ := (e.prodCongr (Equiv.refl (Fin t))).embeddingCongr σ
    apply card_equiv γ
    intro p
    simp only [mem_bipartiteAbove, mem_univ, true_and, R]
    have hr : row (γ p) b.1 = (row p a.1).map σ.toEmbedding := by
      ext x
      have he (j : Fin t) : γ p (b.1,j) = σ (p (a.1,j)) := by
        change σ (p (e.symm b.1,j)) = _
        simp [e]
      simp [row, he, ← Equiv.eq_symm_apply]
    rw [hr, ← hσ, map_inj]
  have cnt := Counting.incidence_bound hEU (univ : Finset P) univ_nonempty R hc
    (fun p _ => tot p) (fun p _ => cap p)
  have hU : U.card = Fintype.card I * (Fintype.card V).choose t := by simp [U, pairs]
  rw [hU] at cnt
  rw [card_sdiff_of_subset hEU, hU]
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [hs] at cnt ⊢
  have heq (x : ℕ) : s.succ * x * (s.succ-1) = (s*x)*s.succ := by simp only [Nat.succ_sub_one]; ring
  rw [heq] at cnt
  have hb := Nat.le_of_mul_le_mul_right cnt (Nat.zero_lt_succ s)
  rw [Nat.succ_mul]; omega

/-- When a uniform family on at least `rk` vertices has no `k`-matching and
admits a vertex cover of size **at most `k`**, it satisfies the star bound. -/
theorem star_of_cover {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hn : r*k ≤ n)
    {A : Family n} (hu : Uniform A r) (hm : NoMatching A k) (c : Finset (Fin n))
    (hc : c.card ≤ k) (cover : ∀ e ∈ A, ∃ v ∈ c, v ∈ e) :
    A.card ≤ n.choose r - (n-k+1).choose r := by
  classical
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_mul] at hn
  obtain ⟨C, hcC, _, hC⟩ := exists_subsuperset_card_eq (subset_univ c) hc (by simpa using (show k ≤ n by omega))
  let I := ↥C
  let V := ↥(Cᶜ : Finset (Fin n))
  let f : V ↪ Fin n := Function.Embedding.subtype _
  let edge (a : I × Finset V) := insert a.1.val (a.2.map f)
  have avoid (S : Finset V) (i : I) : i.val ∉ S.map f := by
    rintro h
    obtain ⟨x, _, hx⟩ := mem_map.mp h
    change x.val = i.val at hx
    exact (mem_compl.mp x.property) (hx.symm ▸ i.property)
  have inside (a : I × Finset V) (i : I) : i.val ∈ edge a ↔ i.val = a.1.val := by
    simp only [edge, mem_insert, avoid, or_false]
  have inj : Function.Injective edge := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hij : i = j := Subtype.ext ((inside (j,b) i).mp (h ▸ mem_insert_self _ _))
    subst j
    have he := congrArg (fun e : Finset (Fin n) => e.erase i.val) h
    simp only [edge, erase_insert (avoid _ i)] at he
    exact Prod.ext rfl (map_injective f he)
  let U := pairs I V t
  let E := U.filter (fun a => edge a ∈ A)
  have hI : Fintype.card I = k := (Fintype.card_coe C).trans hC
  have hV : Fintype.card V = n-k := by simp [V,hC]
  have hmissing (p : I × Fin t ↪ V) : ∃ i, (i,row p i) ∉ E := by
    by_contra! h
    let d (i : I) := edge (i, row p i)
    have di : Function.Injective d := fun a b he => congrArg Prod.fst (inj he)
    apply hm ⟨univ.image d, ?_, by rw [card_image_of_injective _ di, card_univ, hI], ?_⟩
    · intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp (h i)).2
    · intro e he b hb hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      have hij : i ≠ j := fun h => hne (congrArg d h)
      change Disjoint (insert i.val ((row p i).map f)) (edge (j,row p j))
      rw [disjoint_insert_left, inside]
      simp only [edge, disjoint_insert_right, disjoint_map]
      refine ⟨fun h => hij (Subtype.ext h), avoid _ _, disjoint_left.mpr ?_⟩
      intro x hx hy
      obtain ⟨a,_,ha⟩ := mem_image.mp hx
      obtain ⟨b,_,hb⟩ := mem_image.mp hy
      exact hij (congrArg Prod.fst (p.injective (ha.trans hb.symm)))
  have hm1 := missing_layer (I := I) (V := V) (hI ▸ hk) (by rw [hI,hV,Nat.mul_comm]; omega)
    E (filter_subset ..) hmissing
  rw [hV] at hm1
  let G := (univ.powersetCard (t+1) : Family n) \ A
  let N := Cᶜ.powersetCard (t+1)
  let D := (U \ E).image edge
  have subN : N ⊆ G := by
    intro e he
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp he
    apply mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩, ?_⟩
    intro heA
    obtain ⟨v,hv,he'⟩ := cover e heA
    exact (mem_compl.mp (hsub he')) (hcC hv)
  have subD : D ⊆ G := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hnot⟩ := mem_sdiff.mp ha
    have hsize := (mem_powersetCard.mp (mem_product.mp ha).2).2
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, fun h => hnot (mem_filter.mpr ⟨ha,h⟩)⟩
    simp [edge, avoid, hsize]
  have dj : Disjoint N D := by
    apply disjoint_left.mpr
    intro e he h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact (mem_compl.mp ((mem_powersetCard.mp he).1 (mem_insert_self a.1.val _))) a.1.property
  have cnt := card_le_card (union_subset subN subD)
  have subA : A ⊆ (univ.powersetCard (t+1) : Family n) := fun e he =>
    mem_powersetCard.mpr ⟨subset_univ _, hu e he⟩
  simp only [card_union_of_disjoint dj, G, card_sdiff_of_subset subA, N, card_powersetCard,
    card_compl,hC,D,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at cnt
  have h := card_le_card subA
  simp at h
  change (n-k).choose t ≤ (U \ E).card at hm1
  rw [Nat.choose_succ_succ (n-k) t]
  simp only [Nat.succ_eq_add_one] at *
  omega

end Erdos1020.Cover
