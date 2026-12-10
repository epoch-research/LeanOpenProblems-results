import Submission.Common

/-! Pack the pinned paths into a family with distinct tags and private interiors.
Branch vertices, unlike unordered edges or internal vertices, may be shared. -/

namespace E571.Sparse
open Finset

open scoped Classical in
/-- Take a maximal simultaneous packing of the key fibers. Every input meets
one of the selected fibers, and each selection covers at most `card ι * L` inputs. -/
private theorem pack_keys {α β ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq β]
    (S : Finset α) (key : ι → α → β) (L : ℕ)
    (cap : ∀ i p, p ∈ S → (S.filter (fun q ↦ key i q = key i p)).card ≤ L) :
    ∃ T ⊆ S, S.card ≤ T.card * (Fintype.card ι * L) ∧ ∀ i, Set.InjOn (key i) T := by
  classical
  let good := S.powerset.filter fun (T : Finset α) ↦ ∀ i, Set.InjOn (key i) T
  have hn : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image good card hn
  obtain ⟨hs,hi⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp hs
  refine ⟨T,hsub,?_,hi⟩
  let hit (p : α) (i : ι) := S.filter fun q ↦ key i q = key i p
  have hc : S ⊆ T.biUnion (fun p ↦ univ.biUnion (hit p)) := by
    intro q hq
    by_contra h
    have fresh (p) (hp : p ∈ T) (i : ι) : key i p ≠ key i q := fun he ↦
      h (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hq,he.symm⟩⟩⟩)
    have hqT : q ∉ T := fun hq' ↦ fresh q hq' (Classical.arbitrary ι) rfl
    have hg : insert q T ∈ good := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hq hsub),fun i ↦ ?_⟩
      rw [coe_insert, Set.injOn_insert hqT]
      exact ⟨hi i,fun ⟨p,hp,he⟩ ↦ fresh p hp i he⟩
    have hh := hmax _ hg
    simp [hqT] at hh
  apply (card_le_card hc).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro p hp
  simpa only [card_univ] using card_biUnion_le_card_mul univ (hit p) L
    (fun i _ ↦ cap i p (hsub hp))

/-- The pinned, compatible representatives of the auxiliary edges. -/
structure Packed {V : Type} (G : SimpleGraph V) (k : ℕ) (P : Type) where
  u : V
  v : V
  color : V → ℕ
  left : P → V
  right : P → V
  mid : P → Fin (k-1) → V
  colU : color u = 0
  colV : color v = k+2
  colL : ∀ p, color (left p) = 1
  colR : ∀ p, color (right p) = k+1
  colM : ∀ p (i : Fin (k-1)), color (mid p i) = i.val+2
  spokeL : ∀ p, G.Adj u (left p)
  spokeR : ∀ p, G.Adj v (right p)
  chain : ∀ p, (left p :: (List.ofFn (mid p) ++ [right p])).IsChain G.Adj
  tags : Function.Injective (fun p ↦ (left p, right p))
  privateMid : Function.Injective (fun z : P × Fin (k-1) ↦ mid z.1 z.2)

variable {V : Type} {G : SimpleGraph V} {k d A L : ℕ}

/-- Positions `1` through `k+1` of the original path in `route` format. -/
private theorem between_chain (hk : 0 < k) (a : ℕ → V)
    (hs : ∀ i, i < k → G.Adj (a (i+1)) (a (i+2))) :
    (a 1 :: (List.ofFn (fun j : Fin (k-1) ↦ a (j.val+2)) ++ [a (k+1)])).IsChain G.Adj := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let f (j : Fin (m+2)) := a (j.val+1)
  have hc : (List.ofFn f).IsChain G.Adj := List.isChain_ofFn.mpr fun i hi ↦ hs i (by omega)
  rw [List.ofFn_succ, List.ofFn_succ_last (f := fun i ↦ f i.succ)] at hc
  exact hc

/-- The factor `k*L` is one pair-tag fiber and `k-1` middle-position fibers.
Equality across *different* middle positions is excluded by the coloring. -/
theorem pack_tidy [Fintype V] (hk : 0 < k) (hd : 0 < d) (h : Tidy G k d A L) :
    ∃ T : Finset (List V), Nonempty (Packed G k T) ∧
      d^(k+2) ≤ (A*k*L) * Fintype.card V * T.card := by
  classical
  obtain ⟨u,v,c,S,hsize,hS,htag,hm⟩ := h
  let a (p : List V) (i : ℕ) := p[i]?.getD u
  have len (p) (hp : p ∈ S) : p.length = k+3 := (hS p hp).1.1
  have atEq (p) (hp : p ∈ S) (i) (hi : i ≤ k+2) : a p i = p[i]'(by rw [len p hp]; omega) := by
    simp [a,List.getElem?_eq_getElem (by rw [len p hp]; omega : i < p.length)]
  have opt (p) (hp : p ∈ S) (i) (hi : i ≤ k+2) : p[i]? = some (a p i) := by
    rw [atEq p hp i hi, List.getElem?_eq_getElem]
  have col (p) (hp : p ∈ S) (i) (hi : i ≤ k+2) : c (a p i) = i := by
    rw [atEq p hp i hi]; exact (hS p hp).2.2 _ _
  have step (p) (hp : p ∈ S) (i) (hi : i < k+2) : G.Adj (a p i) (a p (i+1)) := by
    rw [atEq p hp i hi.le, atEq p hp (i+1) hi]
    exact List.isChain_iff_getElem.mp (hS p hp).1.2.2 i _
  have start (p) (hp : p ∈ S) : a p 0 = u := by
    have he := (hS p hp).2.1.1
    rw [List.head?_eq_getElem?, opt p hp 0 (by omega)] at he
    exact Option.some.inj he
  have finish (p) (hp : p ∈ S) : a p (k+2) = v := by
    have he := (hS p hp).2.1.2
    rw [List.getLast?_eq_getElem?, len p hp, show k+3-1 = k+2 by omega, opt p hp _ le_rfl] at he
    exact Option.some.inj he
  let key : Unit ⊕ Fin (k-1) → List V → V × V
    | .inl _, p => (a p 1, a p (k+1))
    | .inr i, p => (a p (i.val+2), u)
  have cap (i) (p) (_hp : p ∈ S) : (S.filter (fun q ↦ key i q = key i p)).card ≤ L := by
    rcases i with _ | i
    · apply le_trans (card_le_card ?_) (htag (a p 1) (a p (k+1)))
      intro q hq
      obtain ⟨hs,he⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hs,(opt q hs 1 (by omega)).trans (congrArg some (congrArg Prod.fst he)),
        (opt q hs (k+1) (by omega)).trans (congrArg some (congrArg Prod.snd he))⟩
    · have hi : i.val+2 ≤ k := by have := i.isLt; omega
      apply le_trans (card_le_card ?_) (hm (i.val+2) (by omega) hi (a p (i.val+2)))
      intro q hq
      obtain ⟨hs,he⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hs,(opt q hs (i.val+2) (by omega)).trans (congrArg some (congrArg Prod.fst he))⟩
  obtain ⟨T,hT,hcount,hinj⟩ := pack_keys S key L cap
  have hI : Fintype.card (Unit ⊕ Fin (k-1)) = k := by simp; omega
  rw [hI] at hcount
  have hex : S.Nonempty := by
    by_contra! h
    simp [h] at hsize
    omega
  obtain ⟨p₀,h₀⟩ := hex
  refine ⟨T,⟨{
    u := u, v := v, color := c
    left := fun p ↦ a p 1, right := fun p ↦ a p (k+1), mid := fun p i ↦ a p (i.val+2)
    colU := start p₀ h₀ ▸ col p₀ h₀ 0 (by omega)
    colV := finish p₀ h₀ ▸ col p₀ h₀ (k+2) le_rfl
    colL := fun p ↦ col p (hT p.property) 1 (by omega)
    colR := fun p ↦ col p (hT p.property) (k+1) (by omega)
    colM := fun p i ↦ col p (hT p.property) (i.val+2) (by have := i.isLt; omega)
    spokeL := fun p ↦ start p (hT p.property) ▸ step p (hT p.property) 0 (by omega)
    spokeR := fun p ↦ finish p (hT p.property) ▸ (step p (hT p.property) (k+1) (by omega)).symm
    chain := fun p ↦ between_chain hk (a p) (fun i hi ↦ step p (hT p.property) (i+1) (by omega))
    tags := fun p q he ↦ Subtype.ext (hinj (.inl ()) p.property q.property he)
    privateMid := ?_
  }⟩,hsize.trans ((Nat.mul_le_mul_left _ hcount).trans_eq (by ring))⟩
  rintro ⟨p,i⟩ ⟨q,j⟩ he
  have hcol := congrArg c he
  change c (a p (i.val+2)) = c (a q (j.val+2)) at hcol
  rw [col p (hT p.property) _ (by have := i.isLt; omega),
    col q (hT q.property) _ (by have := j.isLt; omega)] at hcol
  obtain rfl : i = j := Fin.ext (by omega)
  exact Prod.ext (Subtype.ext (hinj (.inr i) p.property q.property (congrArg (·,u) he))) rfl

end E571.Sparse
