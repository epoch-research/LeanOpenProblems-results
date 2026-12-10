import Submission.EG.OrientCuts

/-! # Edge coverage by the oriented binary cuts -/

namespace EG184
open SimpleGraph Finset
open scoped Classical

/-- Each oriented edge occurs at its unique separating level, in the block of its
parent cell. Forgetting the orientation therefore recovers each graph edge once. -/
theorem cut_coverage {V : Type*} [Fintype V] (G : SimpleGraph V) (K : ℕ)
    (x : V → ℕ) (hx : Function.Injective x) (hb : ∀ v, x v < 2^K)
    (d : V → V → Bool) (hs : ∀ u v, G.Adj u v → d v u = !(d u v))
    (C : ℕ → ℕ → CutOutput V)
    (ha : ∀ l < K, ∀ a, asset (C l a) = (cutArcs G x d l a).val) :
    (((Finset.range K).val.bind fun l =>
      ((Finset.range (2^(K-(l+1)))).val.bind fun a => asset (C l a))).map
        (fun e => s(e.1,e.2))) = G.edgeFinset.val := by
  classical
  let A : Finset (V × V) := univ.filter fun e => G.Adj e.1 e.2 ∧ d e.1 e.2 = true
  have memA (e : V × V) : e ∈ A ↔ G.Adj e.1 e.2 ∧ d e.1 e.2 = true := by simp [A]
  let blocks (l : ℕ) := range (2^(K-(l+1)))
  have inBlocks (l : ℕ) (hl : l < K) (v : V) : cell x (l+1) v ∈ blocks l := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(l+1))).mpr
    rw [Nat.pow_sub_mul_pow 2 hl]
    exact hb v
  -- Count before forgetting the direction: only one block in one level contributes.
  have cover : (∑ l ∈ range K, ∑ a ∈ blocks l, asset (C l a)) = A.val := by
    apply Multiset.ext.mpr
    intro e
    simp only [Multiset.count_sum']
    have layer (l : ℕ) (hl : l < K) :
        (∑ a ∈ blocks l, (asset (C l a)).count e) =
          if e ∈ A ∧ Across x l e.1 e.2 then 1 else 0 := by
      simp only [ha l hl, cutArcs, filter_val, Multiset.count_filter, Multiset.count_univ,
        ← and_assoc, ← memA e]
      by_cases h : e ∈ A ∧ Across x l e.1 e.2
      · simp only [h, true_and, if_true, sum_ite_eq, if_pos (inBlocks l hl e.1)]
      · simp only [h, false_and, if_false, sum_const_zero]
    rw [sum_congr rfl (fun l hl => layer l (mem_range.mp hl))]
    by_cases he : e ∈ A
    · obtain ⟨l, ⟨hl, hac⟩, hu⟩ := existsUnique_across K x hx hb ((memA e).mp he).1.ne
      rw [Multiset.count_eq_one_of_mem A.nodup he, sum_eq_single_of_mem l (mem_range.mpr hl)]
      · simp [he, hac]
      · intro i hi hne
        exact if_neg fun h => hne (hu i ⟨mem_range.mp hi, h.2⟩)
    · rw [Multiset.count_eq_zero_of_notMem (show e ∉ A.val from he)]
      simp [he]
  let edge (e : V × V) := s(e.1,e.2)
  have inj : Set.InjOn edge ↑A := by
    intro p hp q hq hpq
    rcases Sym2.mk_eq_mk_iff.mp hpq with h | h
    · exact h
    · subst p
      obtain ⟨hadj, hd⟩ := (memA q).mp hq
      have hrev : d q.2 q.1 = true := ((memA q.swap).mp hp).2
      simp [hs _ _ hadj, hd] at hrev
  have image_eq : A.image edge = G.edgeFinset := by
    ext e
    rw [mem_image, mem_edgeFinset]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ((memA p).mp hp).1
    · obtain ⟨u, v⟩ := e
      intro he
      have hadj : G.Adj u v := he
      cases hd : d u v with
      | true => exact ⟨(u,v), (memA _).mpr ⟨hadj, hd⟩, rfl⟩
      | false =>
        refine ⟨(v,u), (memA _).mpr ⟨hadj.symm, ?_⟩, Sym2.eq_swap⟩
        exact (hs u v hadj).trans (by simp [hd])
  change (∑ l ∈ range K, ∑ a ∈ blocks l, asset (C l a)).map edge = _
  rw [cover, ← image_val_of_injOn inj, image_eq]

end EG184
