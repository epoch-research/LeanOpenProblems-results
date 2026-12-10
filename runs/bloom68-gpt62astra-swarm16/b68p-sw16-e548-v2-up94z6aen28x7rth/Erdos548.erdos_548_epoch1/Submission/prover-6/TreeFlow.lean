import Submission.Flow

/-! # A branching weight for injective tree placements

The terminal weights admit an observation chain from every specified role. Adding a leaf
uses the chain starting at its parent and costs at most one unit of mass at each parent image.
-/

open Finset SimpleGraph
namespace Erdos548.Flow

variable {X A I : Type} [Fintype X] [DecidableEq X]

/-- Role-rooted observation chains with coverage of the other images. -/
def Towers [Fintype I] (G : SimpleGraph X) [DecidableRel G.Adj]
    (f : A → I → X) (w : I → ℚ) : Prop := ∀ r : A, ∃ l : List (I → X),
    (∀ i s, f s i = f r i ∨ ∃ t ∈ l, t i = f s i) ∧
    ∀ x, Chain l (cut (f r) x w) ((G.degree x : ℚ) + 1)

def adjWeight (G : SimpleGraph X) [DecidableRel G.Adj] (x y : X) : ℚ := if G.Adj x y then 1 else 0

lemma total_adjWeight (G : SimpleGraph X) [DecidableRel G.Adj] (x : X) :
    (∑ y, adjWeight G x y) = (G.degree x : ℚ) := by
  classical
  rw [← card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  push_cast
  simp only [adjWeight, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma broad_adjWeight (G : SimpleGraph X) [DecidableRel G.Adj] (x : X) :
    Broad ((G.degree x : ℚ) + 1) (adjWeight G x) := by
  refine ⟨fun y => ?_, fun y => ?_⟩
  · simp [adjWeight]; split <;> norm_num
  · rw [total_adjWeight]; by_cases h : G.Adj x y <;> simp [adjWeight,h]

private lemma adjWeight_pos {G : SimpleGraph X} [DecidableRel G.Adj] {x y : X}
    (h : 0 < adjWeight G x y) : G.Adj x y := by
  by_contra hn; simp [adjWeight,hn] at h

/-- Graft a new coordinate onto all old outcomes at parent `u`. The rooted chains for the old
coordinates can be extended by `append_coordinate`; the new root gets its own chain below. -/
private theorem grow [Nonempty X] [Fintype I] (G : SimpleGraph X) [DecidableRel G.Adj]
    (f : A → I → X) (w : I → ℚ) (hw : ∀ i, 0 ≤ w i) (h : Towers G f w) (u : A) :
    ∃ g : I → X → ℚ, (∀ i, Broad (w i) (g i)) ∧
    (∀ i y, 0 < g i y → G.Adj (f u i) y ∧ ∀ s, f s i ≠ y) ∧
    ((∑ i, w i) - (∑ i, ∑ y, g i y) ≤ Fintype.card X) ∧
    ∃ l : List (I × X → X),
      (∀ s (j : I × X), ∃ t ∈ l, t j = f s j.1) ∧
      (∀ y, Chain l (cut Prod.snd y (fun j : I × X => g j.1 j.2)) ((G.degree y : ℚ) + 1)) := by
  classical
  obtain ⟨l, hl, hlc⟩ := h u
  choose gx hbx hcx hvx hmx using fun x => extend localKernel l _ _ _
      (cut_nonneg (f u) x hw) (hlc x) (broad_adjWeight G x)
  let g (i : I) (y : X) := gx (f u i) i y
  have g0 (x : X) (i : I) (hx : f u i ≠ x) (y : X) : gx x i y = 0 := by
    have h1 := broad_entry_le (hbx x i) y
    simp [cut,hx] at h1
    exact le_antisymm h1 ((hbx x i).1 y)
  have sliceEq (x y) : cut (f u) x (fun i => g i y) = fun i => gx x i y := by
    funext i; by_cases hi : f u i = x
    · simp [cut,g,hi]
    · simp [cut,hi,g0 x i hi]
  refine ⟨g,fun i => by simpa [cut,g] using hbx (f u i) i, ?_, ?_,
    (f u ∘ Prod.fst) :: (l.map fun t => t ∘ Prod.fst), ?_, ?_⟩
  · intro i y hg
    have ⟨hadj,hrest⟩ := hvx (f u i) i y hg
    have ha := adjWeight_pos hadj
    refine ⟨ha,fun s => ?_⟩
    rcases hl i s with he | ⟨t,ht,he⟩
    · exact he ▸ ha.ne
    · exact he ▸ hrest t ht
  · have hsumg : (∑x,∑i,∑y,gx x i y) = ∑ i, ∑ y, g i y := by
      rw [sum_comm]; apply sum_congr rfl
      intro i _; rw [sum_comm]; apply sum_congr rfl
      intro y _; simp_rw [← congrFun (sliceEq _ _) i]; exact sum_cut _ _ _
    have hmx' (x : X) : (∑ i, cut (f u) x w i) - (∑ i, ∑ y, gx x i y) ≤ 1 := by
      have hh := hmx x
      rw [total_adjWeight] at hh
      linarith
    have hsum := sum_le_sum (s := (univ : Finset X)) (fun x _ => hmx' x)
    rw [sum_sub_distrib, total_cut, hsumg] at hsum
    simpa using hsum
  · intro s j
    rcases hl j.1 s with he | ⟨t,ht,he⟩
    · exact ⟨_, List.mem_cons_self, he.symm⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,ht,rfl⟩), he⟩
  · intro y
    refine ⟨fun x => adjWeight G x y, ?_, ?_⟩
    · have e : (fun x => adjWeight G x y) = adjWeight G y := by
        funext x; simp [adjWeight,G.adj_comm]
      rw [e]; exact broad_adjWeight _ _
    · intro x
      convert sheet l (fun i => gx x i y) _ (hcx x y) y using 2
      rename_i j
      by_cases hj : j.2 = y <;> by_cases hi : f u j.1 = x <;>
        simp [cut, Function.comp_apply, hj, hi, g, g0, *]

/-- The mass induction for a finite tree. -/
theorem weighted_tree [Nonempty X] {A : Type} [Fintype A] (T : SimpleGraph A) (hT : T.IsTree)
    (G : SimpleGraph X) [DecidableRel G.Adj] :
    ∃ (I : Type) (_ : Fintype I) (f : A → I → X) (w : I → ℚ),
       (∀ i, 0 ≤ w i) ∧
       (∀ i, 0 < w i → Function.Injective (fun z => f z i) ∧ ∀ ⦃v z⦄, T.Adj v z → G.Adj (f v i) (f z i)) ∧
       Towers G f w ∧
       (∑ x : X, ((G.degree x : ℚ) + 2)) ≤ (∑ i, w i) + Fintype.card A * Fintype.card X := by
  classical
  cases subsingleton_or_nontrivial A with
  | inl hA =>
    refine ⟨X, inferInstance, fun _ i => i, (fun i => (G.degree i : ℚ) + 1), fun i => by positivity,
      fun i _ => ⟨fun _ _ _ => Subsingleton.elim .., fun {v z} ha => (ha.ne (Subsingleton.elim v z)).elim⟩, ?_, ?_⟩
    · intro r
      exact ⟨[], fun _ _ => Or.inl rfl, fun x => by simp [Chain,cut]⟩
    · letI := uniqueOfSubsingleton hT.connected.nonempty.some
      have hc : Fintype.card A = 1 := Fintype.card_unique
      rw [hc]; simp [sum_add_distrib]; linarith
  | inr hA =>
    obtain ⟨a, ha⟩ := hT.exists_vert_degree_one_of_nontrivial
    let S : Set A := {a}ᶜ
    let U := T.induce S
    have hU : U.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one ha, hT.isAcyclic.induce S⟩
    obtain ⟨I,instI,f,w,hw,hf,htow,hm⟩ := weighted_tree U hU G
    obtain ⟨v,hav,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
    let p : S := ⟨v,hav.ne'⟩
    obtain ⟨g,hb,hnew,hloss,lnew,hlnew,hcnew⟩ := grow G f w hw htow p
    let F (z : A) : I × X → X := if hz : z = a then Prod.snd else f ⟨z,hz⟩ ∘ Prod.fst
    have Fa : F a = Prod.snd := dif_pos rfl
    have Fn {z : A} (hz : z ≠ a) : F z = f ⟨z,hz⟩ ∘ Prod.fst := dif_neg hz
    let W (j : I × X) := g j.1 j.2
    refine ⟨I × X,inferInstance,F,W, fun j => (hb j.1).1 j.2, ?_, ?_, ?_⟩
    · intro j hj
      have hpos := hj.trans_le (broad_entry_le (hb j.1) j.2)
      obtain ⟨hinj, had⟩ := hf j.1 hpos
      obtain ⟨hn, ho⟩ := hnew j.1 j.2 hj
      constructor
      · intro z y hzy
        change F z j = F y j at hzy
        by_cases hz : z = a <;> by_cases hy : y = a
        · exact hz.trans hy.symm
        · rw [hz,Fa,Fn hy] at hzy; exact (ho _ hzy.symm).elim
        · rw [hy,Fa,Fn hz] at hzy; exact (ho _ hzy).elim
        · rw [Fn hy,Fn hz] at hzy; exact congrArg Subtype.val (hinj hzy)
      · intro z y hzy
        by_cases hz : z = a
        · subst z; rw [huniq _ hzy,Fa,Fn hav.ne']; exact hn.symm
        · by_cases hy : y = a
          · subst y; rw [huniq _ hzy.symm,Fa,Fn hav.ne']; exact hn
          · rw [Fn hz,Fn hy]; exact had hzy
    · intro z
      by_cases hz : z = a
      · subst z
        refine ⟨lnew, fun j s => ?_, ?_⟩
        · by_cases hs : s = a
          · exact Or.inl (hs ▸ rfl)
          · rw [Fn hs]; exact Or.inr (hlnew ⟨s,hs⟩ j)
        · rw [Fa]; exact hcnew
      · obtain ⟨l,hl,hc⟩ := htow ⟨z,hz⟩
        refine ⟨(l.map fun t => t ∘ Prod.fst) ++ [Prod.snd], fun j s => ?_, fun x => ?_⟩
        · by_cases hs : s = a
          · exact Or.inr ⟨Prod.snd, by simp, by rw [hs,Fa]⟩
          · rw [Fn hs, Fn hz]
            rcases hl j.1 ⟨s,hs⟩ with h | ⟨t,ht,he⟩
            · exact Or.inl h
            · exact Or.inr ⟨t ∘ Prod.fst, List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩), he⟩
        · rw [Fn hz]
          apply append_coordinate l (cut (f ⟨z,hz⟩) x w) _ (hc x) (fun i y => cut (f ⟨z,hz⟩) x (fun i => g i y) i)
          intro i; by_cases hi : f ⟨z,hz⟩ i = x
          · simpa [cut,hi,W] using hb i
          · simpa [cut,hi,W] using (broad_zero (X := X))
    · have hAcard : Fintype.card S + 1 = Fintype.card A := by
        rw [Fintype.card_compl_set, @Fintype.card_unique ({a}:Set A)]
        have := @Fintype.card_pos A _ ⟨a⟩
        omega
      rw [← hAcard]; push_cast
      have hW : (∑j, W j) = ∑ i, ∑ y, g i y := Fintype.sum_prod_type _
      linarith only [hm, hloss, hW]
termination_by Fintype.card A
decreasing_by
  classical
  apply Fintype.card_subtype_lt (x := a)
  simp

end Erdos548.Flow
