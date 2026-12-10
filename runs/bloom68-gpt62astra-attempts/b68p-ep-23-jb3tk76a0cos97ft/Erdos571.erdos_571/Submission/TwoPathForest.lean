import Submission.TwoPathPrune

/-! # Embedding an actual forest while retaining many witnesses

Each witness supplies its own core, but all cores use the same board. At a
leaf insertion there is a *single* menu (start, or a transition from the
unique old neighbour). Double counting finds a fresh host label that works
for a fixed fraction of the still surviving witnesses. There is no
connectedness assumption and either role bit can be used at a new root.
-/
namespace E571.TwoPath
open Finset SimpleGraph
noncomputable section
variable {V I J : Type*} [Fintype V] {ε δ : ℝ} {G : SimpleGraph V}

open scoped Classical in
private lemma Menu.pick (m : Menu V ε) (B : Finset J) (hB : B.Nonempty) (cell : J → Finset V)
    (avoid : Finset V) (hδ : 0 < δ) (room : (#avoid:ℝ)*ε ≤ δ)
    (mass : ∀ b ∈ B, 2*δ ≤ ∑ x ∈ cell b, m.wt x) :
    ∃ x ∉ avoid, 0 < m.wt x ∧ δ*#B ≤ (#(B.filter fun b => x ∈ cell b):ℝ) := by
  classical
  let A := univ.filter fun x => x ∉ avoid ∧ 0 < m.wt x
  let load (x : V) : ℝ := #(B.filter fun b => x ∈ cell b)
  have cost : ∑ x ∈ avoid, m.wt x ≤ δ := by
    have hh := avoid.sum_le_card_nsmul m.wt ε (fun x _ => m.atom x)
    simpa only [nsmul_eq_mul] using hh.trans (by simpa only [nsmul_eq_mul] using room)
  have enough (b : J) (hb : b ∈ B) : δ ≤ ∑ x ∈ A, if x ∈ cell b then m.wt x else 0 := by
    let S := cell b
    have hh := sum_sdiff (f := m.wt) (inter_subset_left : S ∩ avoid ⊆ S)
    have eqn : S \ (S ∩ avoid) = S \ avoid := by ext; simp
    rw [eqn] at hh
    have hcost : ∑ x ∈ S ∩ avoid, m.wt x ≤ δ := (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun x _ _ => m.nonneg x)).trans cost
    rw [sum_ite_mem]; have he : A ∩ cell b ⊆ S \ avoid := by
      intro x hx; exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2.1⟩
    rw [sum_subset he (by
      intro x hx hn; obtain ⟨hs,ha⟩ := mem_sdiff.mp hx
      exact le_antisymm (le_of_not_gt fun hw => hn (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha,hw⟩,hs⟩)) (m.nonneg x))]
    linarith only [hh,hcost,mass b hb]
  have hA : A.Nonempty := by
    apply nonempty_iff_ne_empty.mpr; intro hn
    obtain ⟨b,hb⟩ := hB; have hh := enough b hb; rw [hn,sum_empty] at hh; linarith
  obtain ⟨x,hx,hmax⟩ := exists_max_image A load hA
  refine ⟨x,(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2,?_⟩
  calc
    δ*#B = ∑ _b ∈ B, δ := by simp [mul_comm]
    _ ≤ ∑ b ∈ B, ∑ y ∈ A, if y ∈ cell b then m.wt y else 0 := sum_le_sum enough
    _ = ∑ y ∈ A, load y * m.wt y := by
      rw [sum_comm]; apply sum_congr rfl; intro y _
      simp only [load,natCast_card_filter,sum_mul,ite_mul,one_mul,zero_mul]
    _ ≤ ∑ y ∈ A, load x * m.wt y := sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hmax y hy) (m.nonneg y)
    _ ≤ load x := by
      rw [← mul_sum]; apply mul_le_of_le_one_right (by dsimp [load]; positivity)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun y _ _ => m.nonneg y).trans m.total

/-- In the graph induced on *any* nonempty set of roles, the start of a
longest path has at most one neighbour there (also for a trivial path). -/
private lemma leaf (F : SimpleGraph I) (hF : F.IsAcyclic) (S : Finset I) (hs : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, F.Adj i j → ∀ k ∈ S, F.Adj i k → j = k := by
  classical
  let F' := F.induce (S : Set I)
  let : Nonempty ↥S := hs.to_subtype
  obtain ⟨u,v,p,hp,hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length F'
  have at_start (j : S) (hj : F'.Adj u j) : j = p.snd := by
    apply (hF.induce (S : Set I)).eq_snd_of_adj_start hp hj
    by_contra h
    have hh := hmax _ _ (p.cons hj.symm) (hp.cons h)
    simp at hh
  exact ⟨u,u.property,fun j hj ha k hk hb => congrArg Subtype.val
    ((at_start ⟨j,hj⟩ ha).trans (at_start ⟨k,hk⟩ hb).symm)⟩

private structure Fit (F : SimpleGraph I) {P : Board G ε} {ρ : ℝ} (C : J → Core P ρ)
    (role : I → Bool) (avoid : Finset V) (f : I → V) (S : Finset I) (B : Finset J) : Prop where
  clean : Set.InjOn f (S : Set I)
  fresh : ∀ i ∈ S, f i ∉ avoid
  edges : ∀ i ∈ S, ∀ j ∈ S, F.Adj i j → G.Adj (f i) (f j)
  cell : ∀ i ∈ S, ∀ b ∈ B, f i ∈ (C b).cell (role i)

open scoped Classical in
private lemma Fit.extend {F : SimpleGraph I} {P : Board G ε} {ρ : ℝ} {C : J → Core P ρ}
    {role : I → Bool} {avoid : Finset V} {f : I → V} {S : Finset I} {B B' : Finset J}
    (fit : Fit F C role avoid f S B) (sub : B' ⊆ B) {i : I} (hi : i ∉ S) {x : V}
    (fresh : x ∉ avoid ∪ S.image f) (next : ∀ j ∈ S, F.Adj i j → G.Adj x (f j))
    (surv : ∀ b ∈ B', x ∈ (C b).cell (role i)) :
    Fit F C role avoid (Function.update f i x) (insert i S) B' := by
  classical
  let g := Function.update f i x
  have newval : g i = x := Function.update_self ..
  have old {j : I} (hj : j ∈ S) : g j = f j := Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) ..
  have newne {j : I} (hj : j ∈ S) : x ≠ f j := fun h => fresh (mem_union_right _ (h ▸ mem_image_of_mem f hj))
  change Fit F C role avoid g (insert i S) B'
  constructor
  · intro j hj k hk eqn
    rcases mem_insert.mp hj with hj'|hjs <;> rcases mem_insert.mp hk with hk'|hks
    · exact hj'.trans hk'.symm
    · subst j; exact (newne hks (newval.symm.trans (eqn.trans (old hks)))).elim
    · subst k; exact (newne hjs (newval.symm.trans (eqn.symm.trans (old hjs)))).elim
    · exact fit.clean hjs hks ((old hjs).symm.trans (eqn.trans (old hks)))
  · intro j hj; rcases mem_insert.mp hj with rfl|hj
    · rw [newval]; exact fun h => fresh (mem_union_left _ h)
    · rw [old hj]; exact fit.fresh _ hj
  · intro j hj k hk ha
    rcases mem_insert.mp hj with hj'|hjs <;> rcases mem_insert.mp hk with hk'|hks
    · exact (ha.ne (hj'.trans hk'.symm)).elim
    · subst j; rw [newval,old hks]; exact next _ hks ha
    · subst k; rw [newval,old hjs]; exact (next _ hjs ha.symm).symm
    · rw [old hjs,old hks]; exact fit.edges _ hjs _ hks ha
  · intro j hj b hb; rcases mem_insert.mp hj with rfl|hj
    · rw [newval]; exact surv _ hb
    · rw [old hj]; exact fit.cell _ hj _ (sub hb)

/-- An injective actual forest copy avoiding `avoid`, compatible with at
least `δ ^ |I| * |B|` of the given cores, including on isolated roles. -/
theorem Board.embed [Nonempty V] [Fintype I] (P : Board G ε) (hε : 0 ≤ ε)
    (F : SimpleGraph I) (hF : F.IsAcyclic) (role : I → Bool)
    (alt : ∀ {i j}, F.Adj i j → role i ≠ role j) (avoid : Finset V)
    (hδ : 0 < δ) (room : ((#avoid : ℝ) + Fintype.card I)*ε ≤ δ)
    (C : J → Core P (2*δ)) (B : Finset J) (hB : B.Nonempty) :
    ∃ (f : F.Copy G) (B' : Finset J), B' ⊆ B ∧ δ^(Fintype.card I)*#B ≤ (#B':ℝ) ∧
      (∀ i, f i ∉ avoid) ∧ ∀ b ∈ B', ∀ i, f i ∈ (C b).cell (role i) := by
  classical
  suffices partialFit : ∀ S : Finset I, ∃ (f : I → V) (B' : Finset J), B' ⊆ B ∧
      δ^(#S)*#B ≤ (#B':ℝ) ∧ Fit F C role avoid f S B' by
    obtain ⟨f,B',hs,hn,hf⟩ := partialFit univ
    let c : F.Copy G := ⟨⟨f, fun {i j} => hf.edges i (mem_univ _) j (mem_univ _)⟩,
      fun ⦃i j⦄ => hf.clean (mem_univ i) (mem_univ j)⟩
    exact ⟨c,B',hs,by simpa using hn,fun i => hf.fresh i (mem_univ _),fun b hb i => hf.cell i (mem_univ _) b hb⟩
  intro S; induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨fun _ => Classical.ofNonempty,B,Subset.rfl,by simp, ⟨by simp,by simp,by simp,by simp⟩⟩
    obtain ⟨i,hi,hleaf⟩ := leaf F hF S hs
    let S' := S.erase i
    obtain ⟨f,B',hsub,hsize,fit⟩ := ih S' (erase_ssubset hi)
    have hn : B'.Nonempty := by
      apply card_pos.mp; exact_mod_cast (show 0 < (#B':ℝ) from lt_of_lt_of_le (by
        have : 0 < (#B:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB); positivity) hsize)
    let A := avoid ∪ S'.image f
    have hroom : (#A:ℝ)*ε ≤ δ := by
      apply le_trans _ room; apply mul_le_mul_of_nonneg_right _ hε
      exact_mod_cast (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans (card_le_univ S')) _)
    obtain ⟨m,hm,hm'⟩ : ∃ m : Menu V ε, (∀ b ∈ B', 2*δ ≤ ∑ x ∈ (C b).cell (role i), m.wt x) ∧
        ∀ x, 0 < m.wt x → ∀ j ∈ S', F.Adj i j → G.Adj x (f j) := by
      by_cases h : ∃ j ∈ S', F.Adj i j
      · obtain ⟨j,hj,ha⟩ := h
        have flip : role i = !(role j) := (show ∀ u v : Bool, u ≠ v → u = !v by decide) _ _ (alt ha)
        refine ⟨P.next (role j) (f j),fun b hb => ?_, fun x hw k hk hak => ?_⟩
        · rw [flip]; exact (C b).next _ _ (fit.cell _ hj _ hb)
        · rw [← hleaf j (mem_of_mem_erase hj) ha k (mem_of_mem_erase hk) hak]; exact (P.edge hw).symm
      · exact ⟨P.start (role i),fun b _ => (C b).start _,fun _ _ j hj ha => (h ⟨j,hj,ha⟩).elim⟩
    obtain ⟨x,hx,hw,hnum⟩ := m.pick B' hn (fun b => (C b).cell (role i)) A hδ hroom hm
    refine ⟨Function.update f i x,B'.filter (fun b => x ∈ (C b).cell (role i)),(filter_subset ..).trans hsub,?_,?_⟩
    · have he : #S = #S'+1 := (card_erase_add_one hi).symm
      rw [he,pow_succ]; exact (by nlinarith only [mul_le_mul_of_nonneg_left hsize hδ.le,hnum])
    · simpa only [S',insert_erase hi] using
        fit.extend (filter_subset (fun b => x ∈ (C b).cell (role i)) B') (notMem_erase i S) hx (hm' x hw)
          (fun _ hb => (mem_filter.mp hb).2)

end
end E571.TwoPath
