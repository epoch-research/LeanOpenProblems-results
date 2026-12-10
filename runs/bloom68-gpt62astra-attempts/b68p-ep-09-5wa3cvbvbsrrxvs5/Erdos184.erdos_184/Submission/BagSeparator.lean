import Submission.Interfaces

/-! A depth-first separator for graphs of bounded circumference.  The fence is a
simple path outside the current set.  In a connected set we can advance the
head of the fence: an edge going too far back along it would close a long cycle.
Disconnected sets can be split without lengthening the fence. -/
namespace EG.Bags
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

def ShortCycles (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.length ≤ t

private def Within (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ S

private def Joined (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Within G S x y

private def Fence (G : SimpleGraph V) (t : ℕ) (S : Finset V) : Prop :=
  ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length ≤ t+1 ∧
    (∀ z ∈ p.support, z ∉ S) ∧
    (∀ x ∈ S, ∀ y, G.Adj x y → y ∉ S → y ∈ p.support)

/-- A path through the active set, followed by a segment of the stack, is
simple. The edge from its endpoint back into the active set tests its length. -/
private theorem return_mem_take {t : ℕ} (hc : ShortCycles G t) {S : Finset V}
    (hj : Joined G S) {v a b x y : V} (p : G.Walk a b) (hp : p.IsPath)
    (hout : ∀ z ∈ p.support, z ∉ S) (hv : v ∈ S) (hva : G.Adj v a)
    (hx : x ∈ S) (hxy : G.Adj x y) (hy : y ∈ p.support) : y ∈ (p.take t).support := by
  classical
  rw [Walk.support_take, List.mem_take_iff_idxOf_lt hy]
  by_contra! hlong
  obtain ⟨w, hw⟩ := hj x hx v hv
  let r := w.bypass
  have hr : r.IsPath := w.bypass_isPath
  let s := p.takeUntil y hy
  have hs : s.IsPath := hp.takeUntil hy
  have hslen : s.length = p.support.idxOf y := p.length_takeUntil hy
  let q := r.append (Walk.cons hva s)
  have hq : q.IsPath := by
    apply Walk.IsPath.mk'
    rw [Walk.support_append]
    change (r.support ++ s.support).Nodup
    refine List.nodup_append'.mpr ⟨hr.support_nodup, hs.support_nodup, ?_⟩
    intro z hzr hzs
    exact hout z (p.support_takeUntil_subset_support hy hzs)
      (hw z (w.support_bypass_subset_support hzr))
  let c := Walk.cons hxy.symm q
  have hlen : c.length = r.length + s.length + 2 := by simp [c, q]; omega
  have hcy : c.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    exact ⟨by simpa [c] using hq, by omega⟩
  have := hc y c hcy
  omega

private theorem advance {t : ℕ} (hc : ShortCycles G t) {S : Finset V} (hj : Joined G S)
    {a b v : V} (p : G.Walk a b) (hp : p.IsPath) (hv : v ∈ S) (hva : G.Adj v a)
    (hout : ∀ z ∈ p.support, z ∉ S)
    (hcover : ∀ x ∈ S, ∀ y, G.Adj x y → y ∉ S → y ∈ p.support) :
    Fence G t (S.erase v) := by
  classical
  let s := p.take t
  have hsout (z) (hz : z ∈ s.support) : z ∉ S :=
    hout z (List.take_subset _ _ (p.support_take t ▸ hz))
  refine ⟨v, _, Walk.cons hva s, (hp.take t).cons (fun h ↦ hsout v h hv), ?_, ?_, ?_⟩
  · simp [s, Walk.take_length]
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact notMem_erase _ _
    · exact fun h' ↦ hsout z h (mem_of_mem_erase h')
  · intro x hx y hxy hy
    apply List.mem_cons.mpr
    by_cases h : y = v
    · exact Or.inl h
    · have hyS : y ∉ S := fun h' ↦ hy (mem_erase.mpr ⟨h, h'⟩)
      have hxS := mem_of_mem_erase hx
      exact Or.inr (return_mem_take hc hj p hp hout hv hva hxS hxy (hcover x hxS y hxy hyS))

/-- Skip heads not touched by the active set. If the fence is entirely
untouched, start a new stack, as for the root of a DFS component. -/
private theorem connected_step_aux {t : ℕ} (hc : ShortCycles G t) {S : Finset V}
    (hne : S.Nonempty) (hj : Joined G S) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hout : ∀ z ∈ p.support, z ∉ S)
    (hcover : ∀ x ∈ S, ∀ y, G.Adj x y → y ∉ S → y ∈ p.support) :
    ∃ v ∈ S, Fence G t (S.erase v) := by
  classical
  induction p with
  | @nil a =>
    obtain ⟨v,hv⟩ := hne
    by_cases h : ∃ v ∈ S, G.Adj v a
    · obtain ⟨v,hv,hva⟩ := h
      exact ⟨v, hv, advance hc hj .nil hp hv hva hout hcover⟩
    · refine ⟨v,hv,v,v,Walk.nil,Walk.IsPath.nil,by simp,?_,?_⟩
      · simp
      · intro x hx y hxy hy
        by_cases hyS : y ∈ S
        · have : y = v := by by_contra hn; exact hy (mem_erase.mpr ⟨hn, hyS⟩)
          simp [this]
        · have : y = a := by simpa using hcover x (mem_of_mem_erase hx) y hxy hyS
          exact (h ⟨x, mem_of_mem_erase hx, this ▸ hxy⟩).elim
  | @cons a a' b e p ih =>
    by_cases h : ∃ v ∈ S, G.Adj v a
    · obtain ⟨v,hv,hva⟩ := h
      exact ⟨v, hv, advance hc hj (.cons e p) hp hv hva hout hcover⟩
    · refine ih hp.of_cons (fun z hz ↦ hout z (List.mem_cons_of_mem _ hz)) ?_
      intro x hx y hxy hy
      rcases List.mem_cons.mp (hcover x hx y hxy hy) with rfl | h'
      · exact (h ⟨x,hx,hxy⟩).elim
      · exact h'

private theorem fence_restrict {S T : Finset V} {t : ℕ} (h : Fence G t S) (hTS : T ⊆ S)
    (hclosed : ∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T) : Fence G t T := by
  obtain ⟨a,b,p,hp,hl,ho,hc⟩ := h
  refine ⟨a,b,p,hp,hl,fun z hz hT ↦ ho z hz (hTS hT), ?_⟩
  intro x hx y hxy hy
  exact hc x (hTS hx) y hxy (fun hyS ↦ hy (hclosed x hx y hyS hxy))

/-- If an active set is disconnected, it splits into two strictly smaller
sets with no cross edge. Reachability here uses walks inside the active set. -/
private theorem disconnected_step {S : Finset V} {k t : ℕ} (hlarge : 2*k < S.card)
    (hF : Fence G t S) (hj : ¬ Joined G S) :
    ∃ T : Finset V, T.card < S.card ∧ k ≤ T.card ∧ Fence G t T := by
  classical
  unfold Joined at hj
  push Not at hj
  obtain ⟨a,ha,b,hb,hab⟩ := hj
  let T := S.filter (Within G S a)
  have hTS : T ⊆ S := filter_subset _ _
  have haT : a ∈ T := mem_filter.mpr ⟨ha, Walk.nil, by simpa using ha⟩
  have hbT : b ∉ T := fun h ↦ hab (mem_filter.mp h).2
  have hclosed : ∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T := by
    intro x hx y hy hxy
    obtain ⟨w, hw⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨hy, w.concat hxy, ?_⟩
    intro z hz
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with h | rfl
    · exact hw z h
    · exact hy
  have hcard := card_sdiff_add_card_eq_card hTS
  have hp : 0 < T.card := card_pos.mpr ⟨_,haT⟩
  have hp' : 0 < (S \ T).card := card_pos.mpr ⟨_,mem_sdiff.mpr ⟨hb,hbT⟩⟩
  by_cases hk : k ≤ T.card
  · exact ⟨T, by omega, hk, fence_restrict hF hTS hclosed⟩
  · refine ⟨S \ T, by omega, by omega, fence_restrict hF sdiff_subset ?_⟩
    intro x hx y hy hxy
    exact mem_sdiff.mpr ⟨hy, fun hyT ↦ (mem_sdiff.mp hx).2
      (hclosed y hyT x (mem_sdiff.mp hx).1 hxy.symm)⟩

private theorem shrink {k t : ℕ} (hk : 0 < k) (hc : ShortCycles G t) (S : Finset V)
    (hS : k ≤ S.card) (hF : Fence G t S) :
    ∃ T : Finset V, k ≤ T.card ∧ T.card ≤ 2*k ∧ Fence G t T := by
  classical
  by_cases hsmall : S.card ≤ 2*k
  · exact ⟨S,hS,hsmall,hF⟩
  by_cases hj : Joined G S
  · obtain ⟨_,_,p,hp,_,ho,hh⟩ := hF
    obtain ⟨v,hv,hf⟩ := connected_step_aux hc (card_pos.mp (by omega)) hj p hp ho hh
    have h := card_erase_of_mem hv
    exact shrink hk hc (S.erase v) (by omega) hf
  · obtain ⟨T,hlt,hkT,hf⟩ := disconnected_step (lt_of_not_ge hsmall) hF hj
    exact shrink hk hc T hkT hf
termination_by S.card
 decreasing_by all_goals omega

/-- One batch removes between `k` and `2k` vertices, duplicating at most `t+2`
vertices.  All edges out of the batch end on this one short path. -/
theorem separator [Fintype V] {k t : ℕ} (hk : 0 < k) (hc : ShortCycles G t)
    (hlarge : 2*k < Fintype.card V) :
    ∃ S B : Finset V, k ≤ S.card ∧ S.card ≤ 2*k ∧ B.card ≤ t+2 ∧
      ∀ x ∈ S, ∀ y, G.Adj x y → y ∉ S → y ∈ B := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v := Classical.choice this
  let U := (univ : Finset V).erase v
  have hU : U.card = Fintype.card V - 1 := by simp [U]
  have hF : Fence G t U := by
    refine ⟨v,v,Walk.nil,Walk.IsPath.nil,by simp,by simp [U],?_⟩
    intro x hx y hxy hy
    simpa [U] using hy
  obtain ⟨S,hS,hSk,a,b,p,hp,hl,ho,hh⟩ := shrink hk hc U (by omega) hF
  refine ⟨S,p.support.toFinset,hS,hSk,?_, fun x hx y hxy hy ↦ List.mem_toFinset.mpr (hh x hx y hxy hy)⟩
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  omega

end
end EG.Bags
