import Submission.Light.PLTail
import Submission.Light.PLPositions

/-! # Removing a last terminal arm or a bare last hub, with its actual path positions -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T : Page}

private theorem keepEdge {U : Page} {e : Pos×Pos} (he : e∈U.edges) : e∈U.edges ∧ e.1∈U.vertices ∧ e.2∈U.vertices :=
  ⟨he,edge_ends he⟩

def arm_tail (T : Page) (hk : 0<T.k) (g : ℕ) (hg : g∈T.hubs) (hmg : 0<T.m g) : Tail T (dropArm T g) := by
  let U := dropArm T g
  let j := T.m g-1
  let l := Link.arm g j
  have hm (i v) (h : v < T.m i) : v < U.m i ∨ i=g ∧ v=j := by
    by_cases e : i=g
    · subst i; dsimp [U,dropArm,j]; simp; omega
    · exact Or.inl (by simpa [U,dropArm,e] using h)
  have hL (p) (hp : p∈T.links) : p∈U.links ∨ p=l := by
    cases p with
    | spine i => exact Or.inl ((has_spine U i).mpr ((has_spine T i).mp hp))
    | arm i v =>
      obtain ⟨hi,hv⟩ := (has_arm ..).mp hp
      rcases hm i v hv with v'|⟨rfl,rfl⟩
      · exact Or.inl ((has_arm ..).mpr ⟨hi,v'⟩)
      · exact Or.inr rfl
  have hn : l∉U.links := by simp [l,j,U,dropArm]
  refine { g := g, l := T.k, pos := l.atPos T.k, gU := hg, gT := hg, len := hk, start := at_zero ..,
           inj := fun i hi v hv h => at_inj _ hi hv h, outside := ?_, roots := ?_, verts := ?_, edges := ?_ }
  · intro s hs _; by_cases he : s=T.k
    · rw [he,at_last _ hk]; simp [l,U,dropArm,j]
    · simp [Link.atPos,hs.ne',he,hn,U]
  · intro i _; by_cases h0 : i=0
    · subst i; simp [l,hk.ne]
    by_cases he : i=T.k <;> simp [Link.atPos,h0,he,l,hk.ne']
  · intro x hx
    cases x with
    | hub i | direct i => exact Or.inl (by simpa [U,dropArm,Page.hubs] using hx)
    | tip i v =>
      obtain ⟨hi,hv⟩ := (has_tip ..).mp hx
      rcases hm i v hv with h|⟨rfl,rfl⟩
      · exact Or.inl ((has_tip ..).mpr ⟨hi,h⟩)
      · exact Or.inr ⟨T.k,le_rfl,at_last _ hk⟩
    | mid p s =>
      obtain ⟨hl,hs,hs'⟩ := (has_mid ..).mp hx
      rcases hL p hl with h|rfl
      · exact Or.inl ((has_mid ..).mpr ⟨h,hs,hs'⟩)
      · exact Or.inr ⟨s,hs'.le,by simp only [Link.atPos,if_neg (show s≠0 by omega),if_neg hs'.ne]⟩
  · intro e he; rcases mem_union.mp he with he|he
    · exact Or.inl (keepEdge (U := U) (mem_union_left _ he))
    · obtain ⟨p,hp,hh⟩ := mem_biUnion.mp he; rcases hL p hp with h|rfl
      · exact Or.inl (keepEdge (U := U) (mem_union_right _ (mem_biUnion.mpr ⟨p,h,hh⟩)))
      · obtain ⟨s,hs,rfl⟩ := mem_image.mp hh; exact Or.inr ⟨s,mem_range.mp hs,rfl⟩

def hub_tail (T : Page) (hk : 0<T.k) (hh : T.lo+2≤T.hi) (noarm : T.m (T.hi-1)=0) :
    Tail T (T.sub T.lo (T.hi-1)) := by
  let g := T.hi-2
  let u := T.hi-1
  have he : g+1=u := by dsimp [g,u]; omega
  have hu : u+1=T.hi := by dsimp [u] <;> omega
  let U := T.sub T.lo u
  let l := Link.spine g
  let pos (s : ℕ) := if s ≤ T.k then l.atPos T.k s else .direct u
  have hg : T.lo≤g := by dsimp [g]; omega
  have hU : g∈U.hubs := mem_Ico.mpr ⟨hg,by change g<u; omega⟩
  have hT : g∈T.hubs := mem_Ico.mpr ⟨hg,by omega⟩
  have hn : u∉U.hubs := by simp [U,Page.sub,Page.hubs]
  have hnL : l∉U.links := by simp [l,U,Page.sub]; omega
  have hdiv (i) (hi : i∈T.hubs) : i∈U.hubs ∨ i=u := by
    obtain ⟨hi',hi''⟩ := mem_Ico.mp hi
    by_cases h : i=u
    · exact Or.inr h
    · exact Or.inl (mem_Ico.mpr ⟨hi',by change i<u; omega⟩)
  have hL (p) (hp : p∈T.links) : p∈U.links ∨ p=l := by
    cases p with
    | spine i =>
      obtain ⟨h₁,h₂⟩ := (has_spine ..).mp hp
      by_cases h : i=g
      · exact Or.inr (h ▸ rfl)
      · exact Or.inl ((has_spine ..).mpr ⟨h₁,by change i<u-1; omega⟩)
    | arm i j =>
      obtain ⟨hi,hj⟩ := (has_arm ..).mp hp
      rcases hdiv i hi with h|rfl
      · exact Or.inl ((has_arm ..).mpr ⟨h,hj⟩)
      · change j<T.m (T.hi-1) at hj; omega
  have atK : pos T.k=.hub u := by simp [pos,l,hk,he]
  have atL : pos (T.k+1)=.direct u := by simp [pos]
  have notDirect (s) (hs : s≤T.k) : pos s≠.direct u := by simp [pos,hs,Link.atPos,l]; split_ifs <;> simp
  refine { g := g, l := T.k+1, pos := pos, gU := hU,gT := hT,len := Nat.succ_pos _, start := by simp [pos,l],
           inj := ?_,outside := ?_,roots := ?_,verts := ?_,edges := ?_ }
  · intro i hi j hj eq
    by_cases ha : i≤T.k <;> by_cases hb : j≤T.k
    · simp only [pos,if_pos ha,if_pos hb] at eq; exact at_inj l ha hb eq
    · rw [show j=T.k+1 by omega,atL] at eq; exact (notDirect _ ha eq).elim
    · rw [show i=T.k+1 by omega,atL] at eq; exact (notDirect _ hb eq.symm).elim
    · omega
  · intro i hi hj; by_cases h : i=T.k+1
    · simpa [h,atL] using hn
    by_cases heq : i=T.k
    · simpa [heq,atK] using hn
    simp only [pos,if_pos (show i≤T.k by omega),Link.atPos,if_neg hi.ne',if_neg heq,has_mid]
    exact fun h => hnL h.1
  · intro i hi; by_cases h : i=T.k+1
    · simp [h,atL]
    simp [pos,h,show i≤T.k by omega,Link.atPos,l]; split_ifs <;> simp
  · intro x hx; cases x with
    | hub i =>
      rcases hdiv i ((has_hub ..).mp hx) with h|rfl
      · exact Or.inl ((has_hub ..).mpr h)
      · exact Or.inr ⟨T.k,Nat.le_succ _,atK⟩
    | direct i =>
      rcases hdiv i ((has_direct ..).mp hx) with h|rfl
      · exact Or.inl ((has_direct ..).mpr h)
      · exact Or.inr ⟨T.k+1,le_rfl,atL⟩
    | tip i j =>
      obtain ⟨hi,hj⟩ := (has_tip ..).mp hx; rcases hdiv i hi with h|rfl
      · exact Or.inl ((has_tip ..).mpr ⟨h,hj⟩)
      · change j<T.m (T.hi-1) at hj; omega
    | mid p s =>
      obtain ⟨hl,hs,hs'⟩ := (has_mid ..).mp hx; rcases hL p hl with h|rfl
      · exact Or.inl ((has_mid ..).mpr ⟨h,hs,hs'⟩)
      · exact Or.inr ⟨s,by omega,by simp [pos,hs'.le,Link.atPos,show s≠0 by omega,hs'.ne]⟩
  · intro e he'; rcases mem_union.mp he' with he'|he'
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he'; rcases hdiv i hi with h|rfl
      · exact Or.inl (keepEdge (U := U) (mem_union_left _ (mem_image_of_mem _ h)))
      · exact Or.inr ⟨T.k,Nat.lt_succ_self _,by rw [atK,atL]⟩
    · obtain ⟨p,hp,hh⟩ := mem_biUnion.mp he'; rcases hL p hp with h|rfl
      · exact Or.inl (keepEdge (U := U) (mem_union_right _ (mem_biUnion.mpr ⟨p,h,hh⟩)))
      · obtain ⟨s,hs,rfl⟩ := mem_image.mp hh; have h := mem_range.mp hs
        exact Or.inr ⟨s,by omega,by simp [pos,h.le,h]⟩

/-- Always delete at the right boundary: remove a final arm at the last hub
if present; otherwise the last hub, without altering any other terminal arm. -/
theorem exists_tail {T : Page} (ht : T.lo<T.hi) (hk : 2≤T.k) (hp : 0<T.p) {β : ℝ}
    (hβ : β*T.k<1) (hb : T.Budget β) : ∃ (U : Page) (D : Tail T U),
    U.lo<U.hi ∧ U.k=T.k ∧ U.Budget β ∧ U.p<T.p ∧ (D.l=T.k ∨ D.l=T.k+1) := by
  let u := T.hi-1
  have hu : u∈T.hubs := mem_Ico.mpr ⟨by dsimp [u] <;> omega,by dsimp [u] <;> omega⟩
  rcases Nat.eq_zero_or_pos (T.m u) with hn|hm
  · have hh : T.lo+2≤T.hi := by
      by_contra! hh
      have eh : T.hi=T.lo+1 := by omega
      have hub : T.hubs={u} := by ext; simp [Page.hubs,u,eh]
      simp [Page.p,hub,hn,eh] at hp
    refine ⟨_,hub_tail T (by omega) hh hn,by change T.lo<u; dsimp [u]; omega,rfl,
      budget_sub hb le_rfl (by omega),p_sub_lt le_rfl (by omega) (by omega) (Or.inr (by omega)),Or.inr rfl⟩
  · exact ⟨_,arm_tail T (by omega) u hu hm,ht,rfl,budget_dropArm hb hβ.le hm,by have := dropArm_p T hu hm; omega,Or.inl rfl⟩

end
end PP.PL
