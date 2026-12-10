import Submission.D713LightPaths

/-! Read the states and links from the guarded walks. Positions following a
step lie in its walk's foot; a point is shared only at position zero. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light.Wire
open Finset SimpleGraph Function Route
open scoped Classical
noncomputable section
variable {V Z : Type} {J : SimpleGraph V} {l : Labels V Z} {x : Fin 7 ↪ V} {a : Gadget.Flag → V} {base : Finset (V ⊕ Z)}
variable (P : Tracks J l len (fun f : Gadget.Flag ↦ x f.1) a base)

abbrev index (f : Gadget.Flag) (i : Fin (len+1)) : St := ⟨f.1,Fin.cases none (fun k ↦ some (f.2,k)) i⟩

def code : St → Fin 7 ⊕ Gadget.Link len
  | ⟨i,none⟩ => .inl i
  | ⟨i,some (j,k)⟩ => .inr (⟨i,j⟩,k)

theorem code_inj : Injective code := by
  let dec : Fin 7 ⊕ Gadget.Link len → St := Sum.elim (fun i ↦ ⟨i,none⟩) (fun j ↦ ⟨j.1.1,some (j.1.2,j.2)⟩)
  apply LeftInverse.injective (g := dec); rintro ⟨i,_|⟨j,k⟩⟩ <;> rfl

def vtx (f : Gadget.Flag) (i : ℕ) := (P.p f).getVert i

def post (j : Gadget.Link len) := vtx P j.1 (j.2.val+1)

def state : St → V := Sum.elim x (post P) ∘ code

theorem state_at (f : Gadget.Flag) (i : Fin (len+1)) : state P (index f i) = vtx P f i.val := by
  cases i using Fin.cases with
  | zero => exact (Walk.getVert_zero _).symm
  | succ _ => rfl

theorem named_post (j : Gadget.Link len) : Sum.inl (post P j) ∈ foot l (P.p j.1) := by
  apply inl_mem_disjSum.mpr; apply List.mem_toFinset.mpr
  exact Walk.getVert_mem_tail_support (Walk.not_nil_iff_lt_length.mpr (by rw [P.length]; decide)) (Nat.succ_ne_zero _)

theorem post_inj : Injective (post P) := by
  rintro ⟨f,i⟩ ⟨g,k⟩ eqn
  by_cases h : f = g
  · subst g; refine Prod.ext rfl (Fin.ext ?_)
    have e : i.val+1 = k.val+1 := (P.valid f).1.getVert_injOn (by change i.val+1 ≤ _; rw [P.length]; exact i.isLt) (by change k.val+1 ≤ _; rw [P.length]; exact k.isLt) eqn
    exact Nat.succ.inj e
  · exact (Finset.disjoint_left.mp (P.sep f g h) (named_post P (f,i)) (eqn ▸ named_post P (g,k))).elim

theorem state_inj (pt : ∀ i, Sum.inl (x i) ∈ base) : Injective (state P) := by
  apply Injective.comp _ code_inj
  refine Sum.elim_injective.mpr ⟨x.injective,post_inj P,fun i j e ↦ ?_⟩
  exact Finset.disjoint_left.mp (P.off j.1) (named_post P j) (e ▸ pt i)

theorem end_state (f : Gadget.Flag) : state P (index f (Fin.last len)) = a f := by
  rw [state_at]; change (P.p f).getVert len = _; simpa only [P.length] using (P.p f).getVert_length

abbrev edge (j : Gadget.Link len) := s(vtx P j.1 j.2.val,post P j)

theorem adj (j : Gadget.Link len) : J.Adj (vtx P j.1 j.2.val) (post P j) := (P.p j.1).adj_getVert_succ (by rw [P.length]; exact j.2.isLt)

theorem mark_named (j : Gadget.Link len) {z} (hz : z ∈ l (edge P j)) : Sum.inr z ∈ foot l (P.p j.1) := by
  apply inr_mem_disjSum.mpr; apply mem_biUnion.mpr
  exact ⟨_,List.mem_toFinset.mpr ((P.p j.1).mk_mem_edges_iff_exists.mpr ⟨j.2.val,by rw [P.length]; exact j.2.isLt,rfl⟩),hz⟩

theorem mark_off (j : Gadget.Link len) {z} (hz : z ∈ l (edge P j)) : Sum.inr z ∉ base := Finset.disjoint_left.mp (P.off j.1) (mark_named P j hz)

theorem mark_sep {j k : Gadget.Link len} (hne : j ≠ k) : Disjoint (l (edge P j)) (l (edge P k)) := by
  obtain ⟨f,i⟩ := j; obtain ⟨g,t⟩ := k
  by_cases h : f = g
  · subst g
    have pair {i t : Fin len} (lt : i.val < t.val) : Disjoint (l (edge P (f,i))) (l (edge P (f,t))) := by
      have hi : i.val < (P.p f).edges.length := by rw [Walk.length_edges,P.length]; exact i.isLt
      have ht : t.val < (P.p f).edges.length := by rw [Walk.length_edges,P.length]; exact t.isLt
      simpa only [Walk.getElem_edges,edge,vtx,post] using List.pairwise_iff_getElem.mp (P.valid f).2 i.val t.val hi ht lt
    rcases lt_or_gt_of_ne (show i.val ≠ t.val from fun eq ↦ hne (Prod.ext rfl (Fin.ext eq))) with lt|lt
    · exact pair lt
    · exact (pair lt).symm
  · apply Finset.disjoint_left.mpr; intro z hz hz'; exact Finset.disjoint_left.mp (P.sep f g h) (mark_named P (f,i) hz) (mark_named P (g,t) hz')
end
end D713.Pack.Light.Wire
