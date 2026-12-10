import Submission.WireConflict

/-! Deleting the first dart of a clean cycle gives a literal path certificate,
with no accidental pairwise use of an original label, avoiding the omitted
dart's blocker, which is allowed to meet that very dart's decoration. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos713.WireConflict.Net
universe u v w
variable {V : Type u} {E : Type v} {L : Type w} {G : Net V E}

/-- Vertex at position `a` is not the END of edge `b`. -/
private def Away {n : ℕ} (a b : Fin n) : Prop :=
  b.val + 1 ≠ a.val ∧ ¬(b.val + 1 = n ∧ a.val = 0)

private theorem clean_pair {k : ℕ} {v : V → Finset L} {f tag : E → Finset L}
    {c : G.Closed (period k)} (h : Clean v f tag c) (a b : Fin (period k)) (hd : a ≠ b) :
    Disjoint (f (G.dart c a)) (tag (G.dart c b)) ∧
      (Away a b → Disjoint (v (G.src (G.dart c a))) (tag (G.dart c b))) := by
  have ha := a.isLt; have hb := b.isLt
  have hne : a.val ≠ b.val := fun H => hd (Fin.ext H)
  by_cases hl : a.val < b.val
  · have hc := h a (b.val-a.val) (by omega) (by omega)
    rw [Nat.add_sub_of_le hl.le] at hc
    exact ⟨hc.1,fun hab => hc.2 (by unfold Away at hab; omega)⟩
  · let t := (period k - a.val)+b.val
    have hc := h a t (by dsimp only [t]; omega) (by dsimp only [t]; omega)
    have hi : a.val+t = period k+b.val := by dsimp only [t]; omega
    have hk : G.dart c (a.val+t) = G.dart c b := by unfold dart; simp only [hi,Nat.add_mod_left]
    rw [hk] at hc
    exact ⟨hc.1,fun hab => hc.2 (by dsimp only [t]; unfold Away at hab; omega)⟩

/-- Removing the first occurrence, without quotienting darts by endpoint pair. -/
def returnWalk {k : ℕ} (c : G.Closed (period k)) :
    G.Walk (period k-1) (G.dst (G.dart c 0)) (G.src (G.dart c 0)) := by
  rcases c with ⟨x,⟨⟨l,hl⟩,hc⟩⟩
  cases l with
  | nil => simp [period] at hl
  | cons e l =>
    change G.Walk _ (G.dst e) (G.src e)
    exact ⟨⟨l,by simp only [List.length_cons] at hl; omega⟩,hc.1.symm ▸ hc.2⟩

/-- A return word with its two endpoint states, all its footprints, and a genuine
edge-specific forbidden-list guarantee. Internal state labels are the sources of the
return word except its first source: its target is the source of the omitted dart. -/
structure SafeReturn (v : V → Finset L) (f block : E → Finset L) (n : ℕ) (e : E) where
  path : G.Walk n (G.dst e) (G.src e)
  states : ((e :: path.1.1).map fun b => v (G.src b)).Pairwise Disjoint
  interiors : (path.1.1.map f).Pairwise Disjoint
  separate : ∀ b ∈ path.1.1, ∀ d ∈ e :: path.1.1, Disjoint (f b) (v (G.src d))
  unblockFoot : ∀ b ∈ path.1.1, Disjoint (f b) (block e)
  unblockState : ∀ d ∈ path.1.1.tail, Disjoint (v (G.src d)) (block e)

/-- The cyclic count's cleanliness notion implies an ordinary entirely clean return
path, not just a bound on some encoding of closed walks. -/
def cleanReturn {k : ℕ} (hk : 0 < k) {v : V → Finset L} {f block : E → Finset L}
    (hlocal : ∀ e, Disjoint (f e) (v (G.src e))) (c : G.Closed (period k))
    (H : Clean v f (G.tagged v f block) c) : SafeReturn (G := G) v f block (period k-1) (G.dart c 0) := by
  let tag := G.tagged v f block
  have hper : 2 < period k := by unfold period; omega
  have sv e : v (G.src e) ⊆ tag e := subset_trans subset_union_left subset_union_left
  have sf e : f e ⊆ tag e := subset_trans subset_union_left subset_union_right
  have sb e : block e ⊆ tag e := subset_trans subset_union_right subset_union_right
  have Hstates (a b : Fin (period k)) (hab : a ≠ b) :
      Disjoint (v (G.src (G.dart c a))) (v (G.src (G.dart c b))) := by
    have ha := a.2; have hb := b.2
    by_cases huv : Away a b
    · exact ((clean_pair H a b hab).2 huv).mono_right (sv _)
    · have hvu : Away b a := by unfold Away at *; omega
      exact (((clean_pair H b a hab.symm).2 hvu).mono_right (sv _)).symm
  have Hfeet (a b : Fin (period k)) (hab : a ≠ b) := ((clean_pair H a b hab).1).mono_right (sf _)
  have Hmixed (a b : Fin (period k)) : Disjoint (f (G.dart c a)) (v (G.src (G.dart c b))) := by
    by_cases hab : a=b
    · subst b; exact hlocal _
    · exact ((clean_pair H a b hab).1).mono_right (sv _)
  have Hbf (a : Fin (period k)) (ha : 0 < a.val) : Disjoint (f (G.dart c a)) (block (G.dart c 0)) := by
    exact ((clean_pair H a ⟨0,by omega⟩ (by intro h; have hh : a.val = 0 := congrArg Fin.val h; omega)).1).mono_right (sb _)
  have Hbv (a : Fin (period k)) (ha : 1 < a.val) : Disjoint (v (G.src (G.dart c a))) (block (G.dart c 0)) := by
    have hh := clean_pair H a ⟨0,by omega⟩ (by intro h; have hh : a.val = 0 := congrArg Fin.val h; omega)
    exact (hh.2 (by unfold Away; simp; omega)).mono_right (sb _)
  let p := returnWalk c
  have heq : G.dart c 0 :: p.1.1 = c.2.1.1 := by
    rcases c with ⟨x,⟨⟨l,hl⟩,hc⟩⟩
    cases l with
    | nil => simp [period] at hl
    | cons e l => rfl
  let l := G.dart c 0 :: p.1.1
  have hlen : l.length = period k := (congrArg List.length heq).trans c.2.1.2
  have idx (i : ℕ) (hi : i < l.length) : l[i] = G.dart c i := by
    unfold dart
    rw [List.getElem_of_eq heq]
    simp only [Nat.mod_eq_of_lt (hlen ▸ hi)]
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map,show (G.dart c 0 :: p.1.1) = l from rfl,idx]
    exact Hstates ⟨i,hlen ▸ hi⟩ ⟨j,hlen ▸ hj⟩ (by intro h; have hh : i = j := congrArg Fin.val h; omega)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    have hi' : i+1 < l.length := by simpa [l] using hi
    have hj' : j+1 < l.length := by simpa [l] using hj
    change Disjoint (p.1.1.map f)[i] (p.1.1.map f)[j]
    simp only [List.getElem_map]
    change Disjoint (f l[i+1]) (f l[j+1])
    rw [idx _ hi',idx _ hj']
    exact Hfeet ⟨i+1,hlen ▸ hi'⟩ ⟨j+1,hlen ▸ hj'⟩ (by intro h; have hh : i+1 = j+1 := congrArg Fin.val h; omega)
  · intro b hb d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
    have hi' : i+1 < l.length := by simpa [l] using hi
    change Disjoint (f l[i+1]) (v (G.src l[j]))
    rw [idx _ hi',idx _ hj]
    exact Hmixed ⟨_,hlen ▸ hi'⟩ ⟨_,hlen ▸ hj⟩
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
    have hi' : i+1 < l.length := by simpa [l] using hi
    change Disjoint (f l[i+1]) _
    rw [idx _ hi']
    exact Hbf ⟨_,hlen ▸ hi'⟩ (by simp)
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
    have hi' : i+2 < l.length := by change i+2 < p.1.1.length+1; rw [List.length_tail] at hi; omega
    change Disjoint (v (G.src p.1.1.tail[i])) _
    rw [List.getElem_tail]
    change Disjoint (v (G.src l[i+2])) _
    rw [idx _ hi']
    exact Hbv ⟨_,hlen ▸ hi'⟩ (by simp)

end Erdos713.WireConflict.Net
