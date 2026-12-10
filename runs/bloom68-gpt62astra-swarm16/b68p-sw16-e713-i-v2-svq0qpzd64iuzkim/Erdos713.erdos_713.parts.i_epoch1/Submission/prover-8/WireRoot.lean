import Submission.WireLabels

/-! Exact rerooting and reversal on actual dart words. The incidence-direction issue
matters: for a collision with a *vertex*, reverse at that vertex, NOT necessarily
at the end of the dart one used to test an edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos713.WireConflict.Net
universe u v w
variable {V : Type u} {E : Type v} {L : Type w} (G : Net V E)

abbrev period (k : ℕ) := (k+1)+(k+1)

def dart {k : ℕ} (c : G.Closed (period k)) (i : ℕ) : E :=
  c.2.1.1[i % period k]'(by rw [c.2.1.2]; exact Nat.mod_lt _ (by unfold period; omega))

private theorem cast_word {n m : ℕ} (h : n = m) (c : G.Closed n) :
    ((Equiv.cast (congrArg G.Closed h)) c).2.1.1 = c.2.1.1 := by subst m; rfl

private theorem rotate_word (a b : ℕ) (c : G.Closed (a+b)) :
    (G.rotate a b c).2.1.1 = c.2.1.1.drop a ++ c.2.1.1.take a := rfl

theorem rotateAt_word {n a : ℕ} (ha : a ≤ n) (c : G.Closed n) :
    (G.rotateAt n a ha c).2.1.1 = c.2.1.1.rotate a := by
  simp only [rotateAt,Equiv.trans_apply]
  rw [G.cast_word (Nat.sub_add_cancel ha), G.rotate_word, G.cast_word (Nat.add_sub_of_le ha).symm]
  exact (List.rotate_eq_drop_append_take (by simpa only [c.2.1.2] using ha)).symm

theorem dart_rotate {k a : ℕ} (ha : a ≤ period k) (c : G.Closed (period k)) (i : ℕ) :
    G.dart (G.rotateAt _ a ha c) i = G.dart c (i+a) := by
  unfold dart
  rw [List.getElem_of_eq (G.rotateAt_word ha c), List.getElem_rotate]
  simp only [c.2.1.2, Nat.mod_add_mod]

variable {G} (R : G.Reversal)

theorem dart_reverse {k i : ℕ} (hi : i < period k) (c : G.Closed (period k)) :
    G.dart (R.closed _ c) i = R.flip (G.dart c (period k - 1 - i)) := by
  have hj : period k - 1 - i < period k := by unfold period; omega
  unfold dart
  change (c.2.1.1.reverse.map R.flip)[i % period k]'(by simpa only [List.length_map,List.length_reverse,c.2.1.2] using Nat.mod_lt i (show 0 < period k by unfold period; omega)) = _
  simp only [Nat.mod_eq_of_lt hi, List.getElem_map, List.getElem_reverse, c.2.1.2, Nat.mod_eq_of_lt hj]

variable (G)

theorem src_zero {k : ℕ} (c : G.Closed (period k)) : G.src (G.dart c 0) = c.1 := by
  rcases c with ⟨x,⟨⟨l,h⟩,hp⟩⟩
  cases l with
  | nil => simp [period] at h
  | cons e l => exact hp.1

/-- The inverse split view really spells the cyclic word in the asserted order. -/
theorem view_word {k : ℕ} (v : G.View k) :
    ((G.view k).symm v).2.1.1 = v.2.2.1.1 :: v.2.2.2.2.1.1.1 ++ v.2.2.2.2.2.1.1 := by
  rcases v with ⟨x,y,e,z,p,q⟩
  let d : G.Closed (1+((k+1)+k)) := ⟨x, (G.split 1 _ x x).symm
      ⟨y,(G.step x y).symm e,(G.split _ _ y x).symm ⟨z,p,q⟩⟩⟩
  exact G.cast_word (show 1+((k+1)+k) = period k by unfold period; omega) d

/-- The dart at phase zero is the one to which the incoming load bound applies. -/
theorem view_dart {k : ℕ} (c : G.Closed (period k)) : G.dart c 0 = (G.view k c).2.2.1.1 := by
  have h := G.view_word (G.view k c)
  rw [Equiv.symm_apply_apply] at h
  unfold dart
  rw [List.getElem_of_eq h]
  simp

theorem mem_front {k i : ℕ} (c : G.Closed (period k)) (hi : 0 < i) (hj : i ≤ k+1) :
    G.dart c i ∈ (G.view k c).2.2.2.2.1.1.1 := by
  have h := G.view_word (G.view k c)
  rw [Equiv.symm_apply_apply] at h
  have hn : i < period k := by unfold period; omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have ht : i < (G.view k c).2.2.2.2.1.1.1.length := by rw [(G.view k c).2.2.2.2.1.1.2]; omega
  unfold dart
  rw [List.getElem_of_eq h]
  simp only [Nat.mod_eq_of_lt hn,List.cons_append,List.getElem_cons_succ,List.getElem_append_left ht]
  exact List.getElem_mem ht

variable {G}
/-- A frame of reference: cut immediately before position a, then optionally read backwards. -/
def frame {k : ℕ} (d : Bool) (a : Fin (period k+1)) : G.Closed (period k) ≃ G.Closed (period k) :=
  let f := G.rotateAt _ _ (Nat.le_of_lt_succ a.2)
  if d then f.trans (R.closed _) else f

/-- Direct cyclic cleanliness with asymmetric labels. At each ordered pair of
*different* edge positions the private decoration at the first avoids the tag of the
second. At each vertex position its labels avoid every *nonincident* edge tag.
An edge tag can include its endpoint labels, decoration, and arbitrary blocker. -/
def Clean {k : ℕ} (vertex : V → Finset L) (foot tag : E → Finset L) (c : G.Closed (period k)) : Prop :=
  ∀ (a : Fin (period k)) (t : ℕ), 0 < t → t < period k →
    Disjoint (foot (G.dart c a)) (tag (G.dart c (a+t))) ∧
    (t+1 < period k → Disjoint (vertex (G.src (G.dart c a))) (tag (G.dart c (a+t))))

/-- Covers all dirty ordered pairs using at most `2*(period+1)` rooted tests. In the
backward case for a hit at an edge use the cut AFTER that edge; for a hit at a
vertex use the cut AT the vertex. In particular the reference list never needs a
reverse load bound. -/
theorem clean_of_frames {k : ℕ} (vertex : V → Finset L) (foot tag : E → Finset L)
    (hf : ∀ e, foot (R.flip e) = foot e) (ht : ∀ e, tag (R.flip e) = tag e)
    (c : G.Closed (period k))
    (h : ∀ d (a : Fin (period k+1)) t, 0 < t → t ≤ k+1 →
      let c' := frame R d a c
      Disjoint (vertex (G.src (G.dart c' 0)) ∪ foot (G.dart c' 0)) (tag (G.dart c' t))) :
    Clean vertex foot tag c := by
  intro a t hpos hlt
  have ha := a.2
  have hper : period k = 2*k+2 := by unfold period; omega
  have h0 : 0 < period k := by unfold period; omega
  let ai : Fin (period k+1) := ⟨a.1,by omega⟩
  let aj : Fin (period k+1) := ⟨a.1+1,by omega⟩
  by_cases hsmall : t ≤ k+1
  · have hh := h false ai t hpos hsmall
    simp only [frame,Bool.false_eq_true, if_false,dart_rotate, Nat.zero_add, disjoint_union_left] at hh
    simpa only [ai,Nat.add_comm t] using And.intro hh.2 (fun _ : t+1 < period k => hh.1)
  · let m := period k-t
    have hmpos : 0 < m := by dsimp [m]; omega
    have hms : m ≤ k+1 := by dsimp [m,period] at *; omega
    have hm : m < period k := by dsimp [m]; omega
    have he := h true aj m hmpos hms
    simp only [frame,if_true,Equiv.trans_apply, dart_reverse R h0, dart_reverse R hm,
      dart_rotate, hf, ht, disjoint_union_left] at he
    have start : G.dart c (period k - 1 - 0 + aj.1) = G.dart c a.1 := by
      unfold dart
      have hw : period k - 1 - 0 + aj.1 = a.1 + period k := by dsimp [aj]; omega
      simp only [hw, Nat.add_mod_right]
    have ind : period k - 1 - m + aj.1 = a.1+t := by dsimp [m,aj]; omega
    refine ⟨?_, ?_⟩
    · simpa only [start,ind] using he.2
    · intro hn
      have hmp : 0 < m-1 := by dsimp [m]; omega
      have hmt : m-1 < period k := by omega
      have hv := h true ai (m-1) hmp (by omega)
      have sameVertex : G.src (G.dart (frame R true ai c) 0) = G.src (G.dart c a.1) := by
        rw [src_zero]
        change (G.rotateAt _ a.1 _ c).1 = _
        rw [← G.src_zero (G.rotateAt _ a.1 _ c), dart_rotate, Nat.zero_add]
      simp only [] at hv
      rw [sameVertex] at hv
      simp only [frame,if_true,Equiv.trans_apply, dart_reverse R hmt,dart_rotate, ht,
        disjoint_union_left] at hv
      have idx : period k - 1 - (m-1) + ai.1 = a.1+t := by dsimp [m,ai]; omega
      simpa only [idx] using hv.1

end Erdos713.WireConflict.Net
