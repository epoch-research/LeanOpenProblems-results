import Submission.PathsRows

/-! # Matching incoming ports to outgoing ports farther from the pivot

Send the incoming port of block `j` to the outgoing port of block `j+1`
in the same row, when both exist. An unmatched outgoing must be in block
zero. An unmatched incoming must be in the last block or immediately before
an incomplete last block. The row and the increasing distance force every
matched turn to expand the rank interval strictly.
-/
namespace EGSolve.PathConstruction.Rows
open SimpleGraph Function EG184Winding
variable {V : Type*} {G : SimpleGraph V} {r : V → ℕ} (T : Rows G r)

abbrev tail (e : G.edgeSet) := (T.O.dart e).fst
abbrev tip (e : G.edgeSet) := (T.O.dart e).snd

def block (d : G.Dart) := (T.port.symm d).2.val / 2

private lemma block_port (k) (i : Fin (T.size k)) : T.block (T.port ⟨k,i⟩) = i.val/2 := by
  unfold block
  rw [T.port.symm_apply_apply]

private lemma block_lt (d : G.Dart) : 2*T.block d < T.size (row r d) := by
  obtain ⟨⟨k,i⟩,rfl⟩ := T.port.surjective d
  rw [T.row_port, T.block_port]; omega

private lemma eq_of_block {d f : G.Dart} (hk : row r d = row r f) (hb : T.block d = T.block f)
    (ho : Out T.O d ↔ Out T.O f) : d = f := by
  obtain ⟨⟨k,i⟩,rfl⟩ := T.port.surjective d
  obtain ⟨⟨l,j⟩,rfl⟩ := T.port.surjective f
  rw [T.row_port, T.row_port] at hk; subst l
  rw [T.block_port, T.block_port] at hb
  by_cases h : i = j
  · rw [h]
  · have hh := T.opposite k i j hb h
    tauto

private lemma width_lt {d f : G.Dart} (hk : row r d = row r f) (hb : T.block d < T.block f) :
    width r d < width r f := by
  obtain ⟨⟨k,i⟩,rfl⟩ := T.port.surjective d
  obtain ⟨⟨l,j⟩,rfl⟩ := T.port.surjective f
  rw [T.row_port, T.row_port] at hk; subst l
  rw [T.block_port, T.block_port] at hb
  exact T.increasing k (show i.val < j.val by omega)

private lemma full (k : V × Bool) (b : ℕ) (h : 2*b+1 < T.size k) :
    (∃ d, row r d = k ∧ T.block d = b ∧ Out T.O d) ∧
    (∃ d, row r d = k ∧ T.block d = b ∧ ¬Out T.O d) := by
  let i : Fin (T.size k) := ⟨2*b, by omega⟩
  let j : Fin (T.size k) := ⟨2*b+1, h⟩
  have hi : i.val / 2 = b := by dsimp [i]; omega
  have hj : j.val / 2 = b := by dsimp [j]; omega
  have hh := T.opposite k i j (hi.trans hj.symm) (by intro he; have := congrArg Fin.val he; dsimp [i,j] at this; omega)
  have bi := (T.block_port k i).trans hi
  have bj := (T.block_port k j).trans hj
  by_cases ho : Out T.O (T.port ⟨k,i⟩)
  · exact ⟨⟨_,T.row_port ..,bi,ho⟩,⟨_,T.row_port ..,bj,hh.mp ho⟩⟩
  · exact ⟨⟨_,T.row_port ..,bj,not_not.mp (ho ∘ hh.mpr)⟩,⟨_,T.row_port ..,bi,ho⟩⟩

/-- The partial successor relation on oriented edges. -/
def Step (e f : G.edgeSet) : Prop :=
  row r (T.O.dart e).symm = row r (T.O.dart f) ∧ T.block (T.O.dart e).symm + 1 = T.block (T.O.dart f)

lemma follows {e f : G.edgeSet} (h : T.Step e f) : T.tip e = T.tail f :=
  congrArg (fun k : V × Bool => k.1) h.1

lemma right_unique : Relator.RightUnique T.Step := by
  intro e f g hf hg
  exact T.O.dart_injective <| T.eq_of_block (hf.1.symm.trans hg.1) (hf.2.symm.trans hg.2)
    (iff_of_true (out_dart ..) (out_dart ..))

lemma left_unique : Relator.LeftUnique T.Step := by
  intro e f g he hf
  have h := T.eq_of_block (he.1.trans hf.1.symm) (by have := he.2; have := hf.2; omega)
    (iff_of_false (not_out_symm T.O e) (not_out_symm T.O f))
  simpa only [rep_symm, rep_dart] using congrArg rep h

lemma grows {e f : G.edgeSet} (h : T.Step e f) : width r (T.O.dart e) < width r (T.O.dart f) := by
  have hw := T.width_lt h.1 (show T.block (T.O.dart e).symm < T.block (T.O.dart f) by have := h.2; omega)
  change Nat.dist (r (T.tip e)) (r (T.tail e)) < _ at hw
  rwa [Nat.dist_comm] at hw

/-- The new tip is beyond the old tail, on the side away from the pivot. -/
lemma nested (hr : Injective r) {e f : G.edgeSet} (h : T.Step e f) :
    (r (T.tip f) < r (T.tail e) ∧ r (T.tail e) < r (T.tip e)) ∨
    (r (T.tip e) < r (T.tail e) ∧ r (T.tail e) < r (T.tip f)) := by
  have hf := T.follows h
  have hs : decide (r (T.tip e) < r (T.tail e)) = decide (r (T.tail f) < r (T.tip f)) :=
    congrArg (fun k : V × Bool => k.2) h.1
  have hn := (hr.ne (T.O.dart e).fst_ne_snd : r (T.tail e) ≠ r (T.tip e))
  have hw := T.grows h
  change Nat.dist (r (T.tail e)) (r (T.tip e)) < Nat.dist (r (T.tail f)) (r (T.tip f)) at hw
  rw [← hf] at hw hs
  simp only [Nat.dist] at hw
  simp only [decide_eq_decide] at hs
  omega

def IsStart (e : G.edgeSet) := ∀ i, ¬ T.Step i e
def IsEnd (e : G.edgeSet) := ∀ i, ¬ T.Step e i

private lemma start_block {e : G.edgeSet} (he : T.IsStart e) : T.block (T.O.dart e) = 0 := by
  let d := T.O.dart e
  by_contra hn
  have hd := T.block_lt d
  have hn' : T.block d ≠ 0 := hn
  obtain ⟨u,hk,hb,hu⟩ := (T.full (row r d) (T.block d - 1) (by omega)).2
  apply he (rep u)
  have hs : (T.O.dart (rep u)).symm = u := by rw [(not_out_iff ..).mp hu, Dart.symm_symm]
  rw [Step, hs]
  exact ⟨hk, show T.block u + 1 = T.block d by omega⟩

private lemma end_block {e : G.edgeSet} (he : T.IsEnd e) :
    T.size (row r (T.O.dart e).symm) ≤ 2*(T.block (T.O.dart e).symm + 1)+1 := by
  let d := (T.O.dart e).symm
  by_contra! hn
  obtain ⟨u,hk,hb,hu⟩ := (T.full (row r d) (T.block d+1) hn).1
  apply he (rep u)
  rw [Step, show T.O.dart (rep u) = u from hu]
  exact ⟨hk.symm, hb.symm⟩

/-- Start edges have distinct (tail, side) codes. -/
def startCode (e : G.edgeSet) := row r (T.O.dart e)

lemma start_inj {e f : G.edgeSet} (he : T.IsStart e) (hf : T.IsStart f)
    (h : T.startCode e = T.startCode f) : e = f :=
  T.O.dart_injective <| T.eq_of_block h ((T.start_block he).trans (T.start_block hf).symm)
    (iff_of_true (out_dart ..) (out_dart ..))

/-- End edges have distinct (tip, side, is-before-the-spare) codes. -/
def endCode (e : G.edgeSet) : V × (Bool × Bool) :=
  let d := (T.O.dart e).symm
  (T.tip e, (row r d).2, decide (2*(T.block d+1) < T.size (row r d)))

lemma end_inj {e f : G.edgeSet} (he : T.IsEnd e) (hf : T.IsEnd f)
    (h : T.endCode e = T.endCode f) : e = f := by
  let d := (T.O.dart e).symm
  let u := (T.O.dart f).symm
  have hk : row r d = row r u := Prod.ext (congrArg (fun z : V × (Bool × Bool) => z.1) h)
    (congrArg (fun z : V × (Bool × Bool) => z.2.1) h)
  have hx : decide (2*(T.block d+1) < T.size (row r d)) = decide (2*(T.block u+1) < T.size (row r u)) :=
    congrArg (fun z : V × (Bool × Bool) => z.2.2) h
  have h₁ : T.size (row r d) ≤ 2*(T.block d+1)+1 := T.end_block he
  have h₂ : T.size (row r u) ≤ 2*(T.block u+1)+1 := T.end_block hf
  have h₃ := T.block_lt d
  have h₄ := T.block_lt u
  rw [hk] at h₁ h₃ hx
  have hb : T.block d = T.block u := by simp only [decide_eq_decide] at hx; omega
  have eq := T.eq_of_block hk hb (iff_of_false (not_out_symm T.O e) (not_out_symm T.O f))
  simpa only [d,u,rep_symm,rep_dart] using congrArg rep eq

end EGSolve.PathConstruction.Rows
