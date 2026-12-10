import Submission.Interfaces

/-! Small list and edge-set lemmas for the two physical cycle constructions. -/
namespace EG184.Kernel

open Finset

lemma left_v {a b : ℕ} {E : ES} (h : s(a,b) ∈ E) : a ∈ verts E :=
  mem_verts.mpr ⟨_,h,Sym2.mem_mk_left ..⟩
lemma right_v {a b : ℕ} {E : ES} (h : s(a,b) ∈ E) : b ∈ verts E :=
  mem_verts.mpr ⟨_,h,Sym2.mem_mk_right ..⟩
lemma swap_mem {a b : ℕ} {E : ES} : s(a,b) ∈ E ↔ s(b,a) ∈ E := by rw [Sym2.eq_swap]

/-- Edges traversed starting at `a` and then visiting `l` in order. -/
abbrev walkE (a : ℕ) (l : List ℕ) : ES := pathEdges (a::l)
@[simp] lemma walk_nil (a : ℕ) : walkE a [] = ∅ := rfl
@[simp] lemma walk_cons (a b : ℕ) (l : List ℕ) : walkE a (b::l) = insert s(a,b) (walkE b l) := by
  simp [walkE, pathEdges]

lemma walk_cut (a : ℕ) (l : List ℕ) (b : ℕ) (t : List ℕ) :
    walkE a (l ++ b::t) = walkE a (l ++ [b]) ∪ walkE b t := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih]

def finish (a : ℕ) : List ℕ → ℕ
  | [] => a
  | b::t => finish b t

lemma finish_mem (a : ℕ) (l : List ℕ) : finish a l ∈ a::l := by
  induction l generalizing a with
  | nil => simp [finish]
  | cons b t ih => exact List.mem_cons_of_mem _ (ih b)

@[simp] lemma finish_snoc (a : ℕ) (l : List ℕ) (b : ℕ) : finish a (l ++ [b]) = b := by
  induction l generalizing a with
  | nil => rfl
  | cons c t ih => exact ih c

lemma walk_snoc (a : ℕ) (l : List ℕ) (b : ℕ) :
    walkE a (l ++ [b]) = insert s(finish a l,b) (walkE a l) := by
  induction l generalizing a with
  | nil => simp [finish]
  | cons x xs ih => simp [finish, ih, Finset.insert_comm]

lemma walk_vertices {a : ℕ} {l : List ℕ} {e : Sym2 ℕ} (he : e ∈ walkE a l)
    {v : ℕ} (hv : v ∈ e) : v ∈ a::l := by
  induction l generalizing a with
  | nil => simp at he
  | cons x xs ih =>
    rw [walk_cons] at he
    rcases mem_insert.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (ih he)

lemma walk_fresh {a b : ℕ} {l : List ℕ} (hna : a ∉ b::l) : s(a,b) ∉ walkE b l :=
  fun h => hna (walk_vertices h (Sym2.mem_mk_left ..))

lemma walk_card {a : ℕ} {l : List ℕ} (hn : (a::l).Nodup) : (walkE a l).card = l.length := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [walk_cons, card_insert_of_notMem (walk_fresh hn.notMem), ih hn.tail]; rfl

lemma closing_fresh {a : ℕ} {l : List ℕ} (hn : (a::l).Nodup) (hl : 2 ≤ l.length) :
    s(finish a l,a) ∉ walkE a l := by
  obtain ⟨b,c,cs,rfl⟩ : ∃ b c cs, l = b::c::cs := by
    cases l with | nil => simp at hl | cons b l =>
      cases l with | nil => simp at hl | cons c cs => exact ⟨_,_,_,rfl⟩
  let z := finish c cs
  have hz : z ∈ c::cs := finish_mem c cs
  have haz := hn.notMem
  have hbz := hn.tail.notMem
  intro he; rw [walk_cons] at he; rcases mem_insert.mp he with he | he
  · change s(z,a) = s(a,b) at he
    rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩ | ⟨he,_⟩
    · exact haz (by simp)
    · exact hbz (he ▸ hz)
  · exact haz (walk_vertices he (Sym2.mem_mk_right ..))

lemma verts_on_path (p : Path ℕ) {v : ℕ} (hv : v ∈ p.vs) : v ∈ verts p.edges := by
  obtain ⟨a,mid,b,hn⟩ := p
  change v ∈ a::(mid ++ [b]) at hv
  change v ∈ verts (walkE a (mid ++ [b]))
  induction mid generalizing a with
  | nil => rcases List.mem_cons.mp hv with rfl | hv
           · exact left_v (b := b) (by simp)
           · obtain rfl : v = b := by simpa using hv
             exact right_v (a := a) (by simp)
  | cons c cs ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact left_v (b := c) (by simp)
    · rw [List.cons_append, walk_cons]; exact verts_mono (Finset.subset_insert ..) (ih c hn.tail hv)

end EG184.Kernel
