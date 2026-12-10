import Submission.EG184.BoundaryPair

/-! # Capacitated first-fit for triples

Scan the current jobs in order. A job rejects a triple only if it is full or
already contains one of its three vertices. Charge a full job to its `T`
segments and each other rejection to one vertex occurrence. This bounds the
number of open jobs without any rounding loss per vertex or per triple.
-/

open SimpleGraph

namespace EG184.Boundary

variable {V : Type*}

/-- Forget the ordering and job boundaries, but *not* the multiplicities. -/
def packed (js : List (Job V)) : Multiset (Segment V) :=
  (js : Multiset (Job V)).bind fun j ↦ (j.segs : Multiset (Segment V))

theorem packed_cons (j : Job V) (js : List (Job V)) : packed (j :: js) = ↑j.segs + packed js := by
  simp only [packed, ← Multiset.cons_coe, Multiset.cons_bind]

theorem mem_packed {js : List (Job V)} {b : Segment V} : b ∈ packed js ↔ ∃ j ∈ js, b ∈ j.segs :=
  Multiset.mem_bind

theorem edges_packed (js : List (Job V)) : edges (packed js) = jobEdges js := Multiset.bind_assoc

theorem ends_packed (js : List (Job V)) : ends (packed js) = jobEnds js := Multiset.bind_assoc

theorem card_packed (js : List (Job V)) : (packed js).card = jobSize js := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [packed_cons, Multiset.card_add, ih]; rfl

private abbrev Bounded (js : List (Job V)) (T : ℕ) := ∀ j ∈ js, j.segs.length ≤ T

private abbrev support (j : Job V) := j.segs.flatMap fun b ↦ b.walk.support

private def Accepts (T : ℕ) (b : Segment V) (j : Job V) :=
  j.segs.length < T ∧ b.walk.support.Disjoint (support j)

/-- Try the head first, recursing on the tail only when the head rejects. -/
private theorem firstFit (b : Segment V) (hl : 2 ≤ b.walk.length) (T : ℕ) (js : List (Job V))
    (hsize : Bounded js T) :
    (∃ ks, packed ks = b ::ₘ packed js ∧ Bounded ks T ∧ ks.length = js.length) ∨
      ∀ j ∈ js, ¬Accepts T b j := by
  classical
  induction js with
  | nil => exact .inr (by simp)
  | cons j js ih =>
    obtain ⟨hj, ht⟩ := List.forall_mem_cons.mp hsize
    by_cases h : Accepts T b j
    · let k : Job V := {
        segs := b :: j.segs
        ne := by simp
        long := List.forall_mem_cons.mpr ⟨hl,j.long⟩
        simple := List.nodup_append'.mpr ⟨b.simple.support_nodup,j.simple,h.2⟩ }
      refine .inl ⟨k :: js, ?_, List.forall_mem_cons.mpr ⟨h.1, ht⟩, rfl⟩
      rw [packed_cons, packed_cons]; exact Multiset.cons_add b (j.segs : Multiset _) (packed js)
    · rcases ih ht with ⟨ks, he, hs, hlen⟩ | hh
      · refine .inl ⟨j :: ks, ?_, List.forall_mem_cons.mpr ⟨hj,hs⟩, by simp [hlen]⟩
        rw [packed_cons, packed_cons, he, Multiset.add_cons]
      · exact .inr (List.forall_mem_cons.mpr ⟨h,hh⟩)

private def hits [DecidableEq V] (x y z : V) (m : Multiset (Segment V)) :=
  (vertices m).count x + (vertices m).count y + (vertices m).count z

private theorem hits_add [DecidableEq V] (x y z : V) (m r : Multiset (Segment V)) :
    hits x y z (m + r) = hits x y z m + hits x y z r := by
  simp only [hits, vertices, Multiset.add_bind, Multiset.count_add]; omega

private theorem charge [DecidableEq V] {T : ℕ} {b : Segment V} {x y z : V}
    (hb : b.walk.support = [x,y,z]) (j : Job V) (hbad : ¬Accepts T b j) :
    T ≤ hits x y z j.segs * T + j.segs.length := by
  by_cases hc : j.segs.length < T
  · have hh : 1 ≤ hits x y z j.segs := by
      by_contra! hsmall
      apply hbad
      refine ⟨hc, List.disjoint_left.mpr ?_⟩
      intro v hv hvj
      have hmem : v ∈ vertices (j.segs : Multiset (Segment V)) := by
        simpa only [vertices, Multiset.coe_bind, Multiset.mem_coe] using hvj
      have hpos := Multiset.count_pos.mpr hmem
      simp only [hb, List.mem_cons, List.not_mem_nil, or_false] at hv
      unfold hits at hsmall
      rcases hv with rfl|rfl|rfl <;> omega
    have := Nat.mul_le_mul_right T hh; omega
  · omega

private theorem all_rejected [DecidableEq V] {T : ℕ} {b : Segment V} {x y z : V}
    (hb : b.walk.support = [x,y,z]) (js : List (Job V)) (hbad : ∀ j ∈ js, ¬Accepts T b j) :
    js.length * T ≤ hits x y z (packed js) * T + (packed js).card := by
  induction js with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hj,ht⟩ := List.forall_mem_cons.mp hbad
    have h₁ := charge hb j hj
    have h₂ := ih ht
    simp only [List.length_cons, Nat.succ_mul, packed_cons, hits_add, Nat.add_mul,
      Multiset.card_add, Multiset.coe_card]; omega

/-- Greedy strong coloring with capacity. The term `3*T` accounts for
conflicting open jobs and `m.card/T` for full ones. -/
theorem group [DecidableEq V] (T : ℕ) (hT : 0 < T) (m : Multiset (Segment V))
    (shape : ∀ b ∈ m, ∃ y, b.walk.support = [b.start,y,b.finish])
    (load : ∀ v, (vertices m).count v ≤ T) :
    ∃ js : List (Job V), packed js = m ∧ (∀ j ∈ js, j.segs.length ≤ T) ∧
      js.length ≤ 3*T + m.card/T + 1 := by
  induction m using Multiset.induction with
  | empty => exact ⟨[],rfl,by simp,by simp⟩
  | cons b m ih =>
    obtain ⟨y,hy⟩ := shape b (Multiset.mem_cons_self ..)
    have hlen := b.walk.length_support
    rw [hy] at hlen
    have hl : 2 ≤ b.walk.length := (Nat.add_right_cancel hlen.symm : b.walk.length = 2).ge
    have hm (v) : (vertices m).count v ≤ T := by
      have h := load v; simp only [vertices, Multiset.cons_bind, Multiset.count_add] at h ⊢; omega
    obtain ⟨js,he,hs,hk⟩ := ih (fun c h ↦ shape c (Multiset.mem_cons_of_mem h)) hm
    have hdiv : m.card / T ≤ (m.card + 1) / T := Nat.div_le_div_right (Nat.le_succ _)
    rcases firstFit b hl T js hs with ⟨ks,he',hs',hk'⟩ | hbad
    · exact ⟨ks, by rw [he', he], hs', by rw [hk', Multiset.card_cons]; omega⟩
    · let j : Job V := {
        segs := [b]
        ne := by simp
        long := by simpa using hl
        simple := by simpa using b.simple.support_nodup }
      refine ⟨j :: js, ?_, List.forall_mem_cons.mpr ⟨hT,hs⟩, ?_⟩
      · rw [packed_cons, he]; exact Multiset.singleton_add ..
      · have hc := all_rejected hy js hbad
        rw [he] at hc
        have hhit : hits b.start y b.finish m ≤ 3*T := by
          unfold hits; have := hm b.start; have := hm y; have := hm b.finish; omega
        have hmul := hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T hhit) _)
        have hd := (Nat.le_div_iff_mul_le hT).mpr hmul
        rw [Nat.mul_comm (3*T) T, Nat.mul_add_div hT] at hd
        simp only [List.length_cons, Multiset.card_cons]; omega

end EG184.Boundary
