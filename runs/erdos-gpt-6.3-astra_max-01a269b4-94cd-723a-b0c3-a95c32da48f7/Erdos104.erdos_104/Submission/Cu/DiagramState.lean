import Submission.Cu.Shapes

/-! Finite states of the disjoint-subset table and the triangle of their dependencies. -/

noncomputable section
namespace Erdos104.Cu.Extract

variable {K ι : Type} [Field K] [CharZero K]

def fixed (D : Dr K) (p : Pt K) := D p.1 = 0 ∧ D p.2 = 0

variable {a b c p : Pt K} {D : Dr K}

omit [CharZero K] in
theorem reverse_inc (h : onC a p) : onC p a := by
  unfold onC at *
  rw [← neg_sub p.1, ← neg_sub p.2, neg_mul_neg, h]

omit [CharZero K] in
theorem different (h : deltaN p a b ≠ 0) : a ≠ b := by
  rintro rfl
  simp [deltaN, mul_comm] at h

private theorem square_eq (h : onC a p) (ha : fixed D a) :
    D p.1 + (p.1 - a.1)^2 * D p.2 = 0 := by
  have e := congrArg D h
  rw [D.leibniz, map_sub, map_sub, ha.1, ha.2, sub_zero, sub_zero,
    smul_eq_mul, smul_eq_mul, D.map_one_eq_zero] at e
  have u := congrArg ((p.1 - a.1) * ·) e
  rw [mul_add, ← mul_assoc, ← mul_assoc, h, one_mul, mul_zero, ← sq, add_comm] at u
  exact u

/-- A derivation killing two distinct unit partners kills their common neighbor.
If the two tangent equations coincide, the neighbor is a midpoint. -/
theorem common (h : onC a p) (g : onC b p) (hne : a ≠ b)
    (ha : fixed D a) (hb : fixed D b) : fixed D p := by
  have u := square_eq h ha
  have v := square_eq g hb
  have h1 : D p.1 = 0 := by
    by_cases he : (p.1 - a.1)^2 = (p.1 - b.1)^2
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
      · have h2 : p.2 - a.2 = p.2 - b.2 := by
          apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h)
          rw [h, he, g]
        exact (hne (Prod.ext (sub_right_inj.mp he) (sub_right_inj.mp h2))).elim
      · have e := congrArg D he
        rw [map_sub, map_neg, map_sub, ha.1, hb.1, sub_zero] at e
        have z : 2 * D p.1 = 0 := by rw [two_mul, add_eq_zero_iff_eq_neg]; exact e
        exact (mul_eq_zero.mp z).resolve_left two_ne_zero
    · have e : ((p.1 - a.1)^2 - (p.1 - b.1)^2) * D p.2 = 0 := by
        rw [sub_mul, sub_eq_zero]
        exact add_left_cancel (u.trans v.symm)
      have e2 := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr he)
      simpa only [e2, mul_zero, add_zero] using u
  rw [h1, zero_add] at u
  exact ⟨h1, (mul_eq_zero.mp u).resolve_left (pow_ne_zero _ (left_ne_zero_of_mul_eq_one h))⟩

/-- Three reserved markers. Every state uses all single markers for the two
input rows, and all ordered pairs of distinct markers for the output row. -/
abbrev Marks (ι : Type) := Fin 3 ↪ ι
abbrev Row := Fin 3 ⊕ Fin 3 ⊕ {v : Fin 3 × Fin 3 // v.1 ≠ v.2}
abbrev Slot := Row × Bool

def clean (m : Marks ι) (I : Finset ι) : Prop := ∀ i, m i ∉ I

variable [DecidableEq ι] {m : Marks ι} {I J : Finset ι} {i j : Fin 3}

def tag (m : Marks ι) (I : Finset ι) (i : Fin 3) := insert (m i) I

def tags (m : Marks ι) (I : Finset ι) (i j : Fin 3) := tag m (tag m I j) i

theorem clean_union (h : clean m I) (g : clean m J) : clean m (I ∪ J) :=
  fun i e ↦ (Finset.mem_union.mp e).elim (h i) (g i)

theorem tag_ne (h : clean m I) (hne : i ≠ j) : tag m I i ≠ tag m I j := by
  intro e
  have hi : m i ∈ tag m I j := e ▸ Finset.mem_insert_self (m i) I
  exact (Finset.mem_insert.mp hi).elim (fun u ↦ hne (m.injective u)) (h i)

theorem tag_disjoint (hi : clean m I) (hj : clean m J) (hd : Disjoint I J) (hne : i ≠ j) :
    Disjoint (tag m I i) (tag m J j) := by
  refine Finset.disjoint_insert_left.mpr ⟨?_, Finset.disjoint_insert_right.mpr ⟨hi j, hd⟩⟩
  intro e
  exact (Finset.mem_insert.mp e).elim (fun h ↦ hne (m.injective h)) (hj i)

theorem tag_union : tag m I i ∪ tag m J j = tags m (I ∪ J) i j := by
  rw [tag, tag, Finset.insert_union, Finset.union_insert]; rfl

theorem tags_comm : tags m I i j = tags m I j i := Finset.insert_comm _ _ _

variable {t : Table K ι}

omit [CharZero K] in
theorem tagged_cell (t : Table K ι) (hi : clean m I) (hj : clean m J) (hd : Disjoint I J)
    (hne : i ≠ j) : Cell (t.P (tag m I i) (tag m J j)) (t.A (tag m I i))
      (t.B (tag m J j)) (t.C (tags m (I ∪ J) i j)) := by
  rw [← tag_union]
  exact t.cell _ _ (tag_disjoint hi hj hd hne)

def points (t : Table K ι) (m : Marks ι) (I : Finset ι) : Row → Pt K
  | .inl i => t.A (tag m I i)
  | .inr (.inl i) => t.B (tag m I i)
  | .inr (.inr v) => t.C (tags m I v.1.1 v.1.2)

def state (t : Table K ι) (m : Marks ι) (I : Finset ι) (s : Slot) : K :=
  if s.2 then (points t m I s.1).1 else (points t m I s.1).2

omit [CharZero K] in
theorem state_st (t : Table K ι) (m : Marks ι) (I : Finset ι) (s : Slot) :
    t.st (state t m I s) ∈ Set.range (state t m I) := by
  rcases s with ⟨r,b⟩
  have h : swaps t.st (points t m I r) := by
    rcases r with i | i | v
    · exact t.sa _
    · exact t.sb _
    · exact t.sc _
  cases b
  · exact ⟨(r,true), h.2.symm⟩
  · exact ⟨(r,false), h.1.symm⟩

def stillA (t : Table K ι) (m : Marks ι) (I : Finset ι) (D : Dr K) :=
  ∀ i, fixed D (t.A (tag m I i))

def stillB (t : Table K ι) (m : Marks ι) (I : Finset ι) (D : Dr K) :=
  ∀ i, fixed D (t.B (tag m I i))

def stillC (t : Table K ι) (m : Marks ι) (I : Finset ι) (D : Dr K) :=
  ∀ i j, i ≠ j → fixed D (t.C (tags m I i j))

def still (t : Table K ι) (m : Marks ι) (I : Finset ι) (D : Dr K) :=
  stillA t m I D ∧ stillB t m I D ∧ stillC t m I D

theorem still_iff : still t m I D ↔ ∀ s, D (state t m I s) = 0 := by
  have h : still t m I D ↔ ∀ r, fixed D (points t m I r) := by
    constructor
    · rintro ⟨a,b,c⟩ (i | i | v)
      · exact a i
      · exact b i
      · exact c _ _ v.2
    · intro g
      exact ⟨fun i ↦ g (.inl i), fun i ↦ g (.inr (.inl i)),
        fun i j h ↦ g (.inr (.inr ⟨(i,j),h⟩))⟩
  rw [h]
  constructor
  · rintro g ⟨r, _ | _⟩
    · exact (g r).2
    · exact (g r).1
  · exact fun g r ↦ ⟨g (r,true), g (r,false)⟩

private theorem others (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  revert i
  decide

/-- Two splittings of the same pair of markers yield distinct vertices for `C`. -/
theorem forward (hi : clean m I) (hj : clean m J) (hd : Disjoint I J)
    (ha : stillA t m I D) (hb : stillB t m J D) : stillC t m (I ∪ J) D := by
  intro i j hn
  have h := tagged_cell t hi hj hd hn
  have g := tagged_cell t hi hj hd hn.symm
  rw [tags_comm (i := j)] at g
  refine common (reverse_inc h.ic) (reverse_inc g.ic) (fun e ↦ ?_)
    (common h.ia h.ib (different h.ab) (ha i) (hb j))
    (common g.ia g.ib (different g.ab) (ha j) (hb i))
  exact tag_ne hi hn (t.dp _ _ _ _ (tag_disjoint hi hj hd hn)
    (tag_disjoint hi hj hd hn.symm) e).1

theorem recoverA (hi : clean m I) (hj : clean m J) (hd : Disjoint I J)
    (hb : stillB t m J D) (hc : stillC t m (I ∪ J) D) : stillA t m I D := by
  intro i
  obtain ⟨j,k,hj',hk',hjk⟩ := others i
  have h := tagged_cell t hi hj hd hj'
  have g := tagged_cell t hi hj hd hk'
  refine common (reverse_inc h.ia) (reverse_inc g.ia) (fun e ↦ ?_)
    (common h.ib h.ic (different h.bc) (hb j) (hc i j hj'))
    (common g.ib g.ic (different g.bc) (hb k) (hc i k hk'))
  exact tag_ne hj hjk (t.dp _ _ _ _ (tag_disjoint hi hj hd hj')
    (tag_disjoint hi hj hd hk') e).2

theorem recoverB (hi : clean m I) (hj : clean m J) (hd : Disjoint I J)
    (hc : stillC t m (I ∪ J) D) (ha : stillA t m I D) : stillB t m J D := by
  intro i
  obtain ⟨j,k,hj',hk',hjk⟩ := others i
  have h := tagged_cell t hi hj hd hj'.symm
  have g := tagged_cell t hi hj hd hk'.symm
  refine common (reverse_inc h.ib) (reverse_inc g.ib) (fun e ↦ ?_)
    (common h.ic h.ia (different h.ca) (hc j i hj'.symm) (ha j))
    (common g.ic g.ia (different g.ca) (hc k i hk'.symm) (ha k))
  exact tag_ne hi hjk (t.dp _ _ _ _ (tag_disjoint hi hj hd hj'.symm)
    (tag_disjoint hi hj hd hk'.symm) e).1

theorem fromC (hi : clean m I) (h0 : still t m ∅ D) (hc : stillC t m I D) :
    still t m I D := by
  have e : clean m ∅ := by simp [clean]
  exact ⟨recoverA hi e (by simp) h0.2.1 (by simpa),
    recoverB e hi (by simp) (by simpa) h0.1, hc⟩

/-- Over the empty state any two of the three states determine the remaining one. -/
theorem triangle (hi : clean m I) (hj : clean m J) (hd : Disjoint I J) (h0 : still t m ∅ D) :
    (still t m I D → still t m J D → still t m (I ∪ J) D) ∧
    (still t m J D → still t m (I ∪ J) D → still t m I D) ∧
    (still t m (I ∪ J) D → still t m I D → still t m J D) := by
  have e : clean m ∅ := by simp [clean]
  refine ⟨fun a b ↦ fromC (clean_union hi hj) h0 (forward hi hj hd a.1 b.2.1), ?_, ?_⟩
  · intro b c
    have a := recoverA hi hj hd b.2.1 c.2.2
    apply fromC hi h0
    simpa only [Finset.union_empty] using forward hi e (by simp) a h0.2.1
  · intro c a
    have b := recoverB hi hj hd c.2.2 a.1
    apply fromC hj h0
    simpa only [Finset.empty_union] using forward e hj (by simp) h0.1 b

end Erdos104.Cu.Extract
