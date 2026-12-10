import Submission.E571.Interfaces

/-! Counts of simple paths, including the paths through a prescribed interior point. -/

namespace E571.Heavy
open Finset Function SimpleGraph
variable {V : Type} {G : SimpleGraph V} {n : ℕ}

abbrev tail (p : PathN G (n+1)) := p.sub 1 n (by omega)
abbrev second (p : PathN G (n+1)) := (tail p).start

lemma adj_second (p : PathN G (n+1)) : G.Adj p.start (second p) := p.adj 0

@[simp] lemma finish_tail (p : PathN G (n+1)) : (tail p).finish = p.finish := by
  simp [tail, PathN.finish, PathN.sub, Fin.last, Nat.add_comm]

lemma ext_tail {p q : PathN G (n+1)} (h : p.start = q.start) (ht : tail p = tail q) : p = q := by
  apply PathN.ext; funext j
  refine Fin.cases h (fun t => ?_) j
  simpa [tail, PathN.sub, Fin.succ, Nat.add_comm] using congrArg (fun z : PathN G n => z.v t) ht

section Counting
variable [Fintype V] [DecidableRel G.Adj]

open scoped Classical in
/-- Number of walks starting at `x` and ending in `Y`. This also bounds any family of simple paths. -/
noncomputable def ways (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) : ℕ → V → ℕ
  | 0, x => if x ∈ Y then 1 else 0
  | j+1, x => ∑ y ∈ G.neighborFinset x, ways G Y j y

lemma paths_le_ways (Y : Finset V) {j : ℕ} (S : Finset (PathN G j)) (x : V)
    (hx : ∀ p ∈ S, p.start = x) (hy : ∀ p ∈ S, p.finish ∈ Y) : S.card ≤ ways G Y j x := by
  classical
  induction j generalizing x with
  | zero =>
    by_cases he : S.Nonempty
    · obtain ⟨p,hp⟩ := he
      have hxy : x ∈ Y := by simpa [← hx p hp, PathN.start, PathN.finish] using hy p hp
      simp only [ways, if_pos hxy]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      apply PathN.ext; funext t
      rw [show t = 0 from Fin.ext (by simp)]; exact (hx a ha).trans (hx b hb).symm
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  | succ j ih =>
    let U := G.neighborFinset x
    have hm : ∀ p ∈ S, second p ∈ U := fun p hp => (G.mem_neighborFinset _ _).mpr (hx p hp ▸ adj_second p)
    rw [Finset.card_eq_sum_card_fiberwise hm]; apply sum_le_sum
    intro z hz
    let T := S.filter fun p => second p = z
    have h1 : T.card ≤ (T.image tail).card := card_le_card_of_injOn tail
      (fun _ hp => mem_image_of_mem _ hp) (fun p hp q hq ht => ext_tail
        ((hx p (mem_filter.mp hp).1).trans (hx q (mem_filter.mp hq).1).symm) ht)
    refine h1.trans (ih (T.image tail) z ?_ ?_)
    · rintro _ hh; obtain ⟨p,hp,rfl⟩ := mem_image.mp hh; exact (mem_filter.mp hp).2
    · rintro _ hh; obtain ⟨p,hp,rfl⟩ := mem_image.mp hh; simpa using hy p (mem_filter.mp hp).1

lemma ways_le {D : ℕ} (hd : ∀ x, G.degree x ≤ D) (Y : Finset V) (j : ℕ) (x : V) :
    ways G Y j x ≤ D^j := by
  classical
  induction j generalizing x with
  | zero => simp [ways]; split <;> omega
  | succ j ih =>
    calc
      _ ≤ ∑ _y ∈ G.neighborFinset x, D^j := sum_le_sum fun y _ => ih y
      _ ≤ D^j * D := by simpa [mul_comm] using Nat.mul_le_mul_right (D^j) (hd x)
      _ = _ := (pow_succ _ _).symm

end Counting

/-- The two pieces at position `a` determine the path. -/
lemma cut_inj {i a : ℕ} (ha : a ≤ i) : Injective (fun p : PathN G i =>
    (p.sub 0 a (by omega), p.sub a (i-a) (by omega))) := by
  intro p q h; apply PathN.ext; funext t
  by_cases hh : t.val ≤ a
  · simpa [PathN.sub] using congrArg (fun z : PathN G a × PathN G (i-a) => z.1.v ⟨t.val, by omega⟩) h
  · have he := congrArg (fun z : PathN G a × PathN G (i-a) => z.2.v ⟨t.val-a, by omega⟩) h
    simpa only [PathN.sub, Nat.add_sub_of_le (by omega : a ≤ t.val)] using he

open scoped Classical in
/-- Bound on the fiber with pinned endpoints and a pinned interior position. -/
lemma cut_count {i B : ℕ} {S : Finset (PathN G i)} (hb : PathN.PieceBound S B)
    (u v w : V) (a : ℕ) (h0 : 0 < a) (ha : a < i) :
    ((PathN.fiber S u v).filter fun p : PathN G i => p.v ⟨a,by omega⟩ = w).card ≤ B*B := by
  classical
  let L := PathN.fiber (PathN.pieces S 0 a (by omega)) u w
  let R := PathN.fiber (PathN.pieces S a (i-a) (by omega)) w v
  have h : ((PathN.fiber S u v).filter fun p : PathN G i => p.v ⟨a,by omega⟩ = w).card ≤ (L ×ˢ R).card := by
    apply card_le_card_of_injOn (fun p : PathN G i => (p.sub 0 a (by omega), p.sub a (i-a) (by omega))) _ (cut_inj (Nat.le_of_lt ha)).injOn
    intro p hp
    obtain ⟨hs,hw⟩ := mem_filter.mp hp
    obtain ⟨hp',hu,hv⟩ := mem_filter.mp (show p ∈ PathN.fiber S u v from hs)
    have hm₁ := mem_image_of_mem (fun p : PathN G i => p.sub 0 a (by omega)) hp'
    have hm₂ := mem_image_of_mem (fun p : PathN G i => p.sub a (i-a) (by omega)) hp'
    apply mem_product.mpr; constructor
    · exact mem_filter.mpr ⟨hm₁, hu, by simpa [PathN.finish, PathN.sub] using hw⟩
    · apply mem_filter.mpr; refine ⟨hm₂, ?_, ?_⟩
      · simpa [PathN.sub, PathN.start] using hw
      · simpa [PathN.sub, PathN.finish, Fin.last, Nat.add_sub_of_le (Nat.le_of_lt ha)] using hv
  rw [card_product] at h
  exact h.trans (Nat.mul_le_mul (hb 0 a (by omega) h0 ha u w) (hb a (i-a) (by omega) (by omega) (by omega) w v))

/-- Rich pairs give a link with all interiors outside an arbitrary small reservation. -/
lemma rich_link {i B F : ℕ} {S : Finset (PathN G i)} (hb : PathN.PieceBound S B)
    {u v : V} (hr : F < (PathN.fiber S u v).card) (Z : Finset V) (hz : (i-1)*Z.card*(B*B) ≤ F) :
    ∃ p : PathN G i, p.Ends u v ∧ ∀ t, p.middle t ∉ Z := by
  classical
  let T := PathN.fiber S u v
  let bad (jt : Fin (i-1) × V) := T.filter fun p => p.middle jt.1 = jt.2
  let C := (univ : Finset (Fin (i-1))) ×ˢ Z
  by_contra! hh
  have hsub : T ⊆ C.biUnion bad := by
    intro p hp
    obtain ⟨j,hj⟩ := hh p (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨(j,p.middle j),mem_product.mpr ⟨mem_univ _,hj⟩,mem_filter.mpr ⟨hp,rfl⟩⟩
  have he := calc T.card ≤ (C.biUnion bad).card := card_le_card hsub
                  _ ≤ ∑ c ∈ C, (bad c).card := card_biUnion_le
                  _ ≤ ∑ _c ∈ C, B*B := sum_le_sum fun c _ => cut_count hb u v c.2 (c.1.val+1) (by omega) (by have := c.1.isLt; omega)
                  _ = (i-1)*Z.card*(B*B) := by simp [C]
  exact hr.not_ge (he.trans hz)

end E571.Heavy
