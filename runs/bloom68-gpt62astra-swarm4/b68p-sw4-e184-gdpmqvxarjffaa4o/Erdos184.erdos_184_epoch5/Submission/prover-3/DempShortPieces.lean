import Submission.DempShortBlocks

/-!
# The pieces of a cut path

Number the original edges starting from zero.  Consecutive marks `a,b` on
one path give a nontrivial simple path whose edges have indices in `[a,b)`.
-/

namespace Erdos184.Highmin.Short
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {F : SimpleGraph V}

/-- Walk from index `a` to index `b` of `p`, retaining simplicity. -/
private def slice (p : Stroke F) (a b : ℕ) (hab : a < b) (hb : b ≤ p.walk.length) : Stroke F where
  s := (p.walk.take b).getVert a
  t := p.walk.getVert b
  walk := (p.walk.take b).drop a
  path := (p.path.take b).drop a
  ne := by
    rw [Walk.take_getVert, inf_eq_right.mpr hab.le]
    exact fun h => hab.ne (p.path.getVert_injOn (hab.le.trans hb) hb h)

private lemma slice_edges {p : Stroke F} {a b : ℕ} {hab : a < b} {hb : b ≤ p.walk.length}
    {e : Sym2 V} : e ∈ (slice p a b hab hb).edges ↔
    ∃ (i : ℕ) (hi : i < p.walk.edges.length), a ≤ i ∧ i < b ∧ p.walk.edges[i] = e := by
  simp only [slice, Stroke.edges, Walk.edges_drop, Walk.edges_take, List.mem_toFinset,
    List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j, hj, he⟩
    simp only [List.length_take] at hj
    exact ⟨a+j, by omega, by omega, by omega, by simpa only [List.getElem_take] using he⟩
  · rintro ⟨i, hi, hai, hib, he⟩
    refine ⟨i-a, by simp only [List.length_take]; omega, ?_⟩
    simpa only [List.getElem_take, Nat.add_sub_of_le hai] using he

variable [Fintype V] {load L : ℕ} {q : PathFamily F load}
namespace Cuts

variable (C : Cuts q L) (p : q.paths)

/-- Cut positions, padded on the right by the length of the path. -/
def mark : ℕ → ℕ
  | 0 => 0
  | i+1 => if h : i < num L p.val then C.idx ⟨p, ⟨i,h⟩⟩ else p.val.walk.length

@[simp] lemma mark_zero : C.mark p 0 = 0 := rfl

lemma mark_interior (j : Fin (num L p.val)) : C.mark p (j.val+1) = C.idx ⟨p,j⟩ := by
  simp [mark, j.isLt]

private lemma mark_end {n : ℕ} (hn : num L p.val < n) : C.mark p n = p.val.walk.length := by
  cases n with
  | zero => omega
  | succ j => simp [mark, show ¬ j < num L p.val by omega]

private lemma mark_le_mul {n : ℕ} (hn : n ≤ num L p.val) : C.mark p n ≤ n*L := by
  cases n with
  | zero => simp
  | succ j =>
    rw [C.mark_interior p ⟨j,hn⟩]
    exact C.hi _

private lemma mul_lt_next {n : ℕ} (hn : n ≤ num L p.val) : n*L < C.mark p (n+1) := by
  obtain h | rfl := lt_or_eq_of_le hn
  · rw [C.mark_interior p ⟨n,h⟩]
    exact C.lo ⟨p, ⟨n,h⟩⟩
  · rw [C.mark_end p (Nat.lt_succ_self _)]
    exact num_mul_lt L _

private lemma mark_lt_next {n : ℕ} (hn : n ≤ num L p.val) : C.mark p n < C.mark p (n+1) :=
  (C.mark_le_mul p hn).trans_lt (C.mul_lt_next p hn)

private lemma mark_mono : Monotone (C.mark p) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases le_or_gt n (num L p.val) with hn | hn
  · exact (C.mark_lt_next p hn).le
  · rw [C.mark_end p hn, C.mark_end p (by omega : num L p.val < n+1)]

private lemma mark_le_length (n : ℕ) : C.mark p n ≤ p.val.walk.length := by
  rcases le_or_gt n (num L p.val) with hn | hn
  · exact (C.mark_le_mul p hn).trans ((Nat.mul_le_mul_right L hn).trans (num_mul_lt L _).le)
  · rw [C.mark_end p hn]

private lemma gap_le (hL : 0 < L) {n : ℕ} (hn : n ≤ num L p.val) :
    C.mark p (n+1) - C.mark p n ≤ 2*L := by
  have hu : C.mark p (n+1) ≤ (n+1)*L := by
    obtain h | rfl := lt_or_eq_of_le hn
    · exact C.mark_le_mul p h
    · rw [C.mark_end p (Nat.lt_succ_self _)]
      exact length_le_succ_num_mul hL _
  cases n with
  | zero => simp only [zero_add, one_mul] at hu ⊢; omega
  | succ k =>
    have hl := C.mul_lt_next p (by omega : k ≤ num L p.val)
    simp only [Nat.add_one_mul] at hu
    omega

/-- There is one more piece than there are full interior blocks. -/
def piece (k : Fin (num L p.val + 1)) : Stroke F :=
  slice p.val (C.mark p k.val) (C.mark p (k.val+1)) (C.mark_lt_next p (Nat.le_of_lt_succ k.isLt))
    (C.mark_le_length p _)

lemma piece_start_first : (C.piece p 0).s = p.val.s := by simp [piece, slice]

lemma piece_stop_last : (C.piece p (Fin.last _)).t = p.val.t := by
  simp [piece, slice, C.mark_end p (Nat.lt_succ_self _)]

lemma piece_start_succ (j : Fin (num L p.val)) :
    (C.piece p j.succ).s = p.val.walk.getVert (C.idx ⟨p,j⟩) := by
  change (p.val.walk.take _).getVert _ = _
  rw [Walk.take_getVert, inf_eq_right.mpr (C.mark_lt_next p (Nat.le_of_lt_succ j.succ.isLt)).le]
  exact congrArg _ (C.mark_interior p j)

lemma piece_stop_castSucc (j : Fin (num L p.val)) :
    (C.piece p j.castSucc).t = p.val.walk.getVert (C.idx ⟨p,j⟩) :=
  congrArg _ (C.mark_interior p j)

lemma piece_length (hL : 0 < L) (k : Fin (num L p.val + 1)) : (C.piece p k).walk.length ≤ 2*L := by
  simpa [piece, slice, inf_eq_left.mpr (C.mark_le_length p (k.val+1))] using C.gap_le p hL (Nat.le_of_lt_succ k.isLt)

lemma piece_subset (k : Fin (num L p.val + 1)) : (C.piece p k).edges ⊆ p.val.edges := by
  intro e he
  obtain ⟨i, hi, _, _, rfl⟩ := slice_edges.mp he
  exact List.mem_toFinset.mpr (List.getElem_mem hi)

private lemma crosses {f : ℕ → ℕ} {n i : ℕ} (h₀ : f 0 ≤ i) (h : i < f (n+1)) :
    ∃ k ≤ n, f k ≤ i ∧ i < f (k+1) := by
  induction n with
  | zero => exact ⟨0, le_rfl, h₀, h⟩
  | succ n ih =>
    rcases le_or_gt (f (n+1)) i with h' | h'
    · exact ⟨n+1, le_rfl, h', h⟩
    · obtain ⟨k, hk, hh⟩ := ih h'
      exact ⟨k, by omega, hh⟩

lemma exists_piece {e : Sym2 V} (he : e ∈ p.val.edges) :
    ∃ k, e ∈ (C.piece p k).edges := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
  have hend : i < C.mark p (num L p.val+1) := by
    rw [C.mark_end p (Nat.lt_succ_self _)]
    simpa using hi
  obtain ⟨k, hk, h₁, h₂⟩ := crosses (f := C.mark p) (by simp) hend
  exact ⟨⟨k, by omega⟩, slice_edges.mpr ⟨i, hi, h₁, h₂, he⟩⟩

lemma piece_disjoint {k j : Fin (num L p.val + 1)} (hne : k ≠ j) :
    Disjoint (C.piece p k).edges (C.piece p j).edges := by
  apply Finset.disjoint_left.mpr
  intro e hk hj
  obtain ⟨i, hi, h₁, h₂, hei⟩ := slice_edges.mp hk
  obtain ⟨m, hm, h₃, h₄, hem⟩ := slice_edges.mp hj
  obtain rfl : i = m := p.val.path.isTrail.edges_nodup.getElem_inj_iff.mp (hei.trans hem.symm)
  obtain h | h := lt_or_gt_of_ne (Fin.val_injective.ne hne)
  · exact h₂.not_ge ((C.mark_mono p (show k.val+1 ≤ j.val from h)).trans h₃)
  · exact h₄.not_ge ((C.mark_mono p (show j.val+1 ≤ k.val from h)).trans h₁)

end Cuts
end Erdos184.Highmin.Short
