import Submission.GraphCost

/-!
# Cyclic frames and their block coordinates

A position indexes the **outgoing** cyclic edge, including the edge from the last vertex
back to the first. `Frame.Blocks n` is a cyclically ordered `Fin n`-family of nonempty vertex
lists. Its flattening has a position `place i k` for the `k`-th vertex of block `i`.
This positional convention works even for a single block and does not identify the two
positions of a length-two frame (their *undirected edges* would be equal).
-/

namespace EG184

/-- The prescribed, non-repeating vertices of one label; `gaps` are the outgoing edges
which do **not** stand for real edges and must be replaced by paths. -/
structure Frame where
  verts : List ℕ
  nodup : verts.Nodup
  two_le : 2 ≤ verts.length
  gaps : Finset (Fin verts.length)

namespace Frame

/-- Cyclic successor, also defined when there is no `NeZero n` instance. -/
def next {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

abbrev Gap (F : Frame) := ↥F.gaps

def src (F : Frame) (i : Fin F.verts.length) : ℕ := F.verts.get i

def dst (F : Frame) (i : Fin F.verts.length) : ℕ := F.src (next i)

theorem src_mem (F : Frame) (i : Fin F.verts.length) : F.src i ∈ F.verts := List.get_mem ..

theorem dst_mem (F : Frame) (i : Fin F.verts.length) : F.dst i ∈ F.verts := F.src_mem _

theorem src_ne_dst (F : Frame) (i : Fin F.verts.length) : F.src i ≠ F.dst i := by
  intro h
  have v := congrArg Fin.val (F.nodup.get_inj_iff.mp h)
  change i.val = (i.val + 1) % F.verts.length at v
  have := F.two_le
  by_cases hi : i.val + 1 < F.verts.length
  · rw [Nat.mod_eq_of_lt hi] at v; omega
  · have he : i.val + 1 = F.verts.length := by omega
    rw [he, Nat.mod_self] at v; omega

/-- Multiset of the actual (non-gap) cyclic edges, with no connector edges included. -/
def fixedEdges (F : Frame) : Multiset Edge := ∑ i ∈ F.gapsᶜ, {ed (F.src i) (F.dst i)}

private theorem multiset_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (↑(List.ofFn f) : Multiset α) = ∑ i, {f i} := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, Fin.sum_univ_succ, ← ih]

theorem cycleEdges_eq_sum (l : List ℕ) :
    (↑(cycleEdges l) : Multiset Edge) = ∑ i, {ed (l.get i) (l.get (next i))} := by
  have h : cycleEdges l = List.ofFn (fun i => ed (l.get i) (l.get (next i))) := by
    apply List.ext_getElem (by simp [cycleEdges])
    intro k hk hk'; simp [cycleEdges, List.getElem_zipWith, next]
  rw [h, multiset_ofFn]

theorem pathEdges_cons_eq_sum (x : ℕ) (t : List ℕ) :
    (↑(pathEdges (x :: t)) : Multiset Edge) =
      ∑ k : Fin t.length, {ed ((x :: t).get k.castSucc) ((x :: t).get k.succ)} := by
  have h : pathEdges (x :: t) = List.ofFn (fun k : Fin t.length =>
      ed ((x :: t).get k.castSucc) ((x :: t).get k.succ)) := by
    apply List.ext_getElem (by simp [pathEdges])
    intro k hk hk'; simp [pathEdges, List.getElem_zipWith]
  rw [h, multiset_ofFn]

/-- A cyclic word in nonempty lists. No simplicity assumption is built into the edge
identities; simplicity is needed only when making a frame or a `Piece`. -/
structure Blocks (n : ℕ) where
  head : Fin n → ℕ
  tail : Fin n → List ℕ

namespace Blocks

variable {n : ℕ} (B : Blocks n)

/-- The `i`-th vertex list. -/
def part (i : Fin n) : List ℕ := B.head i :: B.tail i

/-- Concatenate the lists in their given order, without duplicating any endpoints. -/
def verts : List ℕ := (List.ofFn B.part).flatten

/-- The final vertex of a block. -/
def last (i : Fin n) : ℕ := (B.part i).get (Fin.last (B.tail i).length)

theorem last_eq_getLast (i : Fin n) : B.last i = (B.part i).getLast (by simp [part]) := by
  simp [last, List.getLast_eq_getElem, part]

@[simp] theorem length_part (i : Fin n) : (B.part i).length = (B.tail i).length + 1 := rfl

theorem length_verts : B.verts.length = ∑ i, ((B.tail i).length + 1) := by
  simp [verts, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]

theorem length_verts_eq : B.verts.length = n + ∑ i, (B.tail i).length := by
  simp [B.length_verts, Finset.sum_add_distrib, Nat.add_comm]

theorem le_length : n ≤ B.verts.length := by rw [B.length_verts_eq]; omega

@[simp] theorem mem_verts {x : ℕ} : x ∈ B.verts ↔ ∃ i, x ∈ B.part i := by simp [verts]

/-- The usual vertex-disjoint simple block hypothesis. -/
theorem nodup_verts (hn : ∀ i, (B.part i).Nodup)
    (hd : Pairwise fun i j => (B.part i).Disjoint (B.part j)) : B.verts.Nodup := by
  rw [verts, List.nodup_flatten, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
  exact ⟨hn, fun {_ _} hij => hd hij.ne⟩

/-- All positions of the flattened list, organized by block and within-block position. -/
def positions : (Σ i : Fin n, Fin ((B.tail i).length + 1)) ≃ Fin B.verts.length :=
  finSigmaFinEquiv.trans (finCongr B.length_verts.symm)

/-- Flattened position for a local coordinate. -/
abbrev place (i : Fin n) (k : Fin ((B.tail i).length + 1)) : Fin B.verts.length :=
  B.positions ⟨i, k⟩

/-- First flattened position in block `i`. -/
abbrev start (i : Fin n) := B.place i 0

/-- Last flattened position in block `i`: the edge leaving this position crosses a boundary. -/
abbrev stop (i : Fin n) := B.place i (Fin.last (B.tail i).length)

private def offset (k : ℕ) := (((List.ofFn B.part).map List.length).take k).sum

private theorem place_val (i : Fin n) (k : Fin ((B.tail i).length + 1)) :
    (B.place i k).val = B.offset i + k.val := by
  simp only [place, positions, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  congr 1
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro j hj hj'; simp [part]

private theorem offset_succ (i : Fin n) :
    B.offset (i.val + 1) = B.offset i + ((B.tail i).length + 1) := by
  simp [offset]

private theorem offset_end : B.offset n = B.verts.length := by
  simp [offset, verts, List.length_flatten, List.take_of_length_le]

@[simp] theorem get_place (i : Fin n) (k : Fin ((B.tail i).length + 1)) :
    B.verts.get (B.place i k) = (B.part i).get k := by
  have hdrop : B.verts.drop (B.offset i) = B.part i ++
      ((List.ofFn B.part).drop (i.val + 1)).flatten := by
    rw [verts, offset, List.drop_sum_flatten, List.drop_eq_getElem_cons (by simp :
      i.val < (List.ofFn B.part).length)]
    simp
  have hk : k.val < (B.part i).length := k.isLt
  have h := congrArg (fun l : List ℕ => l[k.val]?) hdrop
  simp only [List.getElem?_drop, List.getElem?_append_left hk, ← B.place_val i k,
    List.getElem?_eq_getElem (B.place i k).isLt, List.getElem?_eq_getElem hk, Option.some.injEq] at h
  exact h

@[simp] theorem get_start (i : Fin n) : B.verts.get (B.start i) = B.head i := by
  rw [start, get_place]; rfl

@[simp] theorem get_stop (i : Fin n) : B.verts.get (B.stop i) = B.last i := B.get_place ..

/-- Local non-boundary edges advance within the same block. -/
@[simp] theorem next_place_castSucc (i : Fin n) (k : Fin (B.tail i).length) :
    next (B.place i k.castSucc) = B.place i k.succ := by
  apply Fin.ext
  change ((B.place i k.castSucc).val + 1) % _ = _
  have ht := (B.place i k.succ).isLt
  simp only [place_val, Fin.val_castSucc, Fin.val_succ, ← Nat.add_assoc] at ht ⊢
  exact Nat.mod_eq_of_lt ht

/-- Boundary edges advance to the start of the next block, including wraparound. -/
@[simp] theorem next_stop (i : Fin n) : next (B.stop i) = B.start (next i) := by
  apply Fin.ext
  change ((B.stop i).val + 1) % _ = (B.start (next i)).val
  simp only [stop, start, place_val, Fin.val_last, Fin.val_zero, Nat.add_zero,
    Nat.add_assoc, ← B.offset_succ]
  change B.offset (i.val + 1) % _ = B.offset ((i.val + 1) % n)
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi]
    have h := (B.start ⟨i.val + 1, hi⟩).isLt
    simpa only [start, place_val, Fin.val_zero, Nat.add_zero] using Nat.mod_eq_of_lt h
  · have he : i.val + 1 = n := by omega
    rw [he, B.offset_end, Nat.mod_self, Nat.mod_self]
    simp [offset]

theorem stop_injective : Function.Injective B.stop := fun _ _ h =>
  congrArg Sigma.fst (B.positions.injective h)

theorem start_injective : Function.Injective B.start := fun _ _ h =>
  congrArg Sigma.fst (B.positions.injective h)

/-- The outgoing edge crosses between blocks exactly at these positions. -/
def boundaries : Finset (Fin B.verts.length) := Finset.univ.map ⟨B.stop, B.stop_injective⟩

@[simp] theorem card_boundaries : B.boundaries.card = n := by simp [boundaries]

@[simp] theorem mem_boundaries {a : Fin B.verts.length} : a ∈ B.boundaries ↔ ∃ i, B.stop i = a := by
  simp [boundaries]

theorem place_mem_boundaries_iff (i : Fin n) (k : Fin ((B.tail i).length + 1)) :
    B.place i k ∈ B.boundaries ↔ k = Fin.last (B.tail i).length := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := B.mem_boundaries.mp h
    have eq := B.positions.injective hj
    have hij : j = i := congrArg Sigma.fst eq
    subst j
    exact (eq_of_heq (Sigma.mk.inj_iff.mp eq).2).symm
  · rintro rfl; exact B.mem_boundaries.mpr ⟨i, rfl⟩

/-- Summing on the boundary counts each oriented consecutive-block pair exactly once. -/
theorem sum_boundaries {M : Type*} [AddCommMonoid M] (f : Fin B.verts.length → M) :
    ∑ a ∈ B.boundaries, f a = ∑ i, f (B.stop i) := Finset.sum_map ..

/-- Complementary positions are precisely the consecutive pairs internal to the blocks. -/
theorem sum_nonboundaries {M : Type*} [AddCommMonoid M] (f : Fin B.verts.length → M) :
    ∑ a ∈ B.boundariesᶜ, f a = ∑ i, ∑ k : Fin (B.tail i).length, f (B.place i k.castSucc) := by
  classical
  let g := fun a => if a ∈ B.boundariesᶜ then f a else 0
  have hg : ∑ a ∈ B.boundariesᶜ, f a = ∑ a, g a := by
    simp only [g, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hg, ← B.positions.sum_comp g, Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro i _
  rw [Fin.sum_univ_castSucc]
  have stop_mem : B.stop i ∈ B.boundaries := B.mem_boundaries.mpr ⟨i, rfl⟩
  have hn (k : Fin (B.tail i).length) : B.place i k.castSucc ∉ B.boundaries := by
    exact fun h => k.castSucc_ne_last ((B.place_mem_boundaries_iff ..).mp h)
  change (∑ k : Fin (B.tail i).length, g (B.place i k.castSucc)) + g (B.stop i) = _
  simp only [g, Finset.mem_compl, hn, not_false_eq_true, if_true, stop_mem, not_true_eq_false,
    if_false, add_zero]

/-- Exact internal path multiset. -/
theorem internal_edges :
    ∑ a ∈ B.boundariesᶜ, ({ed (B.verts.get a) (B.verts.get (next a))} : Multiset Edge) =
      ∑ i, (↑(pathEdges (B.part i)) : Multiset Edge) := by
  rw [B.sum_nonboundaries]
  simp only [next_place_castSucc, get_place, part, pathEdges_cons_eq_sum]

/-- Exact inter-block multiset: one real or prospective edge per block. -/
theorem boundary_edges :
    ∑ a ∈ B.boundaries, ({ed (B.verts.get a) (B.verts.get (next a))} : Multiset Edge) =
      ∑ i, {ed (B.last i) (B.head (next i))} := by
  rw [B.sum_boundaries]; simp only [get_stop, next_stop, get_start]

/-- Decompose the cycle on a flattening without any edge or vertex distinctness assumption. -/
theorem cycle_edges :
    (↑(cycleEdges B.verts) : Multiset Edge) = (∑ i, (↑(pathEdges (B.part i)) : Multiset Edge)) +
      ∑ i, {ed (B.last i) (B.head (next i))} := by
  rw [cycleEdges_eq_sum, ← B.boundaries.sum_compl_add_sum, B.internal_edges, B.boundary_edges]

end Blocks
end Frame
end EG184
