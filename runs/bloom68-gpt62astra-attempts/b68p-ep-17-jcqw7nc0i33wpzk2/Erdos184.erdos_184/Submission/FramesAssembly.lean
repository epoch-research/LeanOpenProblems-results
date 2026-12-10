import Submission.FramesLayout

/-!
# Filling the gaps of a frame

There is no ambient graph or fixed connector length in the assembly lemma. Supply interior
vertex lists indexed **only by actual gaps**. `filled_edges` is unconditional, including
multiplicities. `Fresh` is local to this frame; it need not hold between labels. `assemble`
returns a `Piece` of exactly the requested multiset, and `filled_real` transports edge
membership in an ambient edge set if needed.
-/

namespace EG184.Frame

variable (F : Frame) (I : F.Gap → List ℕ)

/-- The whole connecting path at an actual gap, with both ports. -/
def connector (g : F.Gap) : List ℕ := (F.src g :: I g) ++ [F.dst g]

/-- The multiset demanded from the routing step. -/
def routedEdges : Multiset Edge := ∑ g : F.Gap, (↑(pathEdges (F.connector I g)) : Multiset Edge)

/-- Extend interiors by `[]` precisely at fixed positions. -/
def interiorAt (i : Fin F.verts.length) : List ℕ := if h : i ∈ F.gaps then I ⟨i, h⟩ else []

@[simp] theorem interiorAt_gap (g : F.Gap) : F.interiorAt I g = I g := by simp [interiorAt, g.prop]

@[simp] theorem interiorAt_fixed {i : Fin F.verts.length} (hi : i ∉ F.gaps) :
    F.interiorAt I i = [] := by simp [interiorAt, hi]

private def fillBlocks : Blocks F.verts.length := ⟨F.src, F.interiorAt I⟩

/-- Explicit ordered witness for the assembled cycle (not closed by a repeated vertex). -/
def filled : List ℕ := (F.fillBlocks I).verts

private theorem split_sum {M : Type*} [AddCommMonoid M] (w : Fin F.verts.length → M) :
    ∑ i, w i = ∑ i ∈ F.gapsᶜ, w i + ∑ g : F.Gap, w g := by
  rw [← F.gaps.sum_compl_add_sum w, Finset.sum_subtype F.gaps (fun _ => Iff.rfl)]

theorem filled_length : (F.filled I).length = F.verts.length + ∑ g, (I g).length := by
  rw [filled, Blocks.length_verts_eq]; congr 1
  change ∑ i, (F.interiorAt I i).length = _
  rw [F.split_sum]; simp only [interiorAt_gap, add_eq_right]
  apply Finset.sum_eq_zero; intro i hi
  simp [F.interiorAt_fixed I (Finset.mem_compl.mp hi)]

/-- The extra path edge when a terminal vertex is appended. -/
theorem pathEdges_append_one (x : ℕ) (t : List ℕ) (y : ℕ) :
    pathEdges ((x :: t) ++ [y]) = pathEdges (x :: t) ++ [ed ((x :: t).getLast (by simp)) y] := by
  induction t generalizing x with
  | nil => rfl
  | cons z t ih => exact congrArg (List.cons (ed x z)) (ih z)

private theorem block_edges (i : Fin F.verts.length) :
    (↑(pathEdges ((F.fillBlocks I).part i)) : Multiset Edge) +
      {ed ((F.fillBlocks I).last i) ((F.fillBlocks I).head (next i))} =
      ↑(pathEdges ((F.src i :: F.interiorAt I i) ++ [F.dst i])) := by
  rw [Blocks.last_eq_getLast, pathEdges_append_one]; rfl

/-- Exact accounting, even for empty interiors or repeated vertices. -/
theorem filled_edges : (↑(cycleEdges (F.filled I)) : Multiset Edge) = F.fixedEdges + F.routedEdges I := by
  rw [filled, Blocks.cycle_edges, ← Finset.sum_add_distrib]
  simp_rw [block_edges]
  rw [F.split_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi
    rw [F.interiorAt_fixed I (Finset.mem_compl.mp hi)]; rfl
  · apply Finset.sum_congr rfl; intro g _; rw [interiorAt_gap]; rfl

/-- The three independent simplicity conditions on a label's **interiors**, not its whole paths. -/
structure Fresh : Prop where
  nodup : ∀ g, (I g).Nodup
  avoids : ∀ g, (I g).Disjoint F.verts
  separate : Pairwise fun g h => (I g).Disjoint (I h)

/-- Constructor in the language of forbidden vertex finsets used by routers. -/
theorem Fresh.ofFinsets (hn : ∀ g, (I g).Nodup)
    (ha : ∀ g, Disjoint (I g).toFinset F.verts.toFinset)
    (hd : Pairwise fun g h => Disjoint (I g).toFinset (I h).toFinset) : F.Fresh I :=
  ⟨hn, fun g => List.disjoint_toFinset_iff_disjoint.mp (ha g),
   fun _ _ hij => List.disjoint_toFinset_iff_disjoint.mp (hd hij)⟩

theorem filled_nodup (hf : F.Fresh I) : (F.filled I).Nodup := by
  have hn (i : Fin F.verts.length) : (F.interiorAt I i).Nodup := by
    by_cases h : i ∈ F.gaps
    · simpa only [interiorAt, dif_pos h] using hf.nodup ⟨i,h⟩
    · simp [interiorAt, h]
  have ha (i j : Fin F.verts.length) : F.src j ∉ F.interiorAt I i := by
    by_cases h : i ∈ F.gaps
    · exact fun hx => (hf.avoids ⟨i,h⟩) (by simpa [interiorAt, h] using hx) (F.src_mem j)
    · simp [interiorAt, h]
  apply Blocks.nodup_verts
  · intro i; exact List.nodup_cons.mpr ⟨ha i i, hn i⟩
  · intro i j hij
    change (F.src i :: F.interiorAt I i).Disjoint (F.src j :: F.interiorAt I j)
    have hne : F.src i ≠ F.src j := fun he => hij (F.nodup.get_inj_iff.mp he)
    simp only [List.disjoint_cons_left, List.disjoint_cons_right, List.mem_cons, not_or,
      hne.symm, ha, not_false_eq_true, true_and]
    by_cases hi : i ∈ F.gaps <;> by_cases hj : j ∈ F.gaps
    · simpa only [interiorAt, dif_pos hi, dif_pos hj] using hf.separate
        (show (⟨i,hi⟩ : F.Gap) ≠ ⟨j,hj⟩ from fun he => hij (congrArg Subtype.val he))
    all_goals simp [interiorAt, hi, hj]

/-- For two prescribed vertices a nonempty connector interior is necessary. For three or
more prescribed vertices even all-direct connectors are allowed. -/
theorem three_le_filled (h : 3 ≤ F.verts.length ∨ ∃ g, I g ≠ []) : 3 ≤ (F.filled I).length := by
  rw [filled_length]
  rcases h with h | ⟨g, hg⟩
  · omega
  · have hle := Finset.single_le_sum (s := Finset.univ) (f := fun j => (I j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
    have := F.two_le
    have := List.length_pos_iff.mpr hg
    omega

/-- Assemble one actual simple cycle, not a closed trail or just an edge-set cover. -/
theorem assemble (hf : F.Fresh I) (h : 3 ≤ F.verts.length ∨ ∃ g, I g ≠ []) :
    Piece (F.fixedEdges + F.routedEdges I) :=
  Or.inr ⟨F.filled I, F.filled_nodup I hf, F.three_le_filled I h, (F.filled_edges I).symm⟩

/-- Membership version: if fixed and routed edges are real, every edge of the witness is real. -/
theorem filled_real {E : Finset Edge}
    (hfix : ∀ i ∉ F.gaps, ed (F.src i) (F.dst i) ∈ E)
    (hroute : ∀ g, ∀ e ∈ pathEdges (F.connector I g), e ∈ E) :
    ∀ e ∈ cycleEdges (F.filled I), e ∈ E := by
  intro e he
  change e ∈ (↑(cycleEdges (F.filled I)) : Multiset Edge) at he
  rw [filled_edges, Multiset.mem_add] at he
  rcases he with he | he
  · obtain ⟨i, hi, he⟩ := Multiset.mem_sum.mp he
    exact Multiset.mem_singleton.mp he ▸ hfix i (Finset.mem_compl.mp hi)
  · obtain ⟨g, _, he⟩ := Multiset.mem_sum.mp he
    exact hroute g e he

end EG184.Frame
