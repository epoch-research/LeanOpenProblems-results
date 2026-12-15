import Submission.ConflictCycleRotation

/-!
# Counting all edge-conflicting even-cycle homomorphisms

An edge-conflicting cycle homomorphism need not be injective.  Rotating
its labelled domain puts one conflicting physical edge at `0--1` and the
other on the next half of the cycle; symmetry handles the order.  There
are only `2k` choices of rotation.  Thus the previously proved local
marked-cycle estimate controls all edge-conflict events, with no global
bound on the conflict class of any edge.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictWalkAverage

open E571EdgeConflict

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every cycle edge is one of the cyclically indexed successor edges. -/
theorem cyclicWalkEdge_of_adj (k : ℕ) (hk : 2 ≤ k) (h : (cycleGraph (2*k)) →g G)
    (u v : Fin (2*k)) (huv : (cycleGraph (2*k)).Adj u v) :
    ∃ i : Fin (2*k), s(h u, h v) = cyclicWalkEdge G k hk h i := by
  letI : NeZero (2*k) := ⟨by omega⟩
  have hone : ((1 : Fin (2*k)) : ℕ) = 1 := by
    simp only [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*k)]
  have honeFin : (1 : Fin (2*k)) = ⟨1, by omega⟩ := Fin.ext hone
  rw [cycleGraph_adj'] at huv
  rcases huv with huv | huv
  · have hs : u-v = (1 : Fin (2*k)) := Fin.ext (by simpa only [hone] using huv)
    have he : u = v+1 := by
      have h := (sub_eq_iff_eq_add.mp hs)
      simpa only [add_comm] using h
    refine ⟨v, ?_⟩
    rw [he, honeFin]
    simp only [cyclicWalkEdge]
    exact Sym2.eq_swap
  · have hs : v-u = (1 : Fin (2*k)) := Fin.ext (by simpa only [hone] using huv)
    have he : v = u+1 := by
      have h := (sub_eq_iff_eq_add.mp hs)
      simpa only [add_comm] using h
    refine ⟨u, ?_⟩
    rw [he, honeFin]
    rfl

/-- Actual homomorphisms that use a pair of distinct conflicting physical
edges.  This type includes non-injective homomorphisms. -/
abbrev EdgeConflictCycleHom (RE : Sym2 V → Sym2 V → Prop) (k : ℕ) :=
  {h : (cycleGraph (2*k)) →g G // ∃ a b c d,
    (cycleGraph (2*k)).Adj a b ∧ (cycleGraph (2*k)).Adj c d ∧
    s(h a,h b) ≠ s(h c,h d) ∧ RE s(h a,h b) s(h c,h d)}

/-- A conflicting pair of distinct cyclic positions is exposed by one
rotation.  Only symmetry of the local relation is used. -/
theorem exists_marked_rotation_of_edge_positions
    (RE : Sym2 V → Sym2 V → Prop) (hsym : Std.Symm RE)
    (k : ℕ) (hk : 2 ≤ k) (h : (cycleGraph (2*k)) →g G)
    (i j : Fin (2*k)) (hne : i ≠ j)
    (hconf : RE (cyclicWalkEdge G k hk h i) (cyclicWalkEdge G k hk h j)) :
    ∃ a : Fin (2*k),
      conflictsWalk G RE k
        (rotatedCycleHom G k a h ⟨0, by omega⟩)
        (rotatedCycleHom G k a h ⟨1, by omega⟩)
        (cycleLongWalk G k hk (rotatedCycleHom G k a h)) := by
  rcases cyclic_short_order k hk i j hne with hshort | hshort
  · obtain ⟨t, ht⟩ := exists_long_edge_offset k hk i j hshort.1 hshort.2
    refine ⟨j, t, ?_⟩
    rw [rotated_long_walkEdge G k hk, rotated_marked_edge G k hk, ht]
    exact hconf
  · obtain ⟨t, ht⟩ := exists_long_edge_offset k hk j i hshort.1 hshort.2
    refine ⟨i, t, ?_⟩
    rw [rotated_long_walkEdge G k hk, rotated_marked_edge G k hk, ht]
    exact hsym.symm _ _ hconf

/-- Every actual edge-conflict event has such a rotation. -/
theorem exists_marked_rotation_of_edge_conflict
    (RE : Sym2 V → Sym2 V → Prop) (hsym : Std.Symm RE)
    (k : ℕ) (hk : 2 ≤ k) (h : EdgeConflictCycleHom G RE k) :
    ∃ a : Fin (2*k),
      conflictsWalk G RE k
        (rotatedCycleHom G k a h.val ⟨0, by omega⟩)
        (rotatedCycleHom G k a h.val ⟨1, by omega⟩)
        (cycleLongWalk G k hk (rotatedCycleHom G k a h.val)) := by
  obtain ⟨u,v,w,z,huv,hwz,hne,hconf⟩ := h.property
  obtain ⟨i,hi⟩ := cyclicWalkEdge_of_adj G k hk h.val u v huv
  obtain ⟨j,hj⟩ := cyclicWalkEdge_of_adj G k hk h.val w z hwz
  have hij : i ≠ j := by
    intro heq
    apply hne
    rw [hi, hj, heq]
  apply exists_marked_rotation_of_edge_positions G RE hsym k hk h.val i j hij
  rw [← hi, ← hj]
  exact hconf

/-- A choice of a rotation witnessing an edge-conflict event. -/
noncomputable def edgeConflictRotation (RE : Sym2 V → Sym2 V → Prop) (hsym : Std.Symm RE)
    (k : ℕ) (hk : 2 ≤ k) (h : EdgeConflictCycleHom G RE k) : Fin (2*k) :=
  Classical.choose (exists_marked_rotation_of_edge_conflict G RE hsym k hk h)

/-- Encode a bad cycle by its chosen rotation and the rotated marked-bad
homomorphism. -/
noncomputable def edgeConflictCycleEncoding (RE : Sym2 V → Sym2 V → Prop) (hsym : Std.Symm RE)
    (k : ℕ) (hk : 2 ≤ k) (h : EdgeConflictCycleHom G RE k) :
    Fin (2*k) × MarkedCycleHom G RE k hk :=
  ⟨edgeConflictRotation G RE hsym k hk h,
    ⟨rotatedCycleHom G k (edgeConflictRotation G RE hsym k hk h) h.val,
      Classical.choose_spec (exists_marked_rotation_of_edge_conflict G RE hsym k hk h)⟩⟩

/-- Rotation and the rotated homomorphism recover the original
homomorphism. -/
theorem edgeConflictCycleEncoding_injective
    (RE : Sym2 V → Sym2 V → Prop) (hsym : Std.Symm RE) (k : ℕ) (hk : 2 ≤ k) :
    Function.Injective (edgeConflictCycleEncoding G RE hsym k hk) := by
  intro f g hfg
  have hidx := congrArg Prod.fst hfg
  have hrot := congrArg (fun x : Fin (2*k) × MarkedCycleHom G RE k hk => x.2.val) hfg
  change edgeConflictRotation G RE hsym k hk f = edgeConflictRotation G RE hsym k hk g at hidx
  change rotatedCycleHom G k (edgeConflictRotation G RE hsym k hk f) f.val =
    rotatedCycleHom G k (edgeConflictRotation G RE hsym k hk g) g.val at hrot
  rw [hidx] at hrot
  apply Subtype.ext
  exact rotatedCycleHom_injective G k _ hrot

/-- The number of cycle homomorphisms with any edge-conflict is at most
`2k` times the marked-cycle event count. -/
theorem card_edgeConflictCycleHom_le
    (RE : Sym2 V → Sym2 V → Prop) (hsym : Std.Symm RE) (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (EdgeConflictCycleHom G RE k) ≤
      (2*k) * Fintype.card (MarkedCycleHom G RE k hk) := by
  classical
  have hc := Fintype.card_le_of_injective (edgeConflictCycleEncoding G RE hsym k hk)
    (edgeConflictCycleEncoding_injective G RE hsym k hk)
  simpa only [Fintype.card_prod, Fintype.card_fin] using hc

/-- All edge-conflicting homomorphic even cycles satisfy a second-moment
bound under the genuinely local conflict hypothesis. -/
theorem card_edgeConflictCycleHom_sq_le
    (RE : Sym2 V → Sym2 V → Prop) (hsym : Std.Symm RE) (q D k : ℕ)
    (hk : 2 ≤ k) (hlocal : LocallyBounded G RE q) (hmax : ∀ v, G.degree v ≤ D) :
    (Fintype.card (EdgeConflictCycleHom G RE k))^2 ≤
      (2*k)^2 * D*(k*q) * totalPairedWalks G (k-1) * totalPairedWalks G k := by
  have hcount := Nat.pow_le_pow_left (card_edgeConflictCycleHom_le G RE hsym k hk) 2
  have hm := card_markedCycleHom_sq_le G RE q D k hk hlocal hmax
  calc
    _ ≤ ((2*k) * Fintype.card (MarkedCycleHom G RE k hk))^2 := hcount
    _ = (2*k)^2 * (Fintype.card (MarkedCycleHom G RE k hk))^2 := by rw [mul_pow]
    _ ≤ (2*k)^2 * (D*(k*q) * totalPairedWalks G (k-1) * totalPairedWalks G k) :=
      Nat.mul_le_mul_left _ hm
    _ = _ := by ring

end E571ConflictWalkAverage
