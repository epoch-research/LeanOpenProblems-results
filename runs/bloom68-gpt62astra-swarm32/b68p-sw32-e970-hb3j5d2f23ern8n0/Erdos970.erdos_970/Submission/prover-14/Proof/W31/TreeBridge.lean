import Submission.Proof.W31.Paths
import Submission.Proof.BuchstabTree18

/-!
# The ordinary lower Buchstab support as passed paths

A node is sent to its list of primes in strictly decreasing order. For a
possibly incomplete prime pool the image consists exactly of the passed
paths using that pool; for the completed pool this is **all** paths, including
the root. Only the Boolean test level is floored. The state energy, including
after compression, stays real, and a strict real prime endpoint is ceiled.
-/

namespace Pass31.TreeBridge

open Finset Real
open BuchstabTree18 (Node lowerTest modulus below support)

abbrev root (D : ℝ) (w : ℕ) : State := ⟨D, w, false⟩

noncomputable abbrev ordinarySupport (D : ℝ) (P : Node) := support P (lowerTest ⌊D⌋₊)

/-- The **complete** prime pool at the strict integer endpoint. -/
def primesBelow (w : ℕ) : Node := (range w).filter Nat.Prime

@[simp] theorem mem_primesBelow {p w : ℕ} : p ∈ primesBelow w ↔ p.Prime ∧ p < w := by
  simp [primesBelow, and_comm]

/-- Exactly the root hypotheses needed on the available primes. In particular
`w^2 ≤ D` is *not* required (a ceiled endpoint need not satisfy it). -/
def Fits (P : Node) (D : ℝ) (w : ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ p < w ∧ (p : ℝ)^2 ≤ D

theorem fits_of_real {P : Node} {D z : ℝ} (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) < z)
    (hz : z ≤ √D) : Fits P D ⌈z⌉₊ := by
  intro p hp
  obtain ⟨hprime, hlt⟩ := hP p hp
  exact ⟨hprime, Nat.lt_ceil.mpr hlt,
    (Real.le_sqrt' (Nat.cast_pos.mpr hprime.pos)).mp (hlt.le.trans hz)⟩

theorem fits_primesBelow_ceil {D z : ℝ} (hz : z ≤ √D) : Fits (primesBelow ⌈z⌉₊) D ⌈z⌉₊ :=
  fits_of_real (fun _ hp => ⟨(mem_primesBelow.mp hp).1, Nat.lt_ceil.mp (mem_primesBelow.mp hp).2⟩) hz

/-- After a nonempty passed path ending in the lower phase, the last checked
cube implies the full endpoint-square bound at the *real* residual level. -/
theorem square_le_endState_of_lower {s : State} {ps : List ℕ} (h : Passes s ps)
    (hn : ps ≠ []) (hσ : (endState s ps).σ = false) :
    ((endState s ps).w : ℝ)^2 ≤ (endState s ps).E := by
  induction ps generalizing s with
  | nil => exact (hn rfl).elim
  | cons p ps ih =>
    obtain ⟨hk, ht⟩ := passes_cons.mp h
    by_cases he : ps = []
    · subst ps
      obtain ⟨_, hp, hc⟩ := mem_kids.mp hk
      have hs : s.σ = true := by simpa using hσ
      change (p : ℝ)^2 ≤ s.E / p
      apply (le_div_iff₀ (Nat.cast_pos.mpr hp.pos)).mpr
      simpa [hs, beta, pow_succ] using hc
    · exact ih ht he hσ

/-- Natural level after any compression; in particular a new Boolean subtree
uses `⌊s.E⌋₊ / ps.prod`, *not* a rounding of the prime cutoff. -/
theorem floor_endState_E (s : State) (ps : List ℕ) :
    ⌊(endState s ps).E⌋₊ = ⌊s.E⌋₊ / ps.prod := by
  rw [endState_E, Nat.floor_div_natCast]

theorem fits_endState_of_lower {s : State} {ps : List ℕ} (h : Passes s ps) (hn : ps ≠ [])
    (hσ : (endState s ps).σ = false) :
    Fits (primesBelow (endState s ps).w) (endState s ps).E (endState s ps).w := by
  intro p hp
  obtain ⟨hpr, hlt⟩ := mem_primesBelow.mp hp
  exact ⟨hpr, hlt, (pow_le_pow_left₀ (Nat.cast_nonneg p) (Nat.cast_le.mpr hlt.le) 2).trans
    (square_le_endState_of_lower h hn hσ)⟩

/-- The product used by the Boolean cut is the path product, without any
primality assumption when the path is known to have no repetitions. -/
theorem modulus_toFinset {ps : List ℕ} (h : ps.Nodup) : modulus ps.toFinset = ps.prod := by
  simpa [modulus] using (List.prod_toFinset (fun x : ℕ => x) h)

/-- The two encodings are inverse on a passed path (including `[]`). -/
theorem sort_toFinset_of_passes {s : State} {ps : List ℕ} (h : Passes s ps) :
    ps.toFinset.sort (· ≥ ·) = ps :=
  (List.toFinset_sort _ h.nodup).mpr (h.decreasing.imp fun hab => hab.le)

private theorem odd_succ_iff_bodd_false (n : ℕ) : Odd (n + 1) ↔ n.bodd = false := by
  rw [Nat.odd_add_one, Nat.odd_iff, Nat.mod_two_of_bodd]; cases n.bodd <;> decide

/-- Algebra at a checked step, including equality at the natural floor. -/
theorem checked_cut_iff {D : ℝ} {d q : ℕ} (hd : 0 < d) (hq : 0 < q) :
    (q * d) * q^2 ≤ ⌊D⌋₊ ↔ (q : ℝ)^3 ≤ D / d := by
  rw [Nat.le_floor_iff' (by positivity : q * d * q^2 ≠ 0), le_div_iff₀ (Nat.cast_pos.mpr hd)]
  push_cast
  ring_nf

/-- Local compatibility for an appended new least prime. Only every second
Boolean edge is checked. The intervening path square is automatic either
from the root prime cap or from the preceding checked cube. -/
private theorem append_test_iff {D : ℝ} {w q : ℕ} {ps : List ℕ}
    (h : Passes (root D w) ps) (hp : q.Prime) (hq : q < (endState (root D w) ps).w)
    (hroot : (q : ℝ)^2 ≤ D) (hnew : q ∉ ps.toFinset) :
    lowerTest ⌊D⌋₊ (insert q ps.toFinset) q ↔ q ∈ (endState (root D w) ps).kids := by
  have hphase : (endState (root D w) ps).σ = ps.length.bodd := by simp [endState_σ, root]
  rw [mem_kids, and_iff_right hq, and_iff_right hp, lowerTest,
    card_insert_of_notMem hnew, List.toFinset_card_of_nodup h.nodup, odd_succ_iff_bodd_false,
    show modulus (insert q ps.toFinset) = q * ps.prod by
      rw [modulus, prod_insert hnew]; exact congrArg (q * ·) (modulus_toFinset h.nodup),
    checked_cut_iff h.prod_pos hp.pos, hphase]
  cases hpar : ps.length.bodd with
  | false =>
    simp only [true_or, beta, Bool.false_eq_true, ↓reduceIte, true_iff]
    by_cases hempty : ps = []
    · simpa [hempty] using hroot
    · exact (pow_le_pow_left₀ (Nat.cast_nonneg q) (Nat.cast_le.mpr hq.le) 2).trans
        (square_le_endState_of_lower h hempty (hphase.trans hpar))
  | true => simp [beta, endState_E, root]

private theorem passes_toFinset_iff {D : ℝ} {w : ℕ} {P : Node} (hP : Fits P D w)
    {ps : List ℕ} (hd : ps.Pairwise (· > ·)) (hm : ∀ p ∈ ps, p ∈ P) :
    BuchstabTree18.Passes (lowerTest ⌊D⌋₊) ps.toFinset ↔ Passes (root D w) ps := by
  induction ps using List.reverseRecOn with
  | nil => simp [BuchstabTree18.Passes]
  | append_singleton ps q ih =>
    have hqP : q ∈ P := hm _ (by simp)
    obtain ⟨hp, hw, hc⟩ := hP q hqP
    have hdec := List.pairwise_append.mp hd
    have hlt : ∀ p ∈ ps, q < p := fun p hx => hdec.2.2 p hx q (by simp)
    have hb : q ∈ below P ps.toFinset :=
      mem_filter.mpr ⟨hqP, fun p hx => hlt p (List.mem_toFinset.mp hx)⟩
    have hq : q < (endState (root D w) ps).w := by
      rw [endState_w]
      rcases List.mem_cons.mp (List.getLastD_mem_cons (a := w) (l := ps)) with he | hin
      · exact hw.trans_eq he.symm
      · exact hlt _ hin
    have he : (ps ++ [q]).toFinset = insert q ps.toFinset := by simp
    rw [he, BuchstabTree18.passes_insert hb, passes_append,
      ih hdec.1 (fun p hx => hm _ (List.mem_append_left _ hx))]
    simp only [passes_cons, passes_nil, and_true]
    exact and_congr_right fun h => append_test_iff h hp hq hc (BuchstabTree18.below_notMem hb)

/-- Membership equivalence for any prime pool. The subset condition cannot
be dropped for an incomplete pool. -/
theorem mem_support_iff {D : ℝ} {w : ℕ} {P T : Node} (hP : Fits P D w) :
    T ∈ ordinarySupport D P ↔ T ⊆ P ∧ T.sort (· ≥ ·) ∈ (root D w).paths := by
  rw [BuchstabTree18.mem_support, mem_paths]
  refine and_congr_right fun hsub => ?_
  simpa using passes_toFinset_iff hP T.sortedGT_sort.pairwise
    (fun p hp => hsub ((T.mem_sort (· ≥ ·)).mp hp))

/-- A genuine passed path is a Boolean node precisely when it uses the pool. -/
theorem toFinset_mem_support_iff {D : ℝ} {w : ℕ} {P : Node} (hP : Fits P D w)
    {ps : List ℕ} (h : ps ∈ (root D w).paths) :
    ps.toFinset ∈ ordinarySupport D P ↔ ps.toFinset ⊆ P := by
  rw [mem_support_iff hP, sort_toFinset_of_passes (mem_paths.mp h), and_iff_left h]

/-- No assumptions on the energy are needed to bound the primes of a path. -/
theorem toFinset_subset_primesBelow {s : State} {ps : List ℕ} (h : Passes s ps) :
    ps.toFinset ⊆ primesBelow s.w := fun _ hp =>
  mem_primesBelow.mpr (h.mem_info _ (List.mem_toFinset.mp hp))

/-- For a complete pool the subset condition is automatic. -/
theorem mem_complete_support_iff {D : ℝ} {w : ℕ} {T : Node} (hP : Fits (primesBelow w) D w) :
    T ∈ ordinarySupport D (primesBelow w) ↔ T.sort (· ≥ ·) ∈ (root D w).paths := by
  rw [mem_support_iff hP]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  simpa using toFinset_subset_primesBelow (mem_paths.mp h)

/-- The arbitrary named pool form of completion, preserving the strict `< z`
and accepting integer ties in every level cut. -/
theorem primesBelow_ceil_eq {P : Node} {z : ℝ}
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p : ℝ) < z) : primesBelow ⌈z⌉₊ = P := by
  ext p; rw [mem_primesBelow, Nat.lt_ceil, hP]

theorem mem_support_iff_real {D z : ℝ} {P T : Node} (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p : ℝ) < z)
    (hz : z ≤ √D) : T ∈ support P (lowerTest ⌊D⌋₊) ↔
    T.sort (· ≥ ·) ∈ (State.mk D ⌈z⌉₊ false).paths :=
  primesBelow_ceil_eq hP ▸ mem_complete_support_iff (T := T) (fits_primesBelow_ceil hz)

/-- Completing a prime pool never changes the tests of an old node. The old
support is exactly the completed support restricted to subsets of the old pool.
This combinatorial fact needs neither primality nor a level bound. -/
theorem support_eq_filter_completion {P Q : Node} (hPQ : P ⊆ Q) (test : Node → ℕ → Prop) :
    support P test = (support Q test).filter fun T => T ⊆ P := by
  ext T; simp only [mem_filter, BuchstabTree18.mem_support]
  exact ⟨fun ⟨hs, ht⟩ => ⟨⟨hs.trans hPQ, ht⟩, hs⟩, fun ⟨⟨_, ht⟩, hs⟩ => ⟨hs, ht⟩⟩

/-- Reindex an incomplete pool at a completed support by assigning zero to
terms involving a missing index. This does not identify different actual labels. -/
theorem sum_support_eq_completed {M : Type*} [AddCommMonoid M] {P Q : Node} (hPQ : P ⊆ Q)
    (test : Node → ℕ → Prop) (f : Node → M) : (∑ T ∈ support P test, f T) =
    ∑ T ∈ support Q test, if T ⊆ P then f T else 0 := by
  rw [support_eq_filter_completion hPQ, sum_filter]

/-- A descending sort is a global embedding of nodes. -/
def sortPath : Node ↪ List ℕ where
  toFun T := T.sort (· ≥ ·)
  inj' := fun _ _ e => by simpa using congrArg List.toFinset e

@[simp] theorem sortPath_apply (T : Node) : sortPath T = T.sort (· ≥ ·) := rfl

/-- The filter is essential for a pool with missing prime rows. -/
noncomputable def poolPaths (s : State) (P : Node) : Finset (List ℕ) :=
  s.paths.filter fun ps => ps.toFinset ⊆ P

@[simp] theorem mem_poolPaths {s : State} {P : Node} {ps : List ℕ} :
    ps ∈ poolPaths s P ↔ ps ∈ s.paths ∧ ps.toFinset ⊆ P := mem_filter

@[simp] theorem poolPaths_complete (s : State) : poolPaths s (primesBelow s.w) = s.paths :=
  filter_true_of_mem fun _ h => toFinset_subset_primesBelow (mem_paths.mp h)

/-- Exact finite enumeration, in both directions: even incomplete prime pools
have no duplicate encodings. -/
theorem map_sort_support {D : ℝ} {w : ℕ} {P : Node} (hP : Fits P D w) :
    (ordinarySupport D P).map sortPath = poolPaths (root D w) P := by
  ext ps; rw [mem_map, mem_poolPaths]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hs, hp⟩ := (mem_support_iff hP).mp hT
    exact ⟨hp, by simpa using hs⟩
  · rintro ⟨hp, hs⟩
    have he := sort_toFinset_of_passes (mem_paths.mp hp)
    exact ⟨ps.toFinset, (toFinset_mem_support_iff hP hp).mpr hs, he⟩

theorem map_sort_complete_support {D : ℝ} {w : ℕ} (hP : Fits (primesBelow w) D w) :
    (ordinarySupport D (primesBelow w)).map sortPath = (root D w).paths :=
  (map_sort_support hP).trans (poolPaths_complete (root D w))

theorem image_toFinset_poolPaths {D : ℝ} {w : ℕ} {P : Node} (hP : Fits P D w) :
    (poolPaths (root D w) P).image List.toFinset = ordinarySupport D P := by
  ext T; rw [← map_sort_support hP, mem_image]; simp [mem_map]

theorem image_toFinset_paths {D : ℝ} {w : ℕ} (hP : Fits (primesBelow w) D w) :
    (root D w).paths.image List.toFinset = ordinarySupport D (primesBelow w) := by
  rw [← poolPaths_complete (root D w)]; exact image_toFinset_poolPaths hP

/-- Typed bijection for the completed ordinary root, with the indicated maps
as its literal forward and inverse functions. -/
noncomputable def supportEquivPaths {D : ℝ} {w : ℕ} (hP : Fits (primesBelow w) D w) :
    ↥(ordinarySupport D (primesBelow w)) ≃ ↥(root D w).paths where
  toFun T := ⟨T.val.sort (· ≥ ·), (mem_complete_support_iff hP).mp T.property⟩
  invFun ps := ⟨ps.val.toFinset, (toFinset_mem_support_iff hP ps.property).mpr
    (toFinset_subset_primesBelow (mem_paths.mp ps.property))⟩
  left_inv _ := Subtype.ext (sort_toFinset ..)
  right_inv ps := Subtype.ext (sort_toFinset_of_passes (mem_paths.mp ps.property))

/-- The smaller indices in the Boolean cell are precisely the primes below
the current endpoint, not those below the starting endpoint. -/
theorem below_complete_path {s : State} {ps : List ℕ} (h : Passes s ps) :
    below (primesBelow s.w) ps.toFinset = primesBelow (endState s ps).w := by
  induction ps generalizing s with
  | nil => simp [below]
  | cons p ps ih =>
    obtain ⟨hk, ht⟩ := passes_cons.mp h
    rw [endState_cons, ← ih ht]
    ext q
    simp only [below, mem_filter, List.toFinset_cons, forall_mem_insert, mem_primesBelow, child_w]
    exact ⟨fun ⟨⟨hpr, _⟩, hlt, hrest⟩ => ⟨⟨hpr, hlt⟩, hrest⟩,
      fun ⟨⟨hpr, hlt⟩, hrest⟩ => ⟨⟨hpr, hlt.trans (mem_kids.mp hk).1⟩, hlt, hrest⟩⟩

private theorem root_eq_of_lower {s : State} (h : s.σ = false) : root s.E s.w = s := by
  cases s; simp_all [root]

/-- For any reachable nonempty lower node, attach a Boolean suffix at the
**floored residual** level and exactly recover the corresponding continuations
of the original passed prefix. -/
theorem mem_compressed_support_iff {s : State} {ps : List ℕ} {T : Node}
    (h : Passes s ps) (hn : ps ≠ []) (hσ : (endState s ps).σ = false) :
    T ∈ support (below (primesBelow s.w) ps.toFinset) (lowerTest (⌊s.E⌋₊ / ps.prod)) ↔
    ps ++ T.sort (· ≥ ·) ∈ s.paths := by
  rw [below_complete_path h, ← floor_endState_E, mem_paths, passes_append, and_iff_right h,
    ← mem_paths]
  have he := mem_complete_support_iff (T := T) (fits_endState_of_lower h hn hσ)
  rwa [root_eq_of_lower hσ] at he

/-- The root-inclusive version, for a completed lower root. No convention
about the minimum of the empty node is necessary. -/
theorem mem_compressed_complete_support_iff {D : ℝ} {w : ℕ} {ps : List ℕ} {T : Node}
    (hP : Fits (primesBelow w) D w) (h : Passes (root D w) ps)
    (hσ : (endState (root D w) ps).σ = false) :
    T ∈ support (below (primesBelow w) ps.toFinset) (lowerTest (⌊D⌋₊ / ps.prod)) ↔
    ps ++ T.sort (· ≥ ·) ∈ (root D w).paths := by
  by_cases hn : ps = []
  · simpa [hn, below] using (mem_complete_support_iff (T := T) hP)
  · exact mem_compressed_support_iff (s := root D w) (ps := ps) (T := T) h hn hσ

/-- Natural-level entry point for the original Boolean API. -/
theorem mem_support_nat_iff {D : ℕ} {z : ℝ} {P T : Node}
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p : ℝ) < z) (hz : z ≤ √(D : ℝ)) :
    T ∈ support P (lowerTest D) ↔ T.sort (· ≥ ·) ∈ (root D ⌈z⌉₊).paths := by
  simpa only [Nat.floor_natCast] using mem_support_iff_real (T := T) hP hz

/- ## Cardinalities, products, and signed sums -/

theorem card_support {D : ℝ} {w : ℕ} {P : Node} (hP : Fits P D w) :
    (ordinarySupport D P).card = (poolPaths (root D w) P).card := by
  rw [← map_sort_support hP, card_map]

theorem card_support_le_paths {D : ℝ} {w : ℕ} {P : Node} (hP : Fits P D w) :
    (ordinarySupport D P).card ≤ (root D w).paths.card :=
  (card_support hP).le.trans (card_filter_le ..)

theorem card_complete_support {D : ℝ} {w : ℕ} (hP : Fits (primesBelow w) D w) :
    (ordinarySupport D (primesBelow w)).card = (root D w).paths.card := by
  rw [← map_sort_complete_support hP, card_map]

/-- Direct bound for the *actual* Boolean support, with no completion premise. -/
theorem card_support_le_paths_real {D z : ℝ} {P : Node}
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) < z) (hz : z ≤ √D) :
    (support P (lowerTest ⌊D⌋₊)).card ≤ (State.mk D ⌈z⌉₊ false).paths.card :=
  card_support_le_paths (fits_of_real hP hz)

@[simp] theorem prod_sort (T : Node) : (T.sort (· ≥ ·)).prod = modulus T := by
  simpa only [sort_toFinset] using (modulus_toFinset (T.sort_nodup (· ≥ ·))).symm

theorem image_modulus_complete_support {D : ℝ} {w : ℕ} (hP : Fits (primesBelow w) D w) :
    (ordinarySupport D (primesBelow w)).image modulus = (root D w).pathProducts := by
  rw [State.pathProducts, ← map_sort_complete_support hP]; ext d; simp [mem_image, mem_map]

/-- Reindex any sum over nodes, including arbitrary hit indicators or CRT counts. -/
theorem sum_support_eq_poolPaths {M : Type*} [AddCommMonoid M] {D : ℝ} {w : ℕ} {P : Node}
    (hP : Fits P D w) (f : Node → M) : (∑ T ∈ ordinarySupport D P, f T) =
    ∑ ps ∈ poolPaths (root D w) P, f ps.toFinset := by
  rw [← map_sort_support hP]; simp

theorem sum_support_eq_paths {M : Type*} [AddCommMonoid M] {D : ℝ} {w : ℕ}
    (hP : Fits (primesBelow w) D w) (f : Node → M) : (∑ T ∈ ordinarySupport D (primesBelow w), f T) =
    ∑ ps ∈ (root D w).paths, f ps.toFinset := by
  rw [← map_sort_complete_support hP]; simp

theorem signed_sum_support_eq_paths {D : ℝ} {w : ℕ} (hP : Fits (primesBelow w) D w) (f : Node → ℝ) :
    (∑ T ∈ ordinarySupport D (primesBelow w), (-1 : ℝ)^T.card * f T) =
    ∑ ps ∈ (root D w).paths, (-1 : ℝ)^ps.length * f ps.toFinset := by
  rw [← map_sort_complete_support hP]; simp

/-- Ordinary independent main on a possibly incomplete prime pool. -/
theorem signed_main_eq_poolPaths {D : ℝ} {w : ℕ} {P : Node} (hP : Fits P D w) :
    (∑ T ∈ ordinarySupport D P, (-1 : ℝ)^T.card / modulus T) =
    ∑ ps ∈ poolPaths (root D w) P, (-1 : ℝ)^ps.length / ps.prod := by
  rw [← map_sort_support hP]; simp only [sum_map, sortPath_apply, length_sort, prod_sort]

theorem signed_main_eq_paths {D : ℝ} {w : ℕ} (hP : Fits (primesBelow w) D w) :
    (∑ T ∈ ordinarySupport D (primesBelow w), (-1 : ℝ)^T.card / modulus T) =
    ∑ ps ∈ (root D w).paths, (-1 : ℝ)^ps.length / ps.prod := by
  rw [← map_sort_complete_support hP]; simp only [sum_map, sortPath_apply, length_sort, prod_sort]

/-- In particular, the independent main removed at a nonempty lower prefix is
exactly the Boolean main at the residual floor and the remaining prime pool. -/
theorem signed_main_compressed {s : State} {ps : List ℕ} (h : Passes s ps) (hn : ps ≠ [])
    (hσ : (endState s ps).σ = false) :
    (∑ T ∈ support (below (primesBelow s.w) ps.toFinset) (lowerTest (⌊s.E⌋₊ / ps.prod)),
      (-1 : ℝ)^T.card / modulus T) =
    ∑ qs ∈ (endState s ps).paths, (-1 : ℝ)^qs.length / qs.prod := by
  rw [below_complete_path h, ← floor_endState_E]
  simpa only [root_eq_of_lower hσ] using signed_main_eq_paths (fits_endState_of_lower h hn hσ)

/- ## Prefixes and the target profile on Boolean nodes -/

/-- Prefix in the ordered Boolean tree. Ordinary subset inclusion alone is
*not* the prefix relation: every newly adjoined index must be smaller. -/
def NodePrefix (T U : Node) : Prop := T ⊆ U ∧ ∀ q ∈ U \ T, ∀ p ∈ T, q < p

theorem sort_eq_append_sdiff_of_prefix {T U : Node} (h : NodePrefix T U) :
    U.sort (· ≥ ·) = T.sort (· ≥ ·) ++ (U \ T).sort (· ≥ ·) := by
  have hd : (T.sort (· ≥ ·) ++ (U \ T).sort (· ≥ ·)).Pairwise (· > ·) :=
    List.pairwise_append.mpr ⟨T.sortedGT_sort.pairwise, (U \ T).sortedGT_sort.pairwise,
      fun p hp q hq => h.2 q ((mem_sort _).mp hq) p ((mem_sort _).mp hp)⟩
  have he := (List.toFinset_sort (· ≥ ·) hd.nodup).mpr (hd.imp fun hab => hab.le)
  simpa only [List.toFinset_append, sort_toFinset, union_sdiff_of_subset h.1] using he

theorem nodePrefix_iff {T U : Node} : NodePrefix T U ↔ (T.sort (· ≥ ·)).IsPrefix (U.sort (· ≥ ·)) := by
  constructor
  · exact fun h => ⟨_, (sort_eq_append_sdiff_of_prefix h).symm⟩
  · rintro ⟨ps, he⟩
    have hmem (p : ℕ) : p ∈ U ↔ p ∈ T ∨ p ∈ ps := by
      rw [← U.mem_sort (· ≥ ·), ← he, List.mem_append, mem_sort]
    have hd := U.sortedGT_sort.pairwise
    rw [← he, List.pairwise_append] at hd
    exact ⟨fun p hp => (hmem _).mpr (Or.inl hp), fun q hq p hp =>
      hd.2.2 p ((mem_sort _).mpr hp) q (((hmem q).mp (mem_sdiff.mp hq).1).resolve_left (mem_sdiff.mp hq).2)⟩

theorem sort_insert_below {P T : Node} {q : ℕ} (hq : q ∈ below P T) :
    (insert q T).sort (· ≥ ·) = T.sort (· ≥ ·) ++ [q] := by
  have hs : (insert q T) \ T = {q} := by ext p; simp [BuchstabTree18.below_notMem hq]
  have hpre : NodePrefix T (insert q T) := by
    refine ⟨subset_insert .., ?_⟩; rw [hs]; simpa using (mem_filter.mp hq).2
  simpa only [hs, sort_singleton] using sort_eq_append_sdiff_of_prefix hpre

/-- Any prefix antichain can pass between the two encodings; no assertion
about replacing the values on its subtrees is needed here. -/
theorem map_sort_antichain_iff (A : Finset Node) :
    IsAntichain List.IsPrefix (A.map sortPath : Set (List ℕ)) ↔ IsAntichain NodePrefix (A : Set Node) := by
  constructor
  · intro h T hT U hU hne hpre
    exact h (mem_map_of_mem sortPath hT) (mem_map_of_mem sortPath hU)
      (fun e => hne (sortPath.injective e)) (nodePrefix_iff.mp hpre)
  · intro h ps hp qs hq hne hpre
    obtain ⟨T, hT, rfl⟩ := mem_map.mp hp
    obtain ⟨U, hU, rfl⟩ := mem_map.mp hq
    exact h hT hU (fun e => hne (congrArg sortPath e)) (nodePrefix_iff.mpr hpre)

noncomputable abbrev nodeState (s : State) (T : Node) : State := endState s (T.sort (· ≥ ·))

@[simp] theorem nodeState_E (s : State) (T : Node) : (nodeState s T).E = s.E / modulus T := by
  rw [endState_E, prod_sort]

theorem nodeState_phase (s : State) (T : Node) : (nodeState s T).σ = (s.σ ^^ T.card.bodd) := by
  rw [endState_σ, length_sort]

theorem nodeState_lower_iff_even (D : ℝ) (w : ℕ) (T : Node) :
    (nodeState (root D w) T).σ = false ↔ Even T.card := by
  rw [nodeState_phase, Nat.even_iff, Nat.mod_two_of_bodd]
  change (false ^^ T.card.bodd) = false ↔ T.card.bodd.toNat = 0
  cases T.card.bodd <;> decide

theorem floor_nodeState_E (s : State) (T : Node) :
    ⌊(nodeState s T).E⌋₊ = ⌊s.E⌋₊ / modulus T := by rw [nodeState_E, Nat.floor_div_natCast]

/-- At a nonempty Boolean node, the strict endpoint is its actual least prime. -/
theorem nodeState_w_of_nonempty (s : State) {T : Node} (h : T.Nonempty) :
    (nodeState s T).w = T.min' h := by
  have hne := List.ne_nil_of_mem ((T.mem_sort (· ≥ ·)).mpr (T.min'_mem h))
  rw [endState_w, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  apply Eq.symm; rw [min'_eq_iff]
  exact ⟨(T.mem_sort _).mp (List.getLast_mem hne), fun q hq =>
    (T.pairwise_sort (· ≥ ·)).rel_getLast ((T.mem_sort _).mpr hq)⟩

/-- A finite subtree membership test stated purely with Boolean nodes. Strip
an even retained prefix, divide the *integer* level by its modulus, and keep
exactly the primes below it. It also covers the empty prefix and `T = U`. -/
theorem mem_support_iff_suffix_of_prefix {D : ℝ} {w : ℕ} {T U : Node}
    (hP : Fits (primesBelow w) D w) (hT : T ∈ ordinarySupport D (primesBelow w))
    (heven : Even T.card) (hpre : NodePrefix T U) :
    U ∈ ordinarySupport D (primesBelow w) ↔
    U \ T ∈ support (below (primesBelow w) T) (lowerTest (⌊D⌋₊ / modulus T)) := by
  have hpass := mem_paths.mp ((mem_complete_support_iff hP).mp hT)
  have hσ := (nodeState_lower_iff_even D w T).mpr heven
  have he := mem_compressed_complete_support_iff (T := U \ T) hP hpass hσ
  rw [mem_complete_support_iff hP, sort_eq_append_sdiff_of_prefix hpre]
  simpa only [sort_toFinset, prod_sort] using he.symm

/-- Target antichain as a literal subset of the ordinary Boolean support. -/
noncomputable def targetNodes (D : ℝ) (w : ℕ) (P : Node) (t : ℝ) : Finset Node := by
  classical exact (ordinarySupport D P).filter fun T => Target t (nodeState (root D w) T)

@[simp] theorem mem_targetNodes {D t : ℝ} {w : ℕ} {P T : Node} : T ∈ targetNodes D w P t ↔
    T ∈ ordinarySupport D P ∧ Target t (nodeState (root D w) T) := by classical exact mem_filter

theorem mem_targetNodes_iff {D t : ℝ} {w : ℕ} {P T : Node} (hP : Fits P D w) :
    T ∈ targetNodes D w P t ↔ T ⊆ P ∧ T.sort (· ≥ ·) ∈ (root D w).targetPaths t := by
  rw [mem_targetNodes, mem_support_iff hP, mem_paths, mem_targetPaths, and_assoc]

theorem targetNodes_even {D t : ℝ} {w : ℕ} {P T : Node} (h : T ∈ targetNodes D w P t) : Even T.card := by
  exact (nodeState_lower_iff_even D w T).mp (mem_targetNodes.mp h).2.phase

theorem map_sort_complete_targetNodes {D : ℝ} {w : ℕ} (hP : Fits (primesBelow w) D w) (t : ℝ) :
    (targetNodes D w (primesBelow w) t).map sortPath = (root D w).targetPaths t := by
  classical
  rw [State.targetPaths, ← map_sort_complete_support hP, filter_map]; rfl

theorem targetNodes_antichain {D : ℝ} {w : ℕ} {P : Node} (hP : Fits P D w) (t : ℝ) :
    IsAntichain NodePrefix (targetNodes D w P t : Set Node) := by
  intro T hT U hU hne hpre
  exact hne (sortPath.injective (eq_of_prefix_of_mem_targetPaths ((mem_targetNodes_iff hP).mp hT).2
    ((mem_targetNodes_iff hP).mp hU).2 (nodePrefix_iff.mp hpre)))

theorem card_targetNodes {D : ℝ} {w : ℕ} (hP : Fits (primesBelow w) D w) (t : ℝ) :
    (targetNodes D w (primesBelow w) t).card = ((root D w).targetPaths t).card := by
  rw [← map_sort_complete_targetNodes hP, card_map]

/-- Literal weighted profile equality on the Boolean antichain, retaining
real energies (no floor in the weight or in the target predicate). -/
theorem F_eq_sum_targetNodes {D : ℝ} {w : ℕ} (hP : Fits (primesBelow w) D w) (t : ℝ) :
    F t (root D w) = ∑ T ∈ targetNodes D w (primesBelow w) t,
      (D / modulus T) / (log (D / modulus T))^2 := by
  rw [F, ← map_sort_complete_targetNodes hP, sum_map]
  simp only [sortPath_apply, State.ell, endState_E, prod_sort, root]

end Pass31.TreeBridge
