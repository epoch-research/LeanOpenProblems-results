import Submission.PathCounting
import Submission.FanSelection25

/-!
# Extracting concrete brooms from simple paths

Paths are ordered vertex vectors, as in `Erdos571.PathCounting`.  The support
used for packing deletes the original root, but retains the first neighbour.
The incidence estimates below are derived from the maximum-degree hypothesis,
not assumptions on an abstract set system.
-/

set_option maxHeartbeats 800000

namespace Erdos571.PathBroom28

open Finset
open scoped Classical

variable {V : Type*}

/-- All vertices of a vector, with repetitions removed. -/
noncomputable def vertices {n : ℕ} (p : Fin n → V) : Finset V :=
  Finset.univ.image p

/-- The vertices after the initial vertex.  For a simple path this deletes
exactly its root. -/
noncomputable def support {n : ℕ} (p : Fin (n + 1) → V) : Finset V :=
  vertices (Fin.tail p)

/-- The first neighbour of a positive-length path.  Only lengths at least two
are used in the extraction theorem. -/
def first {n : ℕ} (p : Fin (n + 1) → V) : V := p 1

@[simp] lemma mem_vertices {n : ℕ} (p : Fin n → V) (v : V) :
    v ∈ vertices p ↔ ∃ j, p j = v := by
  simp [vertices]

@[simp] lemma mem_support {n : ℕ} (p : Fin (n + 1) → V) (v : V) :
    v ∈ support p ↔ ∃ j : Fin n, p j.succ = v := by
  simp [support, Fin.tail]

lemma support_card_le {n : ℕ} (p : Fin (n + 1) → V) :
    (support p).card ≤ n := by
  exact (Finset.card_image_le).trans_eq (Finset.card_univ.trans (Fintype.card_fin n))

lemma root_not_mem_support {n : ℕ} {p : Fin (n + 1) → V}
    (hp : Function.Injective p) : p 0 ∉ support p := by
  rintro hv
  obtain ⟨j, hj⟩ := (mem_support p (p 0)).mp hv
  exact Fin.succ_ne_zero j (hp hj)

lemma first_mem_support {n : ℕ} (p : Fin (n + 2) → V) :
    first p ∈ support p := by
  exact (mem_support p (first p)).mpr ⟨0, rfl⟩

lemma tail_injective {n : ℕ} {p : Fin (n + 2) → V}
    (hp : Function.Injective p) : Function.Injective (Fin.tail p) :=
  hp.comp (Fin.succ_injective _)

/-- Erasing the first neighbour leaves precisely the vertices strictly after
that neighbour.  Simplicity rules out a second occurrence of the centre. -/
lemma support_tail_eq_erase {n : ℕ} {p : Fin (n + 2) → V}
    (hp : Function.Injective p) :
    support (Fin.tail p) = (support p).erase (first p) := by
  ext v
  constructor
  · intro hv
    obtain ⟨j, hj⟩ := (mem_support (Fin.tail p) v).mp hv
    apply Finset.mem_erase.mpr
    constructor
    · intro heq
      have hidx := congrArg Fin.val (hp (hj.trans heq))
      simp at hidx
    · exact (mem_support p v).mpr ⟨j.succ, hj⟩
  · intro hv
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
    obtain ⟨j, hj⟩ := (mem_support p v).mp hmem
    induction j using Fin.cases with
    | zero => exact (hne hj.symm).elim
    | succ j => exact (mem_support (Fin.tail p) v).mpr ⟨j, hj⟩

lemma erased_support_nonempty {n : ℕ} {p : Fin (n + 3) → V}
    (hp : Function.Injective p) : ((support p).erase (first p)).Nonempty := by
  rw [← support_tail_eq_erase hp]
  exact ⟨first (Fin.tail p), first_mem_support (Fin.tail p)⟩

lemma first_adj {n : ℕ} {G : SimpleGraph V} {u : V} {p : Fin (n + 2) → V}
    (hstart : p 0 = u) (hwalk : PathCounting.IsWalk G p) :
    G.Adj u (first p) := by
  simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hstart, first] using hwalk 0

/-- Deleting the common root is injective on any family with a fixed start. -/
lemma tail_injOn {n : ℕ} {u : V} {P : Finset (Fin (n + 1) → V)}
    (hstart : ∀ p ∈ P, p 0 = u) : Set.InjOn Fin.tail (P : Set (Fin (n + 1) → V)) := by
  intro p hp q hq hpq
  funext j
  induction j using Fin.cases with
  | zero => exact (hstart p hp).trans (hstart q hq).symm
  | succ j => exact congrFun hpq j

section DegreeBounds

variable [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D)

include hD

/-- Global fixed-vertex incidence: at most `i D^(i-1)` fixed-start `i`-paths
use a specified nonroot vertex.  The estimate even holds for walks. -/
lemma global_incidence_le (i : ℕ) (u : V) (P : Finset (Fin (i + 1) → V))
    (hstart : ∀ p ∈ P, p 0 = u) (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (v : V) :
    (P.filter (fun p => v ∈ support p)).card ≤ i * D ^ (i - 1) := by
  simpa only [mem_support, Finset.mem_singleton, Finset.card_singleton, Nat.mul_one]
    using PathCounting.family_hits_card_le G D hD i u P {v} hstart hwalk

/-- Within a fixed first-neighbour fibre, incidence away from that neighbour
is at most `(n+1) D^n` for full paths of length `n+2`.  Delete the common root,
then apply the checked forbidden-vertex bound to the length-`n+1` tails. -/
lemma fiber_incidence_le (n : ℕ) (u : V) (P : Finset (Fin (n + 3) → V))
    (hstart : ∀ p ∈ P, p 0 = u) (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (b v : V) (hv : v ≠ b) :
    (P.filter (fun p => first p = b ∧ v ∈ support p)).card ≤ (n + 1) * D ^ n := by
  let F := P.filter (fun p => first p = b ∧ v ∈ support p)
  let T := F.image Fin.tail
  have hFsub : F ⊆ P := Finset.filter_subset _ _
  have hinj : Set.InjOn Fin.tail (F : Set (Fin (n + 3) → V)) :=
    tail_injOn (fun p hp => hstart p (hFsub hp))
  have htstart : ∀ q ∈ T, q 0 = b := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hp).2.1
  have htwalk : ∀ q ∈ T, PathCounting.IsWalk G q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact PathCounting.isWalk_tail G (hwalk p (hFsub hp))
  have hthit : ∀ q ∈ T, ∃ j : Fin (n + 1), q j.succ ∈ ({v} : Finset V) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hpf := (Finset.mem_filter.mp hp).2
    obtain ⟨j, hj⟩ := (mem_support p v).mp hpf.2
    induction j using Fin.cases with
    | zero => exact (hv (hj.symm.trans hpf.1)).elim
    | succ j => exact ⟨j, Finset.mem_singleton.mpr hj⟩
  have hbound := PathCounting.family_hits_card_le G D hD (n + 1) b T {v}
    htstart htwalk
  rw [Finset.filter_eq_self.mpr hthit] at hbound
  change (F.image Fin.tail).card ≤ _ at hbound
  rw [Finset.card_image_of_injOn hinj] at hbound
  simpa only [Finset.card_singleton, Nat.mul_one, Nat.add_sub_cancel] using hbound

/-- All first neighbours belong to the root's actual neighbourhood, so there
are at most `D` centre fibres. -/
lemma centers_card_le (n : ℕ) (u : V) (P : Finset (Fin (n + 2) → V))
    (hstart : ∀ p ∈ P, p 0 = u) (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p) :
    (P.image first).card ≤ D := by
  have hsub : P.image first ⊆ G.neighborFinset u := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact (G.mem_neighborFinset u _).mpr (first_adj (hstart p hp) (hwalk p hp))
  exact (Finset.card_le_card hsub).trans (by simpa using hD u)

end DegreeBounds

/-- A system of `Q` brooms, with `t` arms each.  `arms h` consists of original
simple paths, not equivalence classes.  Different brooms have disjoint full
supports after deleting the common root.  Within a broom the tails may meet
only at their common first neighbour.  In particular their endpoints are
also distinct.  Keeping `arms_subset` preserves every restriction imposed
on the original family, including endpoint and forbidden-vertex conditions. -/
structure BroomSystem {i : ℕ} (G : SimpleGraph V) (u : V)
    (P : Finset (Fin (i + 1) → V)) (Q t : ℕ) where
  center : Fin Q → V
  arms : Fin Q → Finset (Fin (i + 1) → V)
  centers_injective : Function.Injective center
  adjacent : ∀ h, G.Adj u (center h)
  arms_subset : ∀ h, arms h ⊆ P
  arms_card : ∀ h, (arms h).card = t
  starts : ∀ h p, p ∈ arms h → p 0 = u
  walks : ∀ h p, p ∈ arms h → PathCounting.IsWalk G p
  simple : ∀ h p, p ∈ arms h → Function.Injective p
  first_eq : ∀ h p, p ∈ arms h → first p = center h
  center_mem : ∀ h p, p ∈ arms h → center h ∈ support p
  root_avoided : ∀ h p, p ∈ arms h → u ∉ support p
  within : ∀ h, (arms h : Set (Fin (i + 1) → V)).PairwiseDisjoint
    (fun p => (support p).erase (center h))
  across : Pairwise (fun h k => Disjoint ((arms h).biUnion support) ((arms k).biUnion support))

/-- An integer-only sufficient threshold.  It is deliberately a little larger
than the optimized paper bound: the generic selection theorem uses rank `i`
for both the full support and the centre-erased support. -/
def broomThreshold (i D Q t : ℕ) : ℕ :=
  (Q * t * i ^ 2 + i * (t - 1) * (i - 1)) * D ^ (i - 1)

/-- Concrete extraction for length `n+2`; the arms after deleting the root
have length `n+1`.  Both incidence bounds and the number of centre fibres
are proved from the graph's maximum degree. -/
theorem exists_brooms_add_two [Fintype V] (G : SimpleGraph V)
    (D n Q t : ℕ) (hD : ∀ v, G.degree v ≤ D) (ht : 0 < t)
    (u : V) (P : Finset (Fin (n + 3) → V))
    (hstart : ∀ p ∈ P, p 0 = u)
    (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (hsimple : ∀ p ∈ P, Function.Injective p)
    (hlarge : broomThreshold (n + 2) D Q t < P.card) :
    Nonempty (BroomSystem G u P Q t) := by
  have hgeneric :
      Q * (t * (n + 2) * ((n + 2) * D ^ (n + 1))) +
        D * ((n + 2) * (t - 1) * ((n + 1) * D ^ n)) < P.card := by
    convert hlarge using 1
    simp only [broomThreshold, show n + 2 - 1 = n + 1 by omega, pow_succ]
    ring
  obtain ⟨S, hScard, hSstar, hSpair⟩ :=
    FanSelection25.exists_disjoint_stars P first support
      (n + 2) D ((n + 2) * D ^ (n + 1)) ((n + 1) * D ^ n) Q t ht
      (fun p _ => first_mem_support p)
      (fun p _ => support_card_le p)
      (fun p hp => erased_support_nonempty (hsimple p hp))
      (centers_card_le G D hD (n + 1) u P hstart hwalk)
      (by simpa only [show n + 2 - 1 = n + 1 by omega] using
        global_incidence_le G D hD (n + 2) u P hstart hwalk)
      (fiber_incidence_le G D hD n u P hstart hwalk) hgeneric
  let e : Fin Q ≃ S := (Finset.equivFinOfCardEq hScard).symm
  let A : Fin Q → Finset (Fin (n + 3) → V) := fun h => (e h).val
  have hAmem (h : Fin Q) : A h ∈ S := (e h).property
  have hA (h : Fin Q) : FanSelection25.IsStar P first support t (A h) :=
    hSstar (A h) (hAmem h)
  have hAinj : Function.Injective A := by
    intro h k heq
    exact e.injective (Subtype.ext heq)
  have hAcross : Pairwise (fun h k =>
      Disjoint ((A h).biUnion support) ((A k).biUnion support)) := by
    intro h k hne
    exact hSpair (hAmem h) (hAmem k) (fun heq => hne (hAinj heq))
  choose c hc using fun h => (hA h).2.2.1
  have hAne (h : Fin Q) : (A h).Nonempty := by
    apply Finset.card_pos.mp
    rw [(hA h).2.1]
    exact ht
  have hcMem (h : Fin Q) : c h ∈ (A h).biUnion support := by
    obtain ⟨p, hp⟩ := hAne h
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hp, ?_⟩
    rw [← hc h p hp]
    exact first_mem_support p
  have hcInj : Function.Injective c := by
    intro h k heq
    by_contra hne
    apply Finset.disjoint_left.mp (hAcross hne) (hcMem h)
    rw [heq]
    exact hcMem k
  refine ⟨{
    center := c
    arms := A
    centers_injective := hcInj
    adjacent := ?_
    arms_subset := fun h => (hA h).1
    arms_card := fun h => (hA h).2.1
    starts := fun h p hp => hstart p ((hA h).1 hp)
    walks := fun h p hp => hwalk p ((hA h).1 hp)
    simple := fun h p hp => hsimple p ((hA h).1 hp)
    first_eq := hc
    center_mem := ?_
    root_avoided := ?_
    within := ?_
    across := hAcross }⟩
  · intro h
    obtain ⟨p, hp⟩ := hAne h
    rw [← hc h p hp]
    exact first_adj (hstart p ((hA h).1 hp)) (hwalk p ((hA h).1 hp))
  · intro h p hp
    rw [← hc h p hp]
    exact first_mem_support p
  · intro h p hp
    rw [← hstart p ((hA h).1 hp)]
    exact root_not_mem_support (hsimple p ((hA h).1 hp))
  · intro h p hp q hq hpq
    simpa only [Function.onFun, hc h p hp, hc h q hq] using (hA h).2.2.2 hp hq hpq

/-- PATH-to-BROOM extraction for every length `i ≥ 2`.  The input may be an
arbitrary finite family of distinct simple paths with common start `u`.
No endpoint regularity, minimum degree, or assumed incidence bound is needed. -/
theorem exists_brooms [Fintype V] (G : SimpleGraph V)
    (D i Q t : ℕ) (hD : ∀ v, G.degree v ≤ D) (hi : 2 ≤ i) (ht : 0 < t)
    (u : V) (P : Finset (Fin (i + 1) → V))
    (hstart : ∀ p ∈ P, p 0 = u)
    (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (hsimple : ∀ p ∈ P, Function.Injective p)
    (hlarge : broomThreshold i D Q t < P.card) :
    Nonempty (BroomSystem G u P Q t) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  exact exists_brooms_add_two G D n Q t hD ht u P hstart hwalk hsimple hlarge

/-- The full vertex support is obtained by restoring the deleted root. -/
lemma vertices_eq_insert_support {i : ℕ} (p : Fin (i + 1) → V) :
    vertices p = insert (p 0) (support p) := by
  ext v
  simp only [mem_vertices, Finset.mem_insert, mem_support]
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.cases with
    | zero => exact Or.inl hj.symm
    | succ j => exact Or.inr ⟨j, hj⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨j.succ, hj⟩

namespace BroomSystem

variable {i Q t : ℕ} {G : SimpleGraph V} {u : V}
    {P : Finset (Fin (i + 1) → V)} (B : BroomSystem G u P Q t)

/-- The selected actual tails, obtained by deleting the original root. -/
noncomputable def tails (h : Fin Q) : Finset (Fin i → V) :=
  (B.arms h).image Fin.tail

lemma tails_card (h : Fin Q) : (B.tails h).card = t := by
  rw [tails, Finset.card_image_of_injOn (tail_injOn (B.starts h)), B.arms_card]

/-- The union used in global packing is exactly the union of the full
vertex supports of the selected tails, including their centres and leaves. -/
lemma tails_vertices (h : Fin Q) :
    (B.tails h).biUnion vertices = (B.arms h).biUnion support := by
  rw [tails, Finset.image_biUnion]
  rfl

lemma tails_across :
    Pairwise (fun h k => Disjoint ((B.tails h).biUnion vertices) ((B.tails k).biUnion vertices)) := by
  intro h k hne
  rw [B.tails_vertices h, B.tails_vertices k]
  exact B.across hne

/-- Distinct arms of one broom meet, after deleting the original root,
exactly at their own centre, not at any leaf or other internal vertex. -/
lemma support_inter_eq_center (h : Fin Q) {p q : Fin (i + 1) → V}
    (hp : p ∈ B.arms h) (hq : q ∈ B.arms h) (hpq : p ≠ q) :
    support p ∩ support q = {B.center h} := by
  apply Finset.Subset.antisymm
  · intro v hv
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact Finset.disjoint_left.mp (B.within h hp hq hpq)
      (Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp hv).1⟩)
      (Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp hv).2⟩)
  · intro v hv
    have heq := Finset.mem_singleton.mp hv
    subst v
    exact Finset.mem_inter.mpr ⟨B.center_mem h p hp, B.center_mem h q hq⟩

/-- Across different brooms, full original paths meet exactly at `u`. -/
lemma full_paths_inter_across {h k : Fin Q} (hhk : h ≠ k)
    {p q : Fin (i + 1) → V} (hp : p ∈ B.arms h) (hq : q ∈ B.arms k) :
    vertices p ∩ vertices q = {u} := by
  have hdis : Disjoint (support p) (support q) :=
    (B.across hhk).mono (Finset.subset_biUnion_of_mem support hp)
      (Finset.subset_biUnion_of_mem support hq)
  ext v
  rw [vertices_eq_insert_support, vertices_eq_insert_support, B.starts h p hp, B.starts k q hq]
  by_cases hv : v = u
  · simp [hv]
  · simp only [Finset.mem_inter, Finset.mem_insert, hv, false_or, Finset.mem_singleton]
    exact ⟨fun h => (Finset.disjoint_left.mp hdis h.1 h.2).elim, fun h => h.elim⟩

end BroomSystem

namespace BroomSystem

variable {n Q t : ℕ} {G : SimpleGraph V} {u : V}
    {P : Finset (Fin (n + 3) → V)} (B : BroomSystem G u P Q t)

/-- Every selected tail is a simple length-`n+1` walk starting at its
specified first-neighbour centre and avoiding the original root everywhere. -/
lemma tails_good (h : Fin Q) (q : Fin (n + 2) → V) (hq : q ∈ B.tails h) :
    q 0 = B.center h ∧ PathCounting.IsWalk G q ∧
      Function.Injective q ∧ u ∉ vertices q := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact ⟨B.first_eq h p hp, PathCounting.isWalk_tail G (B.walks h p hp),
    tail_injective (B.simple h p hp), B.root_avoided h p hp⟩

/-- Within each broom, deleting its centre makes the selected tails pairwise
vertex-disjoint; endpoints are not excluded from this disjointness claim. -/
lemma tails_within (h : Fin Q) :
    (B.tails h : Set (Fin (n + 2) → V)).PairwiseDisjoint support := by
  intro q hq r hr hqr
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hr
  change Disjoint (support (Fin.tail p)) (support (Fin.tail p'))
  rw [support_tail_eq_erase (B.simple h p hp), support_tail_eq_erase (B.simple h p' hp'),
    B.first_eq h p hp, B.first_eq h p' hp']
  exact B.within h hp hp' (fun heq => hqr (congrArg Fin.tail heq))

/-- Endpoint constraints on the arbitrary input family are unchanged by
taking the selected tails. -/
lemma tails_endpoints (Y : Set V) (hend : ∀ p ∈ P, p (Fin.last (n + 2)) ∈ Y)
    (h : Fin Q) (q : Fin (n + 2) → V) (hq : q ∈ B.tails h) :
    q (Fin.last (n + 1)) ∈ Y := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact hend p (B.arms_subset h hp)

end BroomSystem

/-- Endpoint-set version, in length-`n+2` coordinates to make the actual
length-`n+1` tail vectors directly available without index casts. -/
theorem exists_brooms_to [Fintype V] (G : SimpleGraph V)
    (D n Q t : ℕ) (hD : ∀ v, G.degree v ≤ D) (ht : 0 < t)
    (u : V) (Y : Set V) (P : Finset (Fin (n + 3) → V))
    (hstart : ∀ p ∈ P, p 0 = u)
    (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (hsimple : ∀ p ∈ P, Function.Injective p)
    (hend : ∀ p ∈ P, p (Fin.last (n + 2)) ∈ Y)
    (hlarge : broomThreshold (n + 2) D Q t < P.card) :
    ∃ B : BroomSystem G u P Q t,
      ∀ h q, q ∈ B.tails h → q (Fin.last (n + 1)) ∈ Y := by
  obtain ⟨B⟩ := exists_brooms_add_two G D n Q t hD ht u P hstart hwalk hsimple hlarge
  exact ⟨B, B.tails_endpoints Y hend⟩

/-- Direct tail-only API: `Q` distinct neighbours of `u`, each with exactly
`t` simple length-`n+1` tails to `Y`.  Full tail supports are disjoint across
centres, and within one centre only that centre may be shared.  Every tail
comes from an original member of `P`, and no tail visits `u`. -/
theorem exists_tail_brooms_to [Fintype V] (G : SimpleGraph V)
    (D n Q t : ℕ) (hD : ∀ v, G.degree v ≤ D) (ht : 0 < t)
    (u : V) (Y : Set V) (P : Finset (Fin (n + 3) → V))
    (hstart : ∀ p ∈ P, p 0 = u)
    (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (hsimple : ∀ p ∈ P, Function.Injective p)
    (hend : ∀ p ∈ P, p (Fin.last (n + 2)) ∈ Y)
    (hlarge : broomThreshold (n + 2) D Q t < P.card) :
    ∃ (c : Fin Q → V) (T : Fin Q → Finset (Fin (n + 2) → V)),
      Function.Injective c ∧ (∀ h, G.Adj u (c h)) ∧
      (∀ h, (T h).card = t) ∧
      (∀ h q, q ∈ T h → q 0 = c h ∧ PathCounting.IsWalk G q ∧
        Function.Injective q ∧ q (Fin.last (n + 1)) ∈ Y ∧ u ∉ vertices q ∧
        ∃ p ∈ P, Fin.tail p = q) ∧
      (∀ h, (T h : Set (Fin (n + 2) → V)).PairwiseDisjoint support) ∧
      Pairwise (fun h k => Disjoint ((T h).biUnion vertices) ((T k).biUnion vertices)) := by
  obtain ⟨B⟩ := exists_brooms_add_two G D n Q t hD ht u P hstart hwalk hsimple hlarge
  refine ⟨B.center, B.tails, B.centers_injective, B.adjacent, B.tails_card, ?_,
    B.tails_within, B.tails_across⟩
  intro h q hq
  obtain ⟨hs, hw, hi, hu⟩ := B.tails_good h q hq
  refine ⟨hs, hw, hi, B.tails_endpoints Y hend h q hq, hu, ?_⟩
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hq
  exact ⟨p, B.arms_subset h hp, heq⟩

end Erdos571.PathBroom28
