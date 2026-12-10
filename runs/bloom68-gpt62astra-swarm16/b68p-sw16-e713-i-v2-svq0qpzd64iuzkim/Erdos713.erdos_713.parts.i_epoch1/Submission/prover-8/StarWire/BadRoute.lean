import Submission.WireDensity

/-!
# Robust routes and the exceptional atom set

A base atom is good when **every** list of at most `K` ordinary labels admits a
clean alternate route of the given exact length, in the ambient graph. Lists
may meet the base atom, its footprint, and either endpoint. Only the strict
interior state labels and the footprints of traversed atoms avoid the list.

This file uses `WireDensity`, not a new closed-walk estimate. Arbitrary finite
parallel atoms are permitted. Maps out of selected subgraphs need not be
injective: it is the carried *original labels* which enforce disjointness.
-/

noncomputable section
open Finset
open scoped Classical
namespace Erdos713.WireConflict
/-- Two-color thinning of bounded atom-wise avoid lists. The red requirements
are `U m`; only `S m \ U m` must be blue. In particular `S m = U m` is legal.
Averaging is on the powerset of the labels that actually occur, so the ambient
label type itself need not be finite. -/
theorem exists_blocker_mask {E L : Type*} (A : Finset E) (U S : E → Finset L) (w : ℕ)
    (hw : ∀ e ∈ A, (S e ∪ U e).card ≤ w) :
    ∃ red : Finset L, A.card ≤ 2^w *
      (A.filter fun e => U e ⊆ red ∧ Disjoint red (S e \ U e)).card := by
  let W := A.biUnion fun e => S e ∪ U e
  let ok (e : E) (r : Finset L) := U e ⊆ r ∧ Disjoint r (S e \ U e)
  have mass (e) (he : e ∈ A) : 2^(W.card - w) ≤ (W.powerset.bipartiteAbove ok e).card := by
    have hU : U e ⊆ W := fun a ha => mem_biUnion.mpr ⟨e, he, mem_union_right _ ha⟩
    have hS : S e ⊆ W := fun a ha => mem_biUnion.mpr ⟨e, he, mem_union_left _ ha⟩
    have hinc : U e ⊆ W \ (S e \ U e) := fun a ha =>
      mem_sdiff.mpr ⟨hU ha, fun h => (mem_sdiff.mp h).2 ha⟩
    calc
      _ ≤ 2 ^ ((W \ (S e \ U e)).card - (U e).card) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [card_sdiff_of_subset (sdiff_subset.trans hS)]
        have hsize := (card_sdiff_add_card (S e) (U e)).trans_le (hw e he)
        omega
      _ = (Icc (U e) (W \ (S e \ U e))).card := (card_Icc_finset hinc).symm
      _ ≤ _ := by
        apply card_le_card
        intro r hr
        obtain ⟨lo, up⟩ := mem_Icc.mp hr
        exact (mem_bipartiteAbove _).mpr ⟨mem_powerset.mpr (up.trans sdiff_subset), lo,
          Finset.disjoint_left.mpr fun a ha h => (mem_sdiff.mp (up ha)).2 h⟩
  obtain ⟨r, _, hmax⟩ := W.powerset.exists_max_image (fun r => (A.bipartiteBelow ok r).card)
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  refine ⟨r, ?_⟩
  let t := (A.bipartiteBelow ok r).card
  have teq : t = (A.filter fun e => U e ⊆ r ∧ Disjoint r (S e \ U e)).card := by
    apply congrArg Finset.card
    ext e; simp [bipartiteBelow, ok]
  rw [← teq]
  have total : A.card * 2^(W.card - w) ≤ 2^W.card * t := by
    simpa [t, nsmul_eq_mul] using card_nsmul_le_card_nsmul ok mass hmax
  have hpow : 2^W.card ≤ 2^(W.card - w) * 2^w := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left (c := 2^(W.card - w)) _ (by positivity)
  rw [Nat.mul_comm _ A.card]
  exact total.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right t hpow)

namespace Net

variable {V E V' E' L : Type*} {G : Net V E} {G' : Net V' E'}

private lemma chain_ends {x z : V} {l : List E} (h : G.Chain x l z) :
    x :: l.map G.dst = l.map G.src ++ [z] := by
  induction l generalizing x with
  | nil => simp [Chain] at h; simp [h]
  | cons e l ih =>
    change G.src e = x ∧ G.Chain (G.dst e) l z at h
    simp only [List.map_cons, List.cons_append, ← h.1, ih h.2]

private lemma chain_inner {x z : V} {l : List E} (h : G.Chain x l z) :
    (l.map G.dst).dropLast = l.tail.map G.src := by
  cases l with
  | nil => rfl
  | cons e l => simpa using congrArg List.dropLast (chain_ends h.2)

/-- Pull a chain through incidence-preserving maps on vertices and darts. -/
theorem map_chain (i : V → V') (u : E → E')
    (hs : ∀ e, G'.src (u e) = i (G.src e)) (ht : ∀ e, G'.dst (u e) = i (G.dst e))
    {x z : V} {l : List E} (h : G.Chain x l z) : G'.Chain (i x) (l.map u) (i z) := by
  induction l generalizing x with
  | nil => exact congrArg i h
  | cons e l ih => exact ⟨(hs _).trans (congrArg i h.1), ht e ▸ ih h.2⟩

namespace SafeReturn
variable {v : V → Finset L} {f block : E → Finset L} {n : ℕ} {e : E}

/-- With at least one ordinary label per state (in particular, every star),
label-disjoint cyclic states are also literally distinct states. If states
are permitted to carry the empty set, this conclusion is not justified. -/
theorem states_nodup (r : G.SafeReturn v f block n e) (hv : ∀ x, (v x).Nonempty) :
    ((e :: r.path.1.1).map G.src).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.pairwise_map.mp r.states).imp
  intro a b hab heq
  obtain ⟨x, hx⟩ := hv (G.src a)
  exact disjoint_left.mp hab hx (heq ▸ hx)

/-- All cleanliness tests only depend on the lists of role-label sets, up to
permutation. In particular multiplicities are preserved, not collapsed to a set. -/
private def ofPerm (r : G.SafeReturn v f block n e)
    {v' : V' → Finset L} {f' block' : E' → Finset L} {e' : E'}
    (p : G'.Walk n (G'.dst e') (G'.src e'))
    (hs : ((e' :: p.1.1).map fun b => v' (G'.src b)).Perm
      ((e :: r.path.1.1).map fun b => v (G.src b)))
    (hf : (p.1.1.map f').Perm (r.path.1.1.map f))
    (hi : (p.1.1.tail.map fun b => v' (G'.src b)).Perm
      (r.path.1.1.tail.map fun b => v (G.src b)))
    (hblock : block' e' ⊆ block e) : G'.SafeReturn v' f' block' n e' := by
  refine ⟨p, (hs.pairwise_iff (fun h => h.symm)).2 r.states,
    (hf.pairwise_iff (fun h => h.symm)).2 r.interiors, ?_, ?_, ?_⟩
  · intro b hb d hd
    obtain ⟨c, hc, he⟩ := List.mem_map.mp (hf.mem_iff.mp (List.mem_map_of_mem hb))
    obtain ⟨a, ha, hh⟩ := List.mem_map.mp (hs.mem_iff.mp (List.mem_map_of_mem hd))
    simpa only [← he, ← hh] using r.separate c hc a ha
  · intro b hb
    obtain ⟨c, hc, he⟩ := List.mem_map.mp (hf.mem_iff.mp (List.mem_map_of_mem hb))
    exact he ▸ (r.unblockFoot c hc).mono_right hblock
  · intro d hd
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (hi.mem_iff.mp (List.mem_map_of_mem hd))
    exact he ▸ (r.unblockState a ha).mono_right hblock

/-- A certificate remains valid in a larger graph: map the actual decorated
word, preserving all label tests. We need only the omitted dart's blocker. -/
def mapAlong (i : V → V') (u : E → E')
    (hs : ∀ a, G'.src (u a) = i (G.src a)) (ht : ∀ a, G'.dst (u a) = i (G.dst a))
    (v' : V' → Finset L) (f' : E' → Finset L)
    (r : G.SafeReturn (v' ∘ i) (f' ∘ u) block n e) :
    G'.SafeReturn v' f' (fun _ => block e) n (u e) := by
  let p : G'.Walk n (G'.dst (u e)) (G'.src (u e)) :=
    ⟨⟨r.path.1.1.map u, by simp [r.path.1.2]⟩,
      by simpa only [hs, ht] using map_chain i u hs ht r.path.2⟩
  apply r.ofPerm p
  · change (((e :: r.path.1.1).map u).map _).Perm _
    simp [List.map_map, Function.comp_def, hs]
  · simp [p, List.map_map]
  · change (((r.path.1.1.map u).tail).map _).Perm _
    simp [← List.map_tail, List.map_map, Function.comp_def, hs]
  · exact Subset.rfl

/-- Reversing a return gives a return based at the other orientation. The
reversal of the STRICT interior state list uses composability, not mere word
reversal. Endpoints remain exempt, even if the blocker contains both of them. -/
def flip (R : G.Reversal) (hf : ∀ b, f (R.flip b) = f b)
    (hb : block (R.flip e) ⊆ block e) (r : G.SafeReturn v f block n e) :
    G.SafeReturn v f block n (R.flip e) := by
  let l := r.path.1.1
  let p : G.Walk n (G.dst (R.flip e)) (G.src (R.flip e)) :=
    ⟨⟨R.word l, by simp [Reversal.word, l, r.path.1.2]⟩,
      by simpa only [R.src_flip, R.dst_flip] using R.chain r.path.2⟩
  have sr : (R.word l).map G.src = (l.map G.dst).reverse := by
    simp [Reversal.word, List.map_map, Function.comp_def, R.src_flip, List.map_reverse]
  have per : (G.dst e :: (l.map G.dst).reverse).Perm (G.src e :: l.map G.src) := by
    apply (List.Perm.cons _ (List.reverse_perm _)).trans
    rw [chain_ends r.path.2]
    exact List.perm_append_comm
  apply r.ofPerm p _ _ _ hb
  · change ((R.flip e :: R.word l).map (v ∘ G.src)).Perm ((e :: l).map (v ∘ G.src))
    simp only [List.map_cons, Function.comp_apply, R.src_flip]
    rw [← List.map_map (g := v) (f := G.src) (l := R.word l), sr]
    simpa only [List.map_cons, List.map_map] using per.map v
  · change ((R.word l).map f).Perm (l.map f)
    simp [Reversal.word, List.map_map, Function.comp_def, hf]
  · change ((R.word l).tail.map (v ∘ G.src)).Perm (l.tail.map (v ∘ G.src))
    rw [← List.map_map (g := v) (f := G.src) (l := (R.word l).tail), List.map_tail, sr,
      List.tail_reverse, chain_inner r.path.2]
    simp [l]


/-- A return depends on a blocker assignment only at its omitted dart. -/
def withBlock {block' : E → Finset L} (r : G.SafeReturn v f block n e)
    (h : block' e ⊆ block e) : G.SafeReturn v f block' n e where
  path := r.path
  states := r.states
  interiors := r.interiors
  separate := r.separate
  unblockFoot a ha := (r.unblockFoot a ha).mono_right h
  unblockState a ha := (r.unblockState a ha).mono_right h

end SafeReturn

/-- Uniform resilience at a *dart*. No finiteness of the ordinary label type
and no compatibility of the adversarial list with the base atom is needed. -/
def RobustAt (G : Net V E) (v : V → Finset L) (f : E → Finset L) (n K : ℕ) (e : E) : Prop :=
  ∀ S : Finset L, S.card ≤ K → Nonempty (G.SafeReturn v f (fun _ => S) n e)

/-- Failure has a bounded inclusion-minimal witness. Every PROPER subset of
this witness already admits a clean exact-length return. -/
theorem exists_min_blocker {v : V → Finset L} {f : E → Finset L} {n K : ℕ} {e : E}
    (h : ¬G.RobustAt v f n K e) :
    ∃ S : Finset L, S.card ≤ K ∧ ¬Nonempty (G.SafeReturn v f (fun _ => S) n e) ∧
      ∀ T ⊂ S, Nonempty (G.SafeReturn v f (fun _ => T) n e) := by
  unfold RobustAt at h
  push Not at h
  obtain ⟨T, hT, ht⟩ := h
  let bad := T.powerset.filter fun A => ¬Nonempty (G.SafeReturn v f (fun _ => A) n e)
  have hTmem : T ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, fun ⟨r⟩ => ht.false r⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image bad card ⟨T, hTmem⟩
  obtain ⟨hst, hn⟩ := mem_filter.mp hS
  have hst' := mem_powerset.mp hst
  refine ⟨S, (card_le_card hst').trans hT, hn, ?_⟩
  intro A hA
  by_contra hno
  exact (hmin A (mem_filter.mpr ⟨mem_powerset.mpr (hA.subset.trans hst'), hno⟩)).not_gt
    (card_lt_card hA)

/-- All obstructing lists within the budget. Reversal preserves this *set*,
so an extensional choice from it does not lose a factor two in the budget. -/
private def forbidden (G : Net V E) (v : V → Finset L) (f : E → Finset L) (n K : ℕ) (e : E) :
    Set (Finset L) := {S | S.card ≤ K ∧ ¬Nonempty (G.SafeReturn v f (fun _ => S) n e)}

private def pickBlock (A : Set (Finset L)) : Finset L := if h : A.Nonempty then h.choose else ∅

/-- One handle per atom, empty on the robust atoms. It need never be enumerated. -/
def blocker (G : Net V E) (v : V → Finset L) (f : E → Finset L) (n K : ℕ) (e : E) : Finset L :=
  pickBlock (G.forbidden v f n K e)

theorem blocker_spec {v : V → Finset L} {f : E → Finset L} {n K : ℕ} {e : E}
    (h : ¬ G.RobustAt v f n K e) :
    (G.blocker v f n K e).card ≤ K ∧ ¬Nonempty (G.SafeReturn v f (G.blocker v f n K) n e) := by
  have hne : (G.forbidden v f n K e).Nonempty := by
    obtain ⟨s, hs, hno, _⟩ := exists_min_blocker h
    exact ⟨s, hs, hno⟩
  have hp : G.blocker v f n K e ∈ G.forbidden v f n K e := by
    simp only [blocker, pickBlock, dif_pos hne]; exact hne.choose_spec
  exact ⟨hp.1, fun ⟨r⟩ => hp.2 ⟨r.withBlock (by rfl)⟩⟩

theorem blocker_flip (R : G.Reversal) (v : V → Finset L) (f : E → Finset L)
    (hf : ∀ e, f (R.flip e) = f e) (n K : ℕ) (e : E) :
    G.blocker v f n K (R.flip e) = G.blocker v f n K e := by
  apply congrArg pickBlock
  ext s
  change _ ∧ ¬Nonempty _ ↔ _ ∧ ¬Nonempty _
  congr! 2
  apply Iff.intro
  · rintro ⟨r⟩
    simpa only [R.inv e] using Nonempty.intro (r.flip R hf (by rfl))
  · rintro ⟨r⟩
    exact ⟨r.flip R hf (by rfl)⟩

/-- On a completely bad undirected subgraph one can assign a single bounded
blocker per UNORIENTED atom. Thus no closed word of the given period is clean
for these tags. This is a logical statement before any trace or density bound. -/
theorem no_clean_on_bad (R : G.Reversal) (k K : ℕ) (hk : 0 < k)
    (v : V → Finset L) (f : E → Finset L) (hf : ∀ e, f (R.flip e) = f e)
    (hlocal : ∀ e, Disjoint (f e) (v (G.src e)))
    (bad : ∀ e, ¬ G.RobustAt v f (period k - 1) K e) :
    ∃ block : E → Finset L, (∀ e, (block e).card ≤ K) ∧
      (∀ e, block (R.flip e) = block e) ∧
      ∀ c : G.Closed (period k), ¬ Clean v f (G.tagged v f block) c := by
  refine ⟨G.blocker v f _ K, fun e => (blocker_spec (bad e)).1,
    blocker_flip R v f hf _ K, ?_⟩
  intro c hc
  exact (blocker_spec (bad (G.dart c 0))).2 ⟨cleanReturn hk hlocal c hc⟩

/-- Keep specified darts, with their original endpoints and decorations. -/
def restrictDarts (G : Net V E) (B : Finset E) : Net V B := ⟨G.src ∘ Subtype.val, G.dst ∘ Subtype.val⟩

/-- The whole *own* decoration, containing no adversarial labels. -/
def ownLabels (G : Net V E) (v : V → Finset L) (f : E → Finset L) (e : E) : Finset L :=
  (v (G.src e) ∪ v (G.dst e)) ∪ f e

/-- Simpler alternative to carrying long lists through a cycle count. A
reversal-closed family `A` of deficient darts has a reversal-closed subfamily
`B` of relative size at least `2^(-(u+K))` with NO ordinary clean cycle of the
given period, even though the tags in the conclusion contain only OWN labels.
No assumption that a witness list is disjoint from its own atom! An undirected
atom represented by two opposite darts has the same retention factor on atoms.
-/
theorem exists_untagged_core (R : G.Reversal) (k K u : ℕ) (hk : 0 < k)
    (v : V → Finset L) (f : E → Finset L) (hf : ∀ e, f (R.flip e) = f e)
    (A : Finset E) (hA : ∀ e, R.flip e ∈ A ↔ e ∈ A)
    (hu : ∀ e ∈ A, (G.ownLabels v f e).card ≤ u)
    (hlocal : ∀ e ∈ A, Disjoint (f e) (v (G.src e)))
    (bad : ∀ e ∈ A, ¬ G.RobustAt v f (period k - 1) K e) :
    ∃ B ⊆ A, A.card ≤ 2^(u+K) * B.card ∧ (∀ e, R.flip e ∈ B ↔ e ∈ B) ∧
      ∀ c : (G.restrictDarts B).Closed (period k),
        ¬Clean v (f ∘ Subtype.val) (G.ownLabels v f ∘ Subtype.val) c := by
  let U := G.ownLabels v f
  let S := G.blocker v f (period k - 1) K
  have us : ∀ e, U (R.flip e) = U e := by
    intro e; simp [U, ownLabels, R.src_flip, R.dst_flip, hf, union_comm (v (G.dst e))]
  have ss e : S (R.flip e) = S e := blocker_flip R v f hf _ _ e
  obtain ⟨red, hr⟩ := exists_blocker_mask A U S (u+K) (fun e he => by
    rw [Nat.add_comm u K]
    exact (card_union_le _ _).trans (Nat.add_le_add (blocker_spec (bad e he)).1 (hu e he)))
  let B := A.filter fun e => U e ⊆ red ∧ Disjoint red (S e \ U e)
  have memB {e} : e ∈ B ↔ e ∈ A ∧ U e ⊆ red ∧ Disjoint red (S e \ U e) := mem_filter
  refine ⟨B, filter_subset .., hr, fun e => by rw [memB, memB, hA, us, ss], ?_⟩
  let C := G.restrictDarts B
  let feet : B → Finset L := f ∘ Subtype.val
  let own : B → Finset L := U ∘ Subtype.val
  have tags : C.tagged v feet own = own := by
    funext e
    change ((v (G.src e.1) ∪ v (G.dst e.1)) ∪ (f e.1 ∪ U e.1)) = U e.1
    simp [U, ownLabels, union_comm, union_left_comm]
  intro c hc
  have hclean : Clean v feet (C.tagged v feet own) c := by rw [tags]; exact hc
  let e := C.dart c 0
  let r := cleanReturn hk (fun a : B => hlocal a.val (memB.mp a.property).1) c hclean
  have hbE := memB.mp e.property
  apply (blocker_spec (bad e.val hbE.1)).2
  have liftLabel {T : Finset L} (hred : T ⊆ red) (hU : Disjoint T (U e.val)) :
      Disjoint T (S e.val) := by
    refine disjoint_left.mpr fun x hx hxS => ?_
    by_cases hu' : x ∈ U e.val
    · exact disjoint_left.mp hU hx hu'
    · exact disjoint_left.mp hbE.2.2 (hred hx) (mem_sdiff.mpr ⟨hxS, hu'⟩)
  have middleRed (b : B) : f b.val ⊆ red :=
    subset_union_right.trans (memB.mp b.property).2.1
  have stateRed (b : B) : v (C.src b) ⊆ red :=
    subset_union_left.trans (subset_union_left.trans (memB.mp b.property).2.1)
  let rr : C.SafeReturn v feet (S ∘ Subtype.val) (period k - 1) e :=
    ⟨r.path, r.states, r.interiors, r.separate,
      fun b hb => liftLabel (middleRed b) (r.unblockFoot b hb),
      fun b hb => liftLabel (stateRed b) (r.unblockState b hb)⟩
  exact ⟨(rr.mapAlong (G' := G) id Subtype.val (fun _ => rfl) (fun _ => rfl) v f).withBlock (by rfl)⟩

end Net

namespace Bip
variable {X Y M X' Y' M' L : Type*} (B : Bip X Y M)

/-- Exact routed length (in *atoms*), with the walk from `left m` to `right m`.
It is `inr m` that must be omitted for a forward return. `K` is a fixed budget,
not a quantifier over all natural numbers on an individual finite graph. -/
abbrev Robust (vx : X → Finset L) (vy : Y → Finset L) (f : M → Finset L) (n K : ℕ) (m : M) :=
  B.net.RobustAt (Sum.elim vx vy) (f ∘ atom) n K (.inr m)

/-- A single *simultaneous* choice of witnesses to deficiency excludes all
SafeReturns in both orientations, for the same original-label list per atom. -/
theorem blockers_of_bad (vx : X → Finset L) (vy : Y → Finset L) (f : M → Finset L)
    (n K : ℕ) (h : ∀ m, ¬ B.Robust vx vy f n K m) :
    ∃ S : M → Finset L, (∀ m, (S m).card ≤ K) ∧
      ∀ e : M ⊕ M, ¬Nonempty (B.net.SafeReturn (Sum.elim vx vy) (f ∘ atom) (S ∘ atom) n e) := by
  choose S hcard hno _ using fun m => Net.exists_min_blocker (h m)
  refine ⟨S, hcard, ?_⟩
  rintro (m | m) ⟨r⟩
  · exact hno m ⟨(r.flip B.rev (fun b => by cases b <;> rfl) (by rfl)).withBlock (by rfl)⟩
  · exact hno m ⟨r.withBlock (by rfl)⟩

/-- Forgetting subtypes of states AND atoms never spoils ordinary disjointness:
all original label sets are pulled back. Useful after degree binning or filtering
out non-realizable first-stage macros. No one-to-one assumption is necessary. -/
theorem robust_map {C : Bip X' Y' M'} (i : X' → X) (j : Y' → Y) (a : M' → M)
    (hi : ∀ m, B.left (a m) = i (C.left m)) (hj : ∀ m, B.right (a m) = j (C.right m))
    (vx : X → Finset L) (vy : Y → Finset L) (f : M → Finset L) {n K : ℕ} {m : M'}
    (h : C.Robust (vx ∘ i) (vy ∘ j) (f ∘ a) n K m) : B.Robust vx vy f n K (a m) := by
  intro S hs
  obtain ⟨p⟩ := h S hs
  let I := Sum.map i j
  let A := Sum.map a a
  have hv : Sum.elim (vx ∘ i) (vy ∘ j) = Sum.elim vx vy ∘ I := by funext x; cases x <;> rfl
  have hf : (f ∘ a) ∘ atom = (f ∘ atom) ∘ A := by funext e; cases e <;> rfl
  rw [hv, hf] at p
  exact ⟨p.mapAlong I A (fun e => by cases e <;> simp [I, A, net, hi, hj])
    (fun e => by cases e <;> simp [I, A, net, hi, hj]) (Sum.elim vx vy) (f ∘ atom)⟩

/-- An edge-wise local tag cap, independent of lists. For example two five-slot
boundary stars and one five-slot footprint give `u = 15`, not the realized wire
length. Only a single copy of `K` will be added for the omitted atom's list. -/
def own (vx : X → Finset L) (vy : Y → Finset L) (f : M → Finset L) (m : M) : Finset L :=
  (vx (B.left m) ∪ vy (B.right m)) ∪ f m

section Density
variable [Fintype X] [Fintype Y] [Fintype M] [DecidableEq X] [DecidableEq Y]

/-- From the cardinal density test, find a *uniformly* robust atom, not just an
atom avoiding one previously specified list. Apply on any selected bad subgraph
after shrinking states or atoms, then use `robust_map`. -/
theorem exists_robust_of_density (k K : ℕ) (hk : 0 < k)
    (vx : X → Finset L) (vy : Y → Finset L) (f : M → Finset L) {DX DY tY tX u : ℕ}
    (hx : ∀ x, (univ.filter fun m => B.left m = x).card ≤ DX)
    (hy : ∀ y, (univ.filter fun m => B.right m = y).card ≤ DY)
    (hY : ∀ y a, (univ.filter fun m => B.right m = y ∧ a ∈ vx (B.left m) ∪ f m).card ≤ tY)
    (hX : ∀ x a, (univ.filter fun m => B.left m = x ∧ a ∈ vy (B.right m) ∪ f m).card ≤ tX)
    (hu : ∀ m, (B.own vx vy f m).card ≤ u)
    (hfL : ∀ m, Disjoint (f m) (vx (B.left m))) (hfR : ∀ m, Disjoint (f m) (vy (B.right m)))
    (hd : (Fintype.card X + Fintype.card Y) *
      (Fintype.card X * Fintype.card Y * cost k (u + K) DX DY tY tX) ^ (k+1) <
      Fintype.card M ^ (2*(k+1))) : ∃ m, B.Robust vx vy f (Net.period k - 1) K m := by
  by_contra! h
  obtain ⟨S, hs, hb⟩ := B.blockers_of_bad vx vy f _ K h
  have hm : Nonempty M := by
    by_contra hh
    have : IsEmpty M := not_nonempty_iff.mp hh
    simp at hd
  have : Nonempty X := hm.map B.left
  have : Nonempty Y := hm.map B.right
  obtain ⟨e, he⟩ := B.exists_return_of_density k hk vx vy f S hx hy hY hX
    (fun m => by rw [← union_assoc]; exact (card_union_le _ _).trans (Nat.add_le_add (hu m) (hs m)))
    hfL hfR hd
  exact hb e he

private theorem subfilter_le (p q : M → Prop) [Fintype (Subtype p)] [DecidablePred q]
    [DecidablePred fun m : Subtype p => q m.1] :
    (univ.filter fun m : Subtype p => q m.1).card ≤ (univ.filter q).card := by
  exact card_le_card_of_injOn Subtype.val
    (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)

/-- Literal exceptional-atom count. Degree and single-label exposure caps are
on the ORIGINAL graph, not conditioned on the chosen bad set. Empty shores and
parallel atoms are allowed; there is no supposition about previous lists. -/
theorem bad_card_pow_le (k K : ℕ) (hk : 0 < k)
    (vx : X → Finset L) (vy : Y → Finset L) (f : M → Finset L) {DX DY tY tX u : ℕ}
    (hx : ∀ x, (univ.filter fun m => B.left m = x).card ≤ DX)
    (hy : ∀ y, (univ.filter fun m => B.right m = y).card ≤ DY)
    (hY : ∀ y a, (univ.filter fun m => B.right m = y ∧ a ∈ vx (B.left m) ∪ f m).card ≤ tY)
    (hX : ∀ x a, (univ.filter fun m => B.left m = x ∧ a ∈ vy (B.right m) ∪ f m).card ≤ tX)
    (hu : ∀ m, (B.own vx vy f m).card ≤ u)
    (hfL : ∀ m, Disjoint (f m) (vx (B.left m))) (hfR : ∀ m, Disjoint (f m) (vy (B.right m))) :
    Nat.card {m // ¬ B.Robust vx vy f (Net.period k - 1) K m} ^ (2*(k+1)) ≤
      (Fintype.card X + Fintype.card Y) *
        (Fintype.card X * Fintype.card Y * cost k (u + K) DX DY tY tX) ^ (k+1) := by
  let P (m : M) := ¬ B.Robust vx vy f (Net.period k - 1) K m
  let C : Bip X Y (Subtype P) := ⟨B.left ∘ Subtype.val, B.right ∘ Subtype.val⟩
  let _ : Fintype (Subtype P) := Fintype.ofFinite _
  by_contra! hd
  suffices H : ∃ m, C.Robust vx vy (f ∘ Subtype.val) (Net.period k - 1) K m by
    obtain ⟨m, hm⟩ := H
    exact m.2 (B.robust_map (C := C) id id Subtype.val (fun _ => rfl) (fun _ => rfl) vx vy f hm)
  apply C.exists_robust_of_density k K hk vx vy (f ∘ Subtype.val)
    (DX := DX) (DY := DY) (tY := tY) (tX := tX) (u := u)
  · intro x
    exact (subfilter_le P (fun m => B.left m = x)).trans (hx x)
  · intro y
    exact (subfilter_le P (fun m => B.right m = y)).trans (hy y)
  · intro y a
    exact (subfilter_le P (fun m => B.right m = y ∧ a ∈ vx (B.left m) ∪ f m)).trans (hY y a)
  · intro x a
    exact (subfilter_le P (fun m => B.left m = x ∧ a ∈ vy (B.right m) ∪ f m)).trans (hX x a)
  · exact fun m => hu m.1
  · exact fun m => hfL m.1
  · exact fun m => hfR m.1
  · rw [← Nat.card_eq_fintype_card (α := Subtype P)]
    exact hd

end Density
end Bip
end Erdos713.WireConflict
