import Submission.Basic
import Submission.LiftExact
import Submission.LiftCollisions
import Submission.SparsePeel

/-! # Dense-step contraction and lift (§3)

`Setup` takes disjoint private buckets together with their universal routers
on a safe original edge pool, and the *original* inside boundary-degree bound.
`Setup.reduce_pairs` consumes collision tests on pairs of neighbors of outsiders;
`Setup.reduce_edges` instead accepts an unordered edge-pair certificate.
The resulting `Reduction` is fixed **before** the partition of the quotient is
supplied. `lift_exact` lifts that very partition. `Reduction.convert` finishes
with collision singles and a supplied partition of the unpaid parent graph.

Only the final cost addition uses `SparsePeel` (its existing `Parts` operations).
The indexed, exact, and one-bucket lifts depend only on `Submission.Basic`.
-/
namespace EG.Lift
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- Edges eligible for projection. -/
abbrev exterior (E : Edges V) (C Y : Finset V) := E \ held E C Y

/-- Simple quotient with all parallel images identified, on `S.image (collapse B)`. -/
def quotient (E : Edges V) (C Y : Finset V) (B : Finset (Finset V)) :=
  project (collapse B) (exterior E C Y)

/-- The deterministic hypotheses common to both collision certificate forms. -/
structure Setup (E : Edges V) (S C Y : Finset V) (B : Finset (Finset V)) (pool : Edges V) (D : ℕ) : Prop where
  onGraph : On E S
  parent_sub : C ⊆ S
  pool_sub : pool ⊆ E
  disj : (B : Set (Finset V)).PairwiseDisjoint id
  nonempty : ∀ Q ∈ B, Q.Nonempty
  inside : ∀ Q ∈ B, Q ⊆ C
  router : ∀ Q ∈ B, Router pool Q D
  degree : ∀ x ∈ B.biUnion id, (nb E (S \ (C ∪ Y)) x).card ≤ D

/-- A smaller-graph reduction with a *partition-independent* choice of retained
originals. `lift_exact` takes the actual finset of input pieces. -/
structure Reduction (E : Edges V) (S C Y : Finset V) (B : Finset (Finset V)) (pool : Edges V) (cost : ℕ) where
  keep : Edges V
  keep_sub : keep ⊆ exterior E C Y
  image_eq : project (collapse B) keep = quotient E C Y B
  injective : Set.InjOn (Sym2.map (collapse B)) keep
  dropped : (exterior E C Y \ keep).card ≤ cost
  onGraph : On (quotient E C Y B) (S.image (collapse B))
  order : (S.image (collapse B)).card = S.card - (B.biUnion id).card + B.card
  lift_exact : ∀ old : Finset (Edges V), (∀ P ∈ old, Good P) → (old : Set (Edges V)).PairwiseDisjoint id →
    old.biUnion id = quotient E C Y B → ∃ U, Borrowed pool B U ∧ U ⊆ held E C Y ∧
      ∃ new, ExactLift (collapse B) keep U old new

variable {S C Y : Finset V} {E pool U : Edges V} {B : Finset (Finset V)} {D cost : ℕ}

theorem Borrowed.sub_held (hu : Borrowed pool B U) (hp : pool ⊆ E) (sub : ∀ Q ∈ B, Q ⊆ C) :
    U ⊆ held E C Y := by
  intro e he; obtain ⟨hm,Q,hQ,h⟩ := hu e he; exact internal_held (hp hm) (h.mono (sub _ hQ))

/-- A reserved subgraph or spoke set is still present in the unpaid graph. -/
theorem Borrowed.unpaid_reserved (hu : Borrowed pool B U) {H : Edges V} (hh : H ⊆ held E C Y)
    (hd : Disjoint H pool) : H ⊆ held E C Y \ U := fun e he =>
  mem_sdiff.mpr ⟨hh he,fun h => disjoint_left.mp hd he (hu e h).1⟩

/-- Every original listed crossing edge survives, even without an explicit
spoke reservation: borrowed edges have both ends in a single bucket. -/
theorem Borrowed.unpaid_crossing (hu : Borrowed pool B U) (sub : ∀ Q ∈ B, Q ⊆ C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ Y) (nout : y ∉ C) (he : s(y,x) ∈ E) : s(y,x) ∈ held E C Y \ U := by
  refine mem_sdiff.mpr ⟨mem_held.mpr ⟨he,⟨x,Sym2.mem_mk_right ..,hx⟩,
    internal_mk.mpr ⟨mem_union_right _ hy,mem_union_left _ hx⟩⟩,?_⟩
  intro h; obtain ⟨_,Q,hQ,hin⟩ := hu _ h; exact nout (sub _ hQ (internal_mk.mp hin).1)

theorem unpaid_on (hon : On E S) : On (held E C Y \ U) (C ∪ Y) := by
  intro x y he; obtain ⟨hE,_,hin⟩ := mem_held.mp (mem_sdiff.mp he).1
  exact ⟨(internal_mk.mp hin).1,(internal_mk.mp hin).2,(hon _ _ hE).2.2⟩

/-- Use directly if the retained originals and collision bill are already known. -/
def Setup.ofRetained (s : Setup E S C Y B pool D) (keep : Edges V) (hs : keep ⊆ exterior E C Y)
    (him : project (collapse B) keep = quotient E C Y B) (hinj : Set.InjOn (Sym2.map (collapse B)) keep)
    (hcost : (exterior E C Y \ keep).card ≤ cost) : Reduction E S C Y B pool cost where
  keep := keep
  keep_sub := hs
  image_eq := him
  injective := hinj
  dropped := hcost
  onGraph := on_project (fun x y h => s.onGraph x y (mem_sdiff.mp h).1)
    (fun _ he => complement_no_inner he) s.inside
  order := order_eq S B s.disj (fun Q hQ => (s.inside Q hQ).trans s.parent_sub) s.nonempty
  lift_exact old good disj cover := by
    have bound (Q) (hQ : Q ∈ B) (x) (hx : x ∈ Q) : (incident keep x).card ≤ D :=
      (incident_bound s.onGraph hs (s.inside Q hQ hx)).trans (s.degree _ (mem_biUnion.mpr ⟨Q,hQ,hx⟩))
    obtain ⟨U,hU,new,hnew⟩ := lift_finset B old s.disj s.nonempty s.inside s.router
      (fun _ he => complement_no_inner (hs he)) hinj bound good disj (cover.trans him.symm)
    exact ⟨U,hU,hU.sub_held s.pool_sub s.inside,new,hnew⟩

/-- Supplied unordered collision-pair certificate on **original edges**. -/
theorem Setup.reduce_edges (s : Setup E S C Y B pool D) (bad : Finset (Sym2 (Sym2 V)))
    (hits : ∀ e ∈ exterior E C Y, ∀ d ∈ exterior E C Y, e ≠ d →
      Sym2.map (collapse B) e = Sym2.map (collapse B) d → s(e,d) ∈ bad) :
    Nonempty (Reduction E S C Y B pool bad.card) := by
  obtain ⟨keep,hs,him,hinj,hcost⟩ := select_retained _ _ bad hits
  exact ⟨s.ofRetained keep hs him hinj hcost⟩

/-- Supplied collision tests on **outside vertices and unordered pairs of their
bucket neighbors**. Only equal-bucket pairs actually having both edges must be counted. -/
theorem Setup.reduce_pairs (s : Setup E S C Y B pool D) (bad : Finset (V × Sym2 V))
    (hits : ∀ y ∈ S \ (C ∪ Y), ∀ Q ∈ B, ∀ x ∈ Q, ∀ z ∈ Q, x ≠ z → s(y,x) ∈ E → s(y,z) ∈ E → (y,s(x,z)) ∈ bad) :
    Nonempty (Reduction E S C Y B pool bad.card) := by
  obtain ⟨keep,hs,him,hinj,hcost⟩ := select_retained (exterior E C Y) (Sym2.map (collapse B))
    (bad.image edgePair) (fun _ he _ hd => collision_certificate s.onGraph s.disj s.inside bad hits he hd)
  exact ⟨s.ofRetained keep hs him hinj (hcost.trans card_image_le)⟩

/-- No edge with both ends outside the buckets can be a discarded parallel
copy. In particular the entire graph outside `C` is retained unchanged. -/
theorem Reduction.keeps_untouched (r : Reduction E S C Y B pool cost) (s : Setup E S C Y B pool D)
    {e : Sym2 V} (he : e ∈ exterior E C Y) (miss : ∀ x ∈ e, x ∉ B.biUnion id) : e ∈ r.keep := by
  have hm : Sym2.map (collapse B) e ∈ project (collapse B) r.keep := r.image_eq ▸ mem_image_of_mem _ he
  obtain ⟨d,hd,eq⟩ := mem_image.mp hm
  by_contra h
  have ne : e ≠ d := fun heq => h (heq ▸ hd)
  obtain ⟨y,_,Q,hQ,x,hx,z,_,_,heq,_⟩ := collision_of_parallel s.onGraph s.disj s.inside he ne eq.symm
  exact miss x (heq ▸ Sym2.mem_mk_right ..) (mem_biUnion.mpr ⟨Q,hQ,hx⟩)

/-- The numerical form (4) follows directly from union mass and bucket count. -/
theorem Setup.order_saving (s : Setup E S C Y B pool D) {η : ℝ}
    (few : 2 * B.card ≤ (B.biUnion id).card) (mass : η * C.card ≤ ((B.biUnion id).card : ℝ)) :
    ((S.image (collapse B)).card : ℝ) ≤ S.card - η * C.card / 2 := by
  have hs (Q) (hQ : Q ∈ B) := (s.inside Q hQ).trans s.parent_sub
  have hu : (B.biUnion id).card ≤ S.card := card_le_card (biUnion_subset.mpr hs)
  rw [order_eq S B s.disj hs s.nonempty,Nat.cast_add,Nat.cast_sub hu]
  have hf : 2 * (B.card : ℝ) ≤ (B.biUnion id).card := by exact_mod_cast few
  linarith

/-- `Parts` interface; the same budget works, even before paying the parent. -/
theorem Reduction.lift_parts (r : Reduction E S C Y B pool cost) {k : ℝ} (p : Parts (quotient E C Y B) k) :
    ∃ U, Borrowed pool B U ∧ U ⊆ held E C Y ∧ Parts (r.keep ∪ U) k := by
  obtain ⟨old,good,disj,cover,hk⟩ := p
  obtain ⟨U,hU,hs,new,h⟩ := r.lift_exact old good disj cover
  exact ⟨U,hU,hs,new,h.good,h.disj,h.cover,by simpa only [h.count] using hk⟩

/-- Exact bookkeeping with the *actual* collision bill. The only unpaid
edges before this last call are `held E C Y \ U` and the collision singles. -/
theorem Reduction.finish (r : Reduction E S C Y B pool cost) (hU : U ⊆ held E C Y) {k t : ℝ}
    (lifted : Parts (r.keep ∪ U) k) (rest : Parts (held E C Y \ U) t) :
    Parts E (k + (exterior E C Y \ r.keep).card + t) := by
  let H := held E C Y
  let A := E \ H
  let X := A \ r.keep
  have ds : Disjoint (r.keep ∪ U) X := disjoint_union_left.mpr ⟨disjoint_sdiff,
    disjoint_sdiff.mono hU (sdiff_subset : X ⊆ A)⟩
  have parts := Sparse.combine ds lifted (Sparse.singles X)
  have eqn : (r.keep ∪ U) ∪ X = A ∪ U := by rw [union_right_comm,union_sdiff_of_subset r.keep_sub]
  rw [eqn] at parts
  have dt : Disjoint (A ∪ U) (H \ U) := disjoint_union_left.mpr ⟨sdiff_disjoint.mono_right sdiff_subset,disjoint_sdiff⟩
  have full := Sparse.combine dt parts rest
  rwa [union_assoc,union_sdiff_of_subset hU,sdiff_union_of_subset (held_sub : H ⊆ E)] at full

/-- **Any** partition of the fixed simple quotient lifts with only the cost
of the supplied unpaid-graph partition and at most `cost` collision singles. -/
theorem Reduction.convert (r : Reduction E S C Y B pool cost) {k t : ℝ} (p : Parts (quotient E C Y B) k)
    (close : ∀ U, Borrowed pool B U → U ⊆ held E C Y → Parts (held E C Y \ U) t) :
    Parts E (k + cost + t) := by
  obtain ⟨U,hU,hs,lifted⟩ := r.lift_parts p
  exact Sparse.relax (r.finish hs lifted (close U hU hs))
    (add_le_add_left (add_le_add_right (by exact_mod_cast r.dropped) k) t)

end
end EG.Lift
