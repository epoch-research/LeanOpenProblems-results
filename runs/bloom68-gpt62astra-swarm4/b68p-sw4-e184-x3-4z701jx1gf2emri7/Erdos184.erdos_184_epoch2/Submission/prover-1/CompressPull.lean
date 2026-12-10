import Submission.CompressDefs
import Submission.CompressPullDegree
import Submission.CompressPullPack

/-!
# Pullback across compression (§6)

`pullPacking` replaces compressed edges by their original representatives and
inserts marked links at mismatched endpoints. It needs no finite ambient type,
no default vertex, and no global injectivity of the contraction. It only uses the
common-owner property, not uniqueness of owners. `PulledPacking.split_perm`
separates the resulting tokens for scheduling. After substitution and splitting,
`packingOfCircuits` converts an all-real partition back to a `Packing`.
-/

namespace Erdos184.Local
open Finset
variable {V I : Type*} [DecidableEq V]

/-- Certificate before any routes are substituted. The inherited `src_charge`
and `dst_charge` are multiset inequalities on individual endpoint occurrences. -/
structure PulledPacking (E : Edges V) (S : Finset V) (W : I → Finset V) (f : V → V)
    (p : Packing (E.image (Sym2.map f))) extends Pull.LiftedCycles E W f p.cycles where
  singles : Edges V
  singles_image : singles.image (Sym2.map f) = p.singles
  count_singles : singles.card = p.singles.card
  eq_edges : ((realTokens circuits.flatten).map Arc.edge : Multiset _) + singles.val = E.val
  real_noncollapsed : ∀ a ∈ realTokens circuits.flatten, f a.src ≠ f a.dst
  endpoints_le : ∀ v, ((linkTokens circuits.flatten).map Arc.src).count v +
    ((linkTokens circuits.flatten).map Arc.dst).count v ≤ (neighbors E S v).card

/-- Pull a packing of `E.image (Sym2.map f)` back to the original vertex type.
The edge set of the singleton parts is obtained by filtering `E` itself. -/
noncomputable def pullPacking {E : Edges V} {S : Finset V} {W : I → Finset V} {f : V → V}
    (loop : Loopless E) (supp : Supported E S) (inj : Set.InjOn (Sym2.map f) E)
    (noLoop : ∀ x y, s(x,y) ∈ E → f x ≠ f y) (owner : CommonOwner S W f)
    (p : Packing (E.image (Sym2.map f))) : PulledPacking E S W f p := by
  classical
  let q := Pull.liftCycles supp owner p
  have part := Pull.pullSingles_spec inj p q
  have eq := part.2.2
  refine { toLiftedCycles := q, singles := Pull.pullSingles E f p.singles,
           singles_image := part.1, count_singles := part.2.1, eq_edges := eq,
           real_noncollapsed := fun a h => noLoop _ _ (q.real_mem a h), endpoints_le := ?_ }
  intro v
  have hs := Multiset.le_iff_count.mp q.src_charge v
  have hd := Multiset.le_iff_count.mp q.dst_charge v
  simp only [Multiset.coe_count] at hs hd
  have h := Pull.real_incidence_le loop supp _ (eq ▸ Multiset.le_add_right _ _) v
  omega

namespace PulledPacking
variable {E : Edges V} {S : Finset V} {W : I → Finset V} {f : V → V}
variable {p : Packing (E.image (Sym2.map f))} (q : PulledPacking E S W f p)

abbrev links := linkTokens q.circuits.flatten
abbrev real := realTokens q.circuits.flatten

/-- The inputs for a scheduler that permutes tokens, preserving multiplicities. -/
theorem split_perm : q.circuits.flatten.Perm (q.links ++ q.real) := by
  simpa [links,real,linkTokens,realTokens,Option.not_isSome] using
    (List.filter_append_perm (fun a : Arc V I => a.mark.isSome) q.circuits.flatten).symm

theorem real_mark {a : Arc V I} (h : a ∈ q.real) : a.mark = none :=
  Option.isNone_iff_eq_none.mp (List.mem_filter.mp h).2

/-- Read the owning bank off the given mark (the existence of a `some` mark is
already included in the inherited `q.owned`). -/
theorem virtual_valid {a : Arc V I} (h : a ∈ q.links) {i : I} (hi : a.mark = some i) :
    a.src ≠ a.dst ∧ a.src ∈ W i ∧ a.dst ∈ W i ∧ f a.src = f a.dst := by
  obtain ⟨j,hj,good⟩ := q.owned a h
  exact Option.some.inj (hj.symm.trans hi) ▸ good

theorem real_length_add : q.real.length + q.singles.card = E.card := by
  simpa only [real, Multiset.card_add, Multiset.coe_card, List.length_map, ← Finset.card_def] using
    congrArg Multiset.card q.eq_edges

theorem real_length_le : q.real.length ≤ E.card := by have := q.real_length_add; omega

theorem links_le_real : q.links.length ≤ q.real.length := by
  simpa [links,real] using Multiset.card_le_card q.src_charge

theorem links_le : q.links.length ≤ E.card := q.links_le_real.trans q.real_length_le

theorem singles_subset : q.singles ⊆ E := fun _ h =>
  Multiset.mem_of_le (q.eq_edges ▸ Multiset.le_add_left _ _) h

theorem real_edges_nodup : (q.real.map Arc.edge).Nodup :=
  Multiset.coe_nodup.mp (Multiset.nodup_of_le (q.eq_edges ▸ Multiset.le_add_right _ _) E.nodup)

/-- Endpoint budget persists on any subfamily of the original requests, even if
it has been reordered. In particular this applies to each bank separately. -/
theorem subrequests_le {l : List (Arc V I)} (h : l.Subperm q.links) (v : V) :
    (l.map Arc.src).count v + (l.map Arc.dst).count v ≤ (neighbors E S v).card := by
  have cnt (t : Arc V I → V) : (l.map t).count v ≤ (q.links.map t).count v := by
    simpa only [Multiset.map_coe, Multiset.coe_count] using
      Multiset.count_le_of_le v (Multiset.map_le_map (f := t) (Multiset.coe_le.mpr h))
  exact (add_le_add (cnt Arc.src) (cnt Arc.dst)).trans (q.endpoints_le v)

/-- The number tagged `some i` is bounded by the mass of the degrees on `W i`.
In particular take `D = T^2` (or a different owner cutoff). -/
theorem bank_count [DecidableEq I] (i : I) {D : ℕ} (good : ∀ v ∈ W i, (neighbors E S v).card ≤ D) :
    (q.links.filter (fun a => a.mark == some i)).length ≤ (W i).card * D := by
  classical
  let l := q.links.filter (fun a => a.mark == some i)
  have sub : l.Sublist q.links := List.filter_sublist
  have inside (v : V) (hv : v ∈ (l.map Arc.src : Multiset V)) : v ∈ W i := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hv)
    obtain ⟨h,hi⟩ := List.mem_filter.mp ha
    exact (q.virtual_valid h (beq_iff_eq.mp hi)).2.1
  calc
    l.length = ∑ v ∈ W i, (l.map Arc.src).count v := by
      simpa using (Multiset.sum_count_eq_card inside).symm
    _ ≤ ∑ _v ∈ W i, D := by
      apply sum_le_sum
      intro v hv
      have h := q.subrequests_le sub.subperm v
      have g := good v hv
      omega
    _ = _ := by simp

end PulledPacking
end Erdos184.Local
