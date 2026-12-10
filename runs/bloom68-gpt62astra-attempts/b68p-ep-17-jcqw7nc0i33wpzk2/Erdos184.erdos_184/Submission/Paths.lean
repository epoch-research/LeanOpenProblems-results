import Submission.PathsRuns
import Submission.PathsTurns

/-!
# The path tool

Split each vertex into a lower and an upper port, lifting `x < y` as one edge
from the lower port of `x` to the upper port of `y`. Order lower ports backwards
and upper ports forwards. An ascending two-step passage now strictly enlarges
the interval of the preceding edge, even after projecting to the original
vertices. The terminal runs of these passages give an exact edge partition.

`EG184.path_partition` needs no paid edges: it gives at most `2 * S.card` paths,
with at most two first and four last endpoints at any vertex. `EG184.path_tool`
exports the bounds in §1 of the packet argument with the requested `E0` witness.
-/

namespace EG184
namespace Paths
open SimpleGraph OrderDual

noncomputable section

private abbrev Port (S : Finset ℕ) := (↥S)ᵒᵈ ⊕ₗ ↥S

private abbrev low {S : Finset ℕ} (x : S) : Port S := .inlₗ (toDual x)
private abbrev high {S : Finset ℕ} (x : S) : Port S := .inrₗ x

private def site {S : Finset ℕ} : Port S → S
  | .inlₗ u => ofDual u
  | .inrₗ v => v

private def val {S : Finset ℕ} (u : Port S) : ℕ := (site u).val

private def side {S : Finset ℕ} : Port S → Bool
  | .inlₗ _ => false
  | .inrₗ _ => true

private theorem port_ext {S : Finset ℕ} {a b : Port S}
    (h : val a = val b) (k : side a = side b) : a = b := by
  cases a using Sum.rec <;> cases b using Sum.rec
  · exact congrArg Sum.inl (Subtype.ext h)
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subtype.ext h)

private def splitAdj (S : Finset ℕ) (F : Finset Edge) : Port S → Port S → Prop
  | .inlₗ u, .inrₗ v | .inrₗ v, .inlₗ u =>
    (ofDual u).val < v.val ∧ ed (ofDual u).val v.val ∈ F
  | _, _ => False

private def splitGraph (S : Finset ℕ) (F : Finset Edge) : SimpleGraph (Port S) where
  Adj := splitAdj S F
  symm := ⟨by intro a b h; cases a using Sum.rec <;> cases b using Sum.rec <;> exact h⟩
  loopless := ⟨by intro a; cases a using Sum.rec <;> exact id⟩

variable {S : Finset ℕ} {F : Finset Edge}

private theorem proj_ne {a b : Port S} (h : (splitGraph S F).Adj a b) : val a ≠ val b := by
  cases a using Sum.rec <;> cases b using Sum.rec
  all_goals first | exact h.elim | exact ne_of_lt h.1 | exact ne_of_gt h.1

private theorem proj_expand {a b c : Port S}
    (h : (splitGraph S F).Adj a b) (k : (splitGraph S F).Adj b c) (hup : a < c) :
    (val b < val a ∧ val a < val c) ∨ (val c < val a ∧ val a < val b) := by
  cases a using Sum.rec <;> cases b using Sum.rec <;> cases c using Sum.rec
  all_goals first | exact h.elim | exact k.elim |
    exact Or.inl ⟨h.1, (Sum.Lex.inr_lt_inr_iff (α := (↥S)ᵒᵈ) (β := ↥S)).mp hup⟩ |
    exact Or.inr ⟨(Sum.Lex.inl_lt_inl_iff (α := (↥S)ᵒᵈ) (β := ↥S)).mp hup, h.1⟩

private abbrev Edges (S : Finset ℕ) (F : Finset Edge) := (splitGraph S F).edgeSet

private theorem split_edge (e : Edges S F) : ∃ x y : S,
    x.val < y.val ∧ ed x.val y.val ∈ F ∧ e.val = s(low x, high y) := by
  rcases e with ⟨e,h⟩
  induction e using Sym2.ind with
  | _ u v =>
    cases u using Sum.rec <;> cases v using Sum.rec
    all_goals first | exact h.elim | exact ⟨_, _, h.1, h.2, rfl⟩ |
      exact ⟨_, _, h.1, h.2, Sym2.eq_swap⟩

open scoped Classical in
private theorem sum_split (hf : Valid S F) :
    (∑ a : Edges S F, ({a.val.map val} : Multiset Edge)) = F.val := by
  rw [← Finset.sum_multiset_singleton F]
  apply Finset.sum_bij (fun a _ => a.val.map val)
  · intro a _
    obtain ⟨x,y,_,hm,he⟩ := split_edge a
    rw [he]; exact hm
  · intro a _ b _ h
    obtain ⟨x,y,hxy,_,ha⟩ := split_edge a
    obtain ⟨z,w,hzw,_,hb⟩ := split_edge b
    rw [ha, hb] at h
    change s(x.val, y.val) = s(z.val, w.val) at h
    rcases Sym2.eq_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [show x = z from Subtype.ext hx, show y = w from Subtype.ext hy] at ha
      exact Subtype.ext (ha.trans hb.symm)
    · omega
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hx := (hf _ he).2 x (Sym2.mem_mk_left ..)
      have hy := (hf _ he).2 y (Sym2.mem_mk_right ..)
      have hn := Sym2.mk_isDiag_iff.not.mp (hf _ he).1
      rcases lt_or_gt_of_ne hn with h | h
      · let a : Edges S F := ⟨s(low ⟨x,hx⟩,high ⟨y,hy⟩), h, he⟩
        exact ⟨a, Finset.mem_univ _, rfl⟩
      · have he' : ed y x ∈ F := by change s(y,x) ∈ F; rwa [Sym2.eq_swap]
        let a : Edges S F := ⟨s(low ⟨y,hy⟩,high ⟨x,hx⟩), h, he'⟩
        exact ⟨a, Finset.mem_univ _, Sym2.eq_swap⟩
  · intro a _; rfl

private abbrev Turns (S : Finset ℕ) (F : Finset Edge) := Ascending (Port S) (splitGraph S F)

private def routing (A : Turns S F) : Routing (Edges S F) where
  src e := val (A.dir e).fst
  dst e := val (A.dir e).snd
  distinct e := proj_ne (A.dir e).adj
  step := A.step
  next_unique := A.next_unique
  prev_unique := A.prev_unique
  link h := congrArg val (A.link h)
  expands {a b} h := proj_expand (A.dir a).adj (A.link h ▸ (A.dir b).adj) (A.asc h)

open scoped Classical in
private theorem stop_inj (A : Turns S F) :
    Set.InjOn (fun e => (A.dir e).snd) ((routing A).stops : Set (Edges S F)) :=
  A.stop_inj.mono fun _ he => (Finset.mem_filter.mp he).2

open scoped Classical in
private theorem start_inj (A : Turns S F) :
    Set.InjOn (fun e => ((A.dir e).fst, A.bit e)) ((routing A).starts : Set (Edges S F)) :=
  A.start_inj.mono fun _ he => (Finset.mem_filter.mp he).2

open scoped Classical in
private theorem length_bound (A : Turns S F) : (routing A).paths.length ≤ 2 * S.card := by
  rw [Routing.length_paths]
  have hb := Finset.card_le_card_of_injOn _ (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) (stop_inj A)
  simpa [Port, Fintype.card_lex, two_mul] using hb

open scoped Classical in
private theorem head_bound (A : Turns S F) (v : ℕ) :
    (routing A).paths.countP (fun l => l.head? == some v) ≤ 2 := by
  rw [Routing.count_head]
  let s := (routing A).stops.filter (fun a => (routing A).dst a = v)
  have hi : Set.InjOn (fun e => side (A.dir e).snd) (s : Set (Edges S F)) := by
    intro a ha b hb h
    obtain ⟨ha, hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hvb⟩ := Finset.mem_filter.mp hb
    exact stop_inj A ha hb (port_ext (hva.trans hvb.symm) h)
  simpa using Finset.card_le_card_of_injOn _ (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hi

open scoped Classical in
private theorem last_bound (A : Turns S F) (v : ℕ) :
    (routing A).paths.countP (fun l => l.getLast? == some v) ≤ 4 := by
  rw [Routing.count_last]
  let s := (routing A).starts.filter (fun a => (routing A).src a = v)
  have hi : Set.InjOn (fun e => (side (A.dir e).fst, A.bit e)) (s : Set (Edges S F)) := by
    intro a ha b hb h
    obtain ⟨ha, hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hvb⟩ := Finset.mem_filter.mp hb
    exact start_inj A ha hb (Prod.ext (port_ext (hva.trans hvb.symm) (congrArg Prod.fst h))
      (congrArg (fun p : Bool × Bool => p.2) h))
  simpa using Finset.card_le_card_of_injOn _ (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hi

end
end Paths

open Paths in
/-- Exact edge partition with no forest payment, including empty graphs. Lists
are ordered from the last edge of an expanding run back to its first edge. -/
theorem path_partition {S : Finset ℕ} {F : Finset Edge} (hf : Valid S F) :
    ∃ P : List (List ℕ), P.length ≤ 2 * S.card ∧
      (∀ l ∈ P, l.Nodup ∧ 2 ≤ l.length ∧ ∀ x ∈ l, x ∈ S) ∧
      (P.map (fun l => (↑(pathEdges l) : Multiset Edge))).sum = F.val ∧
      ∀ v : ℕ, P.countP (fun l => l.head? == some v) ≤ 2 ∧
        P.countP (fun l => l.getLast? == some v) ≤ 4 := by
  classical
  obtain ⟨A⟩ := Ascending.exists_system (splitGraph S F)
  let T := routing A
  refine ⟨T.paths, length_bound A, T.paths_good (fun a => ⟨(site _).prop, (site _).prop⟩), ?_,
    fun v => ⟨head_bound A v, last_bound A v⟩⟩
  rw [T.sum_pathEdges, ← sum_split hf]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun e => ({e.map val} : Multiset Edge)) (A.edge_dir a)

/-- Path tool in the single-edges-plus-paths interface of §1. The edge sum is
an equality of multisets, and endpoints are counted with multiplicity. -/
theorem path_tool {S : Finset ℕ} {F : Finset Edge} (hf : Valid S F) :
    ∃ (E0 : Finset Edge) (P : List (List ℕ)), E0 ⊆ F ∧ E0.card ≤ S.card ∧
      P.length ≤ 3 * S.card ∧ (∀ l ∈ P, l.Nodup ∧ 2 ≤ l.length ∧ ∀ x ∈ l, x ∈ S) ∧
      (P.map (fun l => (↑(pathEdges l) : Multiset Edge))).sum + E0.val = F.val ∧
      ∀ v : ℕ, P.countP (fun l => l.head? == some v) + P.countP (fun l => l.getLast? == some v) ≤ 6 := by
  obtain ⟨P, hlen, good, edges, ends⟩ := path_partition hf
  exact ⟨∅, P, Finset.empty_subset _, by simp, by omega, good, by simpa using edges,
    fun v => (Nat.add_le_add (ends v).1 (ends v).2 : _ ≤ 2 + 4)⟩

end EG184
