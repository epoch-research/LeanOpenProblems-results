import Submission.Graph

/-!
# Endpoint exchange for simple paths

With `ux` missing, an endpoint at `x` can be moved to `u` while inserting `ux`,
provided each current neighbor of `u` has an endpoint. This is the no-passing-neighbor
case of Fan's addibility criterion; here it is proved by truncation.

Orient a blocked path as `x ... y | u ... z` and put its left segment aside.
The smaller family still has an end at `y`: it lost an end only at `x`, and
`ux` was missing whereas `uy` was present. Recursively insert `uy`, moving an
end from `y` to `u`. The right segment still has an end at `u` and no new
vertices, so graft the reversed left segment to it using `xu`. This restores
the left segment's internal edges and gives the desired net end transfer.

Singleton vertex lists are allowed as temporary paths; they have two endpoint
occurrences and no edges.
-/

namespace EG.PathsCover

/-- One occurrence at `a`. -/
def hit {α : Type*} [DecidableEq α] (a t : α) : ℕ := if t = a then 1 else 0

@[simp] theorem hit_self {α : Type*} [DecidableEq α] (a : α) : hit a a = 1 := by simp [hit]

theorem hit_zero {α : Type*} [DecidableEq α] {a t : α} (h : t ≠ a) : hit a t = 0 := if_neg h

/-- The un-deduplicated edge list underlying `pathE`. -/
def links : List ℕ → List (Sym2 ℕ)
  | [] => []
  | a :: l => steps a l

@[simp] theorem links_finset (l : List ℕ) : (links l).toFinset = pathE l := by cases l <;> rfl

@[simp] theorem links_two_cons (a b : ℕ) (l : List ℕ) :
    links (a :: b :: l) = s(a,b) :: links (b :: l) := rfl

theorem links_append {l r : List ℕ} (hl : l ≠ []) (hr : r ≠ []) :
    links (l ++ r) = links l ++ s(l.getLast hl, r.head hr) :: links r := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => cases r with | nil => contradiction | cons b r => rfl
    | cons b l =>
      simpa only [List.cons_append, links_two_cons, List.getLast_cons_cons] using
        congrArg (List.cons s(a,b)) (ih (by simp))

@[simp] theorem count_links_rev (l : List ℕ) (e : Sym2 ℕ) :
    (links l.reverse).count e = (links l).count e := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.reverse_cons, links_append (by simp) (by simp)]
      rw [List.count_append, ih, links_two_cons, List.getLast_reverse]
      change _ + (s(b,a) :: []).count e = (s(a,b) :: _).count e
      rw [show s(b,a) = s(a,b) from Sym2.eq_swap]
      simp [List.count_cons]

/-- A nonempty simple vertex list. -/
structure Strand where
  vs : List ℕ
  ne : vs ≠ []
  nd : vs.Nodup

namespace Strand

@[ext] theorem ext {a b : Strand} (h : a.vs = b.vs) : a = b := by cases a; cases b; congr

def first (p : Strand) := p.vs.head p.ne
def last (p : Strand) := p.vs.getLast p.ne
def ends (p : Strand) (v : ℕ) := hit p.first v + hit p.last v
def uses (p : Strand) (e : Sym2 ℕ) := (links p.vs).count e

def rev (p : Strand) : Strand := ⟨p.vs.reverse, by simp [p.ne], by simp [p.nd]⟩

@[simp] theorem ends_rev (p : Strand) (v : ℕ) : p.rev.ends v = p.ends v := by
  simp [ends, rev, first, last, add_comm]

@[simp] theorem uses_rev (p : Strand) (e : Sym2 ℕ) : p.rev.uses e = p.uses e := count_links_rev ..

theorem first_mem (p : Strand) : p.first ∈ p.vs := List.head_mem p.ne
theorem last_mem (p : Strand) : p.last ∈ p.vs := List.getLast_mem p.ne

theorem ends_pos_mem {p : Strand} {v : ℕ} (h : 0 < p.ends v) : v ∈ p.vs := by
  by_cases hf : v = p.first
  · exact hf ▸ p.first_mem
  by_cases hl : v = p.last
  · exact hl ▸ p.last_mem
  simp [ends, hit, hf, hl] at h

/-- Take the required orientation without changing any counts. -/
theorem orient {p : Strand} {v : ℕ} (h : 0 < p.ends v) :
    ∃ t : Strand, t.first = v ∧ (∀ w, w ∈ t.vs ↔ w ∈ p.vs) ∧
      (∀ e, t.uses e = p.uses e) ∧ (∀ w, t.ends w = p.ends w) ∧ t.vs.length = p.vs.length := by
  by_cases hf : p.first = v
  · exact ⟨p, hf, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have hl : p.last = v := by by_contra hn; simp [ends, hit, Ne.symm hf, Ne.symm hn] at h
  exact ⟨p.rev, by simpa [rev, first, last] using hl, by simp [rev], uses_rev p, ends_rev p,
    by simp [rev]⟩

/-- Join two nonempty, vertex-disjoint lists, including the edge between them. -/
def join (a b : Strand) (h : ∀ w ∈ a.vs, w ∉ b.vs) : Strand :=
  ⟨a.vs ++ b.vs, by simp [a.ne], List.nodup_append.mpr ⟨a.nd, b.nd, fun w hw z hz he => h w hw (he ▸ hz)⟩⟩

theorem uses_join (a b : Strand) (h) (e : Sym2 ℕ) :
    (join a b h).uses e = a.uses e + b.uses e + hit s(a.last,b.first) e := by
  simp only [uses, join, links_append a.ne b.ne, List.count_append, List.count_cons]
  change _ + (_ + (if s(a.last,b.first) == e then 1 else 0)) = _
  by_cases he : s(a.last,b.first) = e
  · simp [he, hit, add_assoc]
  · simp [he, Ne.symm he, hit]

theorem ends_join (a b : Strand) (h) (v : ℕ) :
    (join a b h).ends v + hit b.first v = b.ends v + hit a.first v := by
  simp [ends, join, first, last, a.ne, b.ne, add_comm, add_assoc]

def pt (a : ℕ) : Strand := ⟨[a], by simp, by simp⟩

@[simp] theorem first_pt (a : ℕ) : (pt a).first = a := rfl
@[simp] theorem last_pt (a : ℕ) : (pt a).last = a := rfl
@[simp] theorem uses_pt (a : ℕ) (e : Sym2 ℕ) : (pt a).uses e = 0 := rfl
@[simp] theorem ends_pt (a v : ℕ) : (pt a).ends v = hit a v + hit a v := rfl

end Strand

open Strand

abbrev Family := ℕ → Strand

def total (I : Finset ℕ) (p : Family) (f : Strand → ℕ) := ∑ i ∈ I, f (p i)

abbrev load (I : Finset ℕ) (p : Family) (v : ℕ) := total I p (fun t => t.ends v)
abbrev use (I : Finset ℕ) (p : Family) (e : Sym2 ℕ) := total I p (fun t => t.uses e)

/-- Replacement bookkeeping, with no truncated subtraction. -/
theorem total_update {I : Finset ℕ} (p : Family) {i : ℕ} (hi : i ∈ I) (t : Strand) (f : Strand → ℕ) :
    total I (Function.update p i t) f + f (p i) = total I p f + f t := by
  unfold total
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add I (fun j => f (p j)) hi]
  have eqs : ∑ j ∈ I.erase i, f (Function.update p i t j) = ∑ j ∈ I.erase i, f (p j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [eqs, Function.update_self]; omega

/-- The frame ensures that a path truncated at the pivot can subsequently be
regrafted, even if the recursion changes its opposite arm. -/
structure Transfer (I : Finset ℕ) (p q : Family) (u x : ℕ) : Prop where
  edges : ∀ e, use I q e = use I p e + hit s(u,x) e
  ends : ∀ w, load I q w + hit x w = load I p w + hit u w
  frame : ∀ i ∈ I, (∀ w ∈ (q i).vs, w = u ∨ w ∈ (p i).vs) ∧ (p i).ends u ≤ (q i).ends u

private theorem split_at {p : Strand} {u : ℕ} (hu : u ∈ p.vs) (hne : p.first ≠ u) :
    ∃ (a b : Strand) (h : ∀ w ∈ a.vs, w ∉ b.vs), p = join a b h ∧ a.first = p.first ∧ b.first = u := by
  obtain ⟨l, r, he⟩ := List.mem_iff_append.mp hu
  have hl : l ≠ [] := by
    rintro rfl
    exact hne (by simp [first, he])
  have hd := List.nodup_append.mp (he ▸ p.nd : (l ++ u :: r).Nodup)
  let a : Strand := ⟨l, hl, hd.1⟩
  let b : Strand := ⟨u :: r, by simp, hd.2.1⟩
  have dis : ∀ w ∈ a.vs, w ∉ b.vs := fun w hw hm => hd.2.2 w hw w hm rfl
  exact ⟨a, b, dis, ext he, by simp [a, first, he, hl], rfl⟩

/-- **Endpoint exchange.** Insert a missing undirected edge while transferring
one end from `x` to `u`, without changing the number of paths. -/
theorem transfer (I : Finset ℕ) (p : Family) (u x : ℕ) (hxu : x ≠ u)
    (hsimple : ∀ e, use I p e ≤ 1) (hmiss : use I p s(u,x) = 0) (hx : 0 < load I p x)
    (hn : ∀ w, 0 < use I p s(u,w) → 0 < load I p w) : ∃ q, Transfer I p q u x := by
  classical
  obtain ⟨i, hi, hiX⟩ := Finset.sum_pos_iff.mp hx
  obtain ⟨t, htx, htV, htU, htE, htL⟩ := orient hiX
  by_cases hu : u ∈ t.vs
  · obtain ⟨a, b, dis, heq, haf, hbf⟩ := split_at hu (htx ▸ hxu)
    have ha : a.first = x := haf.trans htx
    let y := a.last
    have hUy : s(y,u) = s(u,y) := Sym2.eq_swap
    have hUx : s(x,u) = s(u,x) := Sym2.eq_swap
    have oldU (e) : (p i).uses e = a.uses e + b.uses e + hit s(u,y) e := by
      rw [← htU, heq, uses_join, hbf]; exact congrArg (fun d => _ + hit d e) hUy
    have oldE (w) : (p i).ends w + hit u w = b.ends w + hit x w := by
      simpa [← htE, heq, ← hbf, ← ha] using ends_join a b dis w
    let tr := Function.update p i b
    have trU (e) : use I tr e + a.uses e + hit s(u,y) e = use I p e := by
      have := total_update p hi b (fun s => s.uses e)
      have := oldU e; dsimp only [tr, use]; omega
    have trE (w) : load I tr w + hit x w = load I p w + hit u w := by
      have := total_update p hi b (fun s => s.ends w)
      have := oldE w; dsimp only [tr, load]; omega
    have hyu : y ≠ u := fun h => dis y a.last_mem (by rw [h, ← hbf]; exact b.first_mem)
    have hhas : 0 < use I p s(u,y) := by have := trU s(u,y); simp only [hit_self] at this; omega
    have hyx : y ≠ x := fun h => by rw [h, hmiss] at hhas; omega
    have trPos (w) (hw : w ≠ x) (hp : 0 < load I p w) : 0 < load I tr w := by
      have := trE w; rw [hit_zero hw] at this; omega
    have htrSimple (e) : use I tr e ≤ 1 := by have := trU e; have := hsimple e; omega
    have htrMiss : use I tr s(u,y) = 0 := by
      have := trU s(u,y); rw [hit_self] at this; have := hsimple s(u,y); omega
    have htrN (w) (hw : 0 < use I tr s(u,w)) : 0 < load I tr w := by
      have h := trU s(u,w)
      exact trPos w (fun he => by subst w; omega) (hn w (by omega))
    have hlt : total I tr (fun s => s.vs.length) < total I p (fun s => s.vs.length) := by
      have h := total_update p hi b (fun s => s.vs.length)
      have hp : 0 < a.vs.length := List.length_pos_iff.mpr a.ne
      rw [heq] at htL; simp only [join, List.length_append] at htL
      dsimp only [tr]; omega
    obtain ⟨q, hq⟩ := transfer I tr u y hyu htrSimple htrMiss (trPos y hyx (hn y hhas)) htrN
    have fr := hq.frame i hi
    simp only [tr, Function.update_self] at fr
    have hbu : 0 < b.ends u := by simp [ends, hbf]
    obtain ⟨d, hdf, hdV, hdU, hdE, _⟩ := orient (lt_of_lt_of_le hbu fr.2)
    have db (w) (hw : w ∈ d.vs) : w ∈ b.vs := by
      rcases fr.1 w ((hdV w).mp hw) with rfl | hm
      · rw [← hbf]; exact b.first_mem
      · exact hm
    have dis' : ∀ w ∈ a.rev.vs, w ∉ d.vs := fun w hw hm =>
      dis w (List.mem_reverse.mp hw) (db w hm)
    let r := join a.rev d dis'
    have hrU (e) : r.uses e = a.uses e + (q i).uses e + hit s(u,x) e := by
      simp only [r, uses_join, uses_rev, hdU, hdf]
      have h : a.rev.last = x := by simpa [rev, first, last] using ha
      rw [h, hUx]
    have hrE (w) : r.ends w + hit u w = (q i).ends w + hit y w := by
      have h : a.rev.first = y := by simp [rev, first, y, last]
      simpa only [r, hdf, h, hdE] using ends_join a.rev d dis' w
    refine ⟨Function.update q i r, ?_, ?_, ?_⟩
    · intro e
      have h := total_update q hi r (fun s => s.uses e)
      have := hq.edges e; have := hrU e; have := trU e; unfold use at *; omega
    · intro w
      have h := total_update q hi r (fun s => s.ends w)
      have := hq.ends w; have := hrE w; have := trE w; unfold load at *; omega
    · intro j hj
      by_cases hji : j = i
      · subst j; rw [Function.update_self]
        constructor
        · intro w hw; right; apply (htV w).mp; rw [heq]
          change w ∈ a.vs ++ b.vs
          rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ (List.mem_reverse.mp hw)
          · exact List.mem_append_right _ (db w hw)
        · have he := oldE u; have hr := hrE u
          simp only [hit_self, hit_zero (Ne.symm hxu), hit_zero (Ne.symm hyu)] at he hr
          omega
      · simpa only [tr, Function.update_of_ne hji] using hq.frame j hj
  · have dis : ∀ w ∈ (pt u).vs, w ∉ t.vs := by simpa [pt] using hu
    let r := join (pt u) t dis
    have hrU (e) : r.uses e = (p i).uses e + hit s(u,x) e := by simp [r, uses_join, htU, htx]
    have hrE (w) : r.ends w + hit x w = (p i).ends w + hit u w := by
      simpa only [r, htx, htE, first_pt] using ends_join (pt u) t dis w
    refine ⟨Function.update p i r, ?_, ?_, ?_⟩
    · intro e
      have h := total_update p hi r (fun s => s.uses e)
      have := hrU e; unfold use; omega
    · intro w
      have h := total_update p hi r (fun s => s.ends w)
      have := hrE w; unfold load; omega
    · intro j hj
      by_cases hji : j = i
      · subst j; rw [Function.update_self]
        refine ⟨fun w hw => ?_, ?_⟩
        · change w ∈ u :: t.vs at hw; exact (List.mem_cons.mp hw).imp_right (htV w).mp
        · have h := hrE u; simp [hit_zero (Ne.symm hxu)] at h; omega
      · rw [Function.update_of_ne hji]; exact ⟨fun w hw => Or.inr hw, le_rfl⟩
termination_by total I p (fun s => s.vs.length)

end EG.PathsCover
