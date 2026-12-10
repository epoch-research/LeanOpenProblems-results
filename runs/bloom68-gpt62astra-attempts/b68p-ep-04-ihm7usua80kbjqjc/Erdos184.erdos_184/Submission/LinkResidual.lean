import Submission.Interface

/-! Short paths after excluding heavily used vertices and previously used edges. -/

namespace EG.Linking
open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

open Classical in
/-- Number of occupied unordered edges incident with `v`. -/
noncomputable def inc (E : Finset (Sym2 V)) (v : V) : ℕ :=
  (E.filter fun e => v ∈ e).card

/-- An occupied edge can be counted at most twice in a sum of incidences. -/
theorem sum_inc_le (E : Finset (Sym2 V)) (X : Finset V) : ∑ v ∈ X, inc E v ≤ 2 * E.card := by
  classical
  let rel (v : V) (e : Sym2 V) := v ∈ e
  calc
    _ = ∑ e ∈ E, (X.bipartiteBelow rel e).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ ≤ ∑ _e ∈ E, 2 := by
      apply sum_le_sum
      intro e _
      have ends : X.bipartiteBelow rel e ⊆ e.toFinset := fun _ hv =>
        Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
      apply (card_le_card ends).trans
      rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- Excluding vertices costs at most their number; excluding edges at `v` costs
at most the number of used incidences at `v`, since each neighbor gives a distinct edge. -/
theorem available_neighbors (D Z : Finset V) (E : Finset (Sym2 V)) (v : V) :
    ∃ X ⊆ D, D.card ≤ X.card + Z.card + inc E v ∧
      ∀ y ∈ X, y ∉ Z ∧ s(v, y) ∉ E := by
  classical
  let B := D.filter fun y => s(v, y) ∈ E
  have hB : B.card ≤ inc E v := by
    apply card_le_card_of_injOn (fun y => s(v, y))
    · intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).2, Sym2.mem_mk_left _ _⟩
    · intro y _ z _ heq
      rcases Sym2.rel_iff.mp (Sym2.exact heq) with h | h
      · exact h.2
      · exact h.2.trans h.1
  let X := D \ (Z ∪ B)
  have hcard : D.card ≤ X.card + (Z ∪ B).card := card_le_card_sdiff_add_card
  have hu := card_union_le Z B
  refine ⟨X, sdiff_subset, by omega, ?_⟩
  intro y hy
  obtain ⟨hyD, hn⟩ := mem_sdiff.mp hy
  exact ⟨fun hz => hn (mem_union_left _ hz), fun he => hn (mem_union_right _ (mem_filter.mpr ⟨hyD, he⟩))⟩

/-- The walk stays in the remaining vertices and avoids all forbidden edges. -/
structure Clear (A : Finset V) (E : Finset (Sym2 V)) {x y : V} (w : G.Walk x y) : Prop where
  stays : ∀ v ∈ w.support, v ∈ A
  free : ∀ e ∈ w.edges, e ∉ E

namespace Clear
variable {A : Finset V} {E : Finset (Sym2 V)} {x y z : V} {w : G.Walk x y}

theorem concat (hw : Clear A E w) (h : G.Adj y z) (hz : z ∈ A) (he : s(y, z) ∉ E) :
    Clear A E (w.concat h) := by
  constructor
  · intro v hv
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hw.stays _ hv
    · exact hz
  · intro e hmem
    simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
    exact hmem.elim (hw.free e) (fun eq => eq ▸ he)

theorem meet {w' : G.Walk z y} (hw : Clear A E w) (hw' : Clear A E w') :
    Clear A E (w.append w'.reverse) := by
  constructor
  · intro v hv
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
    exact hv.elim (hw.stays v) (hw'.stays v)
  · intro e he
    simp only [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
    exact he.elim (hw.free e) (hw'.free e)

theorem bypass [DecidableEq V] (hw : Clear A E w) : Clear A E w.bypass :=
  ⟨fun v hv => hw.stays v (w.support_bypass_subset_support hv),
   fun e he => hw.free e (w.edges_bypass_subset_edges he)⟩

end Clear

open Classical in
private noncomputable def ball (G : SimpleGraph V) (A : Finset V) (E : Finset (Sym2 V))
    (x : V) (n : ℕ) : Finset V :=
  A.filter fun y => ∃ w : G.Walk x y, w.length ≤ n ∧ Clear A E w

private theorem ball_mono {A : Finset V} {E : Finset (Sym2 V)} {x : V} {n m : ℕ} (h : n ≤ m) :
    ball G A E x n ⊆ ball G A E x m := by
  classical
  intro y hy
  obtain ⟨hy, w, hw, hc⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy, w, hw.trans h, hc⟩

private theorem mem_ball_self {A : Finset V} {E : Finset (Sym2 V)} {x : V} (hx : x ∈ A) (n : ℕ) :
    x ∈ ball G A E x n := by
  classical
  refine mem_filter.mpr ⟨hx, .nil, Nat.zero_le _, ?_⟩
  constructor <;> simp [hx]

open Classical in
/-- As long as a ball is small, some ball vertex has at least `h` neighbors in
its complement in the original cluster. Removing bad neighbors still leaves
at least `d` *distinct* new vertices at the next radius. -/
private theorem ball_step {C Z : Finset V} {E : Finset (Sym2 V)} {h d : ℕ}
    (hexp : Expands G C h) (hdeg : ∀ y ∈ C \ Z, inc E y ≤ d)
    (hslack : d + Z.card + d ≤ h) {x : V} (hx : x ∈ C \ Z) (n : ℕ)
    (hsmall : 2 * (ball G (C \ Z) E x n).card ≤ (C \ Z).card) :
    (ball G (C \ Z) E x n).card + d ≤ (ball G (C \ Z) E x (n+1)).card := by
  classical
  let Y := ball G (C \ Z) E x n
  let Y' := ball G (C \ Z) E x (n+1)
  have hY : Y ⊆ C \ Z := filter_subset _ _
  have hcut := hexp Y (hY.trans sdiff_subset) (hsmall.trans (card_le_card sdiff_subset))
  have havg : (∑ _y ∈ Y, h) ≤ ∑ y ∈ Y, degIn G (C \ Y) y := by
    simpa [cutSize, Nat.mul_comm] using hcut
  obtain ⟨y, hy, hmany⟩ := exists_le_of_sum_le (s := Y) ⟨x, mem_ball_self hx n⟩ havg
  let D := (C \ Y).filter (G.Adj y)
  obtain ⟨X, hXD, hcount, hgood⟩ := available_neighbors D Z E y
  change h ≤ D.card at hmany
  have hydeg := hdeg y (hY hy)
  have hX : d ≤ X.card := by omega
  obtain ⟨_, w, hw, hc⟩ := mem_filter.mp hy
  have hnew : X ⊆ Y' \ Y := by
    intro z hz
    obtain ⟨hzCY, hadj⟩ := mem_filter.mp (hXD hz)
    obtain ⟨hzC, hnY⟩ := mem_sdiff.mp hzCY
    obtain ⟨hnZ, he⟩ := hgood z hz
    have hzA := mem_sdiff.mpr ⟨hzC, hnZ⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzA, w.concat hadj, by simpa using Nat.succ_le_succ hw,
      hc.concat hadj hzA he⟩, hnY⟩
  have hm : Y ⊆ Y' := ball_mono (Nat.le_succ n)
  have hh := card_sdiff_add_card_eq_card hm
  have hh' := hX.trans (card_le_card hnew)
  change Y.card + d ≤ Y'.card
  omega

open Classical in
/-- After `N` steps, if `N*d` exceeds the available volume, a ball contains
strictly more than half of the remaining cluster. -/
private theorem ball_large {C Z : Finset V} {E : Finset (Sym2 V)} {h d N : ℕ}
    (hexp : Expands G C h) (hdeg : ∀ y ∈ C \ Z, inc E y ≤ d)
    (hslack : d + Z.card + d ≤ h) (hvol : C.card < N*d) {x : V} (hx : x ∈ C \ Z) :
    (C \ Z).card < 2 * (ball G (C \ Z) E x N).card := by
  let B := ball G (C \ Z) E x
  by_contra! hsmall
  have mass (n : ℕ) : n ≤ N → n*d ≤ (B n).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hn' : n ≤ N := by omega
      have hsub : B n ⊆ B N := ball_mono hn'
      have hs := (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans hsmall
      have hstep := ball_step hexp hdeg hslack hx n hs
      exact (Nat.succ_mul n d) ▸ (Nat.add_le_add_right (ih hn') d).trans hstep
  have hBN : B N ⊆ C := (filter_subset _ _).trans sdiff_subset
  exact hvol.not_ge ((mass N le_rfl).trans (card_le_card hBN))

open Classical in
/-- A short simple path in the undeleted part of an expanding cluster. -/
theorem residual_path {C Z : Finset V} {E : Finset (Sym2 V)} {h d N : ℕ}
    (hexp : Expands G C h) (hdeg : ∀ y ∈ C \ Z, inc E y ≤ d)
    (hslack : d + Z.card + d ≤ h) (hvol : C.card < N*d) {p q : V} (hp : p ∈ C \ Z) (hq : q ∈ C \ Z) :
    ∃ w : G.Walk p q, w.IsPath ∧ w.length ≤ 2*N ∧ Clear (C \ Z) E w := by
  let B := fun x => ball G (C \ Z) E x N
  have large := fun {x} hx => ball_large hexp hdeg hslack hvol (x := x) hx
  have hmeet : ¬ Disjoint (B p) (B q) := by
    intro hd
    have hsub : B p ∪ B q ⊆ C \ Z := union_subset (filter_subset _ _) (filter_subset _ _)
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd] at hc
    have hp' : (C \ Z).card < 2*(B p).card := large hp
    have hq' : (C \ Z).card < 2*(B q).card := large hq
    omega
  obtain ⟨z, hpz, hqz⟩ := not_disjoint_iff.mp hmeet
  obtain ⟨_, wp, hpL, hwp⟩ := mem_filter.mp hpz
  obtain ⟨_, wq, hqL, hwq⟩ := mem_filter.mp hqz
  let w := wp.append wq.reverse
  have hL : w.length ≤ 2*N := by
    simpa only [w, Walk.length_append, Walk.length_reverse, two_mul] using (Nat.add_le_add hpL hqL)
  exact ⟨w.bypass, w.bypass_isPath, w.length_bypass_le_length.trans hL, (hwp.meet hwq).bypass⟩

end EG.Linking
