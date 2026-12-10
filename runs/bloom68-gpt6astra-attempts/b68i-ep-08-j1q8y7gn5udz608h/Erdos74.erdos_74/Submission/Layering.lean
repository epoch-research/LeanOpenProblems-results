import Submission.Basic
import Submission.Cuts

/-!
# Layering from a bounded Boolean cut

The endpoints of the monochromatic edges are terminals. In the graph of proper
edges, a terminal of color `false` has weight zero and one of color `true` has
weight one. Minimum weighted walk lengths give levels of the same parity as the
cut. Components without terminals are placed strictly above the requested prefix.

Thus proper edges join consecutive levels, and monochromatic edges lie entirely
in level zero or entirely in level one. Descending minimum-weight walks root the
initial graph at at most twice the number of monochromatic edges.
-/

namespace Erdos74Finite

open SimpleGraph

universe u
variable {V : Type u}

namespace Layering

/-- A walk to a terminal, including its Boolean offset. -/
def HasWeight (B : SimpleGraph V) (c : V → Bool) (S : Finset V) (v : V) (n : ℕ) : Prop :=
  ∃ s ∈ S, ∃ w : B.Walk v s, n = w.length + (c s).toNat

/-- Weighted distance on components meeting `S`; a high, parity-respecting level
on every other component. -/
noncomputable def level (B : SimpleGraph V) (c : V → Bool) (S : Finset V)
    (R : ℕ) (v : V) : ℕ := by
  classical
  exact if h : ∃ n, HasWeight B c S v n then Nat.find h
    else 2 * (R + 2) + (c v).toNat

lemma hasWeight_of_mem (B : SimpleGraph V) (c : V → Bool) (S : Finset V)
    {s : V} (hs : s ∈ S) : ∃ n, HasWeight B c S s n :=
  ⟨(c s).toNat, s, hs, .nil, by simp⟩

lemma hasWeight_of_adj {B : SimpleGraph V} {c : V → Bool} {S : Finset V}
    {v u : V} (hvu : B.Adj v u) (hu : ∃ n, HasWeight B c S u n) :
    ∃ n, HasWeight B c S v n := by
  obtain ⟨n, s, hs, w, rfl⟩ := hu
  exact ⟨(w.cons hvu).length + (c s).toNat, s, hs, w.cons hvu, rfl⟩

lemma level_spec {B : SimpleGraph V} {c : V → Bool} {S : Finset V}
    {R : ℕ} {v : V} (hv : ∃ n, HasWeight B c S v n) :
    HasWeight B c S v (level B c S R v) := by
  classical
  simpa only [level, dif_pos hv] using Nat.find_spec hv

lemma level_le_weight {B : SimpleGraph V} {c : V → Bool} {S : Finset V}
    {R : ℕ} {v : V} {n : ℕ} (hn : HasWeight B c S v n) :
    level B c S R v ≤ n := by
  classical
  have hv : ∃ n, HasWeight B c S v n := ⟨n, hn⟩
  simpa only [level, dif_pos hv] using Nat.find_min' hv hn

lemma hasWeight_of_level_le {B : SimpleGraph V} {c : V → Bool} {S : Finset V}
    {R : ℕ} {v : V} (hv : level B c S R v ≤ R) :
    ∃ n, HasWeight B c S v n := by
  classical
  by_contra hn
  simp only [level, dif_neg hn] at hv
  omega

/-- The offset makes the weighted length depend only on the starting color. -/
lemma walk_parity {B : SimpleGraph V} {c : V → Bool}
    (hc : ∀ ⦃v u⦄, B.Adj v u → c v ≠ c u) {v s : V} (w : B.Walk v s) :
    (w.length + (c s).toNat) % 2 = (c v).toNat := by
  induction w with
  | nil => cases c _ <;> simp
  | @cons v u s hvu w ih =>
    have hneq := hc hvu
    simp only [Walk.length_cons]
    cases hv : c v <;> cases hu : c u <;> simp_all <;> omega

lemma level_parity {B : SimpleGraph V} {c : V → Bool} {S : Finset V} {R : ℕ}
    (hc : ∀ ⦃v u⦄, B.Adj v u → c v ≠ c u) (v : V) :
    level B c S R v % 2 = (c v).toNat := by
  classical
  by_cases hv : ∃ n, HasWeight B c S v n
  · obtain ⟨s, hs, w, hw⟩ := level_spec (R := R) hv
    rw [hw]
    exact walk_parity hc w
  · simp only [level, dif_neg hv]
    cases c v <;> simp

/-- Weighted distance changes by at most one across a proper edge. -/
lemma level_adj_le {B : SimpleGraph V} {c : V → Bool} {S : Finset V} {R : ℕ}
    {v u : V} (hvu : B.Adj v u) :
    level B c S R v ≤ level B c S R u + 1 := by
  classical
  by_cases hu : ∃ n, HasWeight B c S u n
  · obtain ⟨s, hs, w, hw⟩ := level_spec (R := R) hu
    have hle := level_le_weight (R := R)
      (show HasWeight B c S v ((w.cons hvu).length + (c s).toNat) from
        ⟨s, hs, w.cons hvu, rfl⟩)
    simp only [Walk.length_cons] at hle
    omega
  · have hv : ¬∃ n, HasWeight B c S v n := fun hv =>
      hu (hasWeight_of_adj hvu.symm hv)
    simp only [level, dif_neg hu, dif_neg hv]
    cases c v <;> cases c u <;> simp
    omega

/-- Proper edges join consecutive levels, since their endpoint parities differ. -/
lemma level_adj {B : SimpleGraph V} {c : V → Bool} {S : Finset V} {R : ℕ}
    (hc : ∀ ⦃v u⦄, B.Adj v u → c v ≠ c u) {v u : V} (hvu : B.Adj v u) :
    level B c S R v + 1 = level B c S R u ∨
      level B c S R u + 1 = level B c S R v := by
  have h₁ := level_adj_le (c := c) (S := S) (R := R) hvu
  have h₂ := level_adj_le (c := c) (S := S) (R := R) hvu.symm
  have hpv := level_parity (S := S) (R := R) hc v
  have hpu := level_parity (S := S) (R := R) hc u
  have hneq := hc hvu
  cases hv : c v <;> cases hu : c u <;> simp_all <;> omega

/-- A terminal is exactly at its offset level, zero or one. -/
lemma level_of_mem {B : SimpleGraph V} {c : V → Bool} {S : Finset V} {R : ℕ}
    (hc : ∀ ⦃v u⦄, B.Adj v u → c v ≠ c u) {s : V} (hs : s ∈ S) :
    level B c S R s = (c s).toNat := by
  have hle := level_le_weight (R := R)
    (show HasWeight B c S s (c s).toNat from ⟨s, hs, .nil, by simp⟩)
  have hp := level_parity (S := S) (R := R) hc s
  cases hcs : c s <;> simp_all
  omega

/-- The proper-edge part of a Boolean cut. -/
def properGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj v u := G.Adj v u ∧ c v ≠ c u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- Terminal vertices of the cut; the name is local to the layering API. -/
noncomputable def terminals [Finite V] (G : SimpleGraph V) (c : V → Bool) : Finset V := by
  classical
  exact (badEdges G c).biUnion Sym2.toFinset

lemma card_terminals [Finite V] (G : SimpleGraph V) (c : V → Bool) :
    (terminals G c).card ≤ 2 * (badEdges G c).card := by
  classical
  exact card_edge_endpoints_le _

lemma mem_terminals [Finite V] {G : SimpleGraph V} {c : V → Bool} {v u : V}
    (hvu : G.Adj v u) (hcolor : c v = c u) : v ∈ terminals G c := by
  classical
  exact Finset.mem_biUnion.mpr
    ⟨s(v, u), (mem_badEdges G c v u).mpr ⟨hvu, hcolor⟩, by simp⟩

/-- The weighted construction is a layering of the original graph, not merely
of its proper-edge part. -/
lemma levelled [Finite V] (G : SimpleGraph V) (c : V → Bool) (R : ℕ) :
    Levelled G (level (properGraph G c) c (terminals G c) R) := by
  intro v u hvu
  have hc : ∀ ⦃v u⦄, (properGraph G c).Adj v u → c v ≠ c u := fun _ _ h => h.2
  by_cases hcolor : c v = c u
  · left
    have hv := level_of_mem (R := R) hc (mem_terminals hvu hcolor)
    have hu := level_of_mem (R := R) hc (mem_terminals hvu.symm hcolor.symm)
    refine ⟨by rw [hv, hu, hcolor], ?_⟩
    rw [hv]
    cases c v <;> simp
  · exact Or.inr (level_adj hc ⟨hvu, hcolor⟩)

/-- A nonterminal with a finite weighted distance has a descending neighbor. -/
lemma exists_lower_neighbor {B : SimpleGraph V} {c : V → Bool} {S : Finset V} {R : ℕ}
    {v : V} (hv : ∃ n, HasWeight B c S v n) (hs : v ∉ S) :
    ∃ u, B.Adj v u ∧ level B c S R u + 1 = level B c S R v := by
  obtain ⟨s, hs', w, hw⟩ := level_spec (R := R) hv
  cases w with
  | nil => exact (hs hs').elim
  | @cons v u s hvu w =>
    refine ⟨u, hvu, ?_⟩
    have hu := level_le_weight (R := R)
      (show HasWeight B c S u (w.length + (c s).toNat) from ⟨s, hs', w, rfl⟩)
    have hle := level_adj_le (c := c) (S := S) (R := R) hvu
    simp only [Walk.length_cons] at hw
    omega

/-- Descending edges give root walks wholly contained in an initial graph.
The roots are precisely the permitted terminals lying in that initial graph. -/
lemma rootedBy_initialGraph_of_descent (G : SimpleGraph V) (l : V → ℕ)
    (S : Finset V) (R : ℕ)
    (hdesc : ∀ v, l v ≤ R → v ∉ S → ∃ u, G.Adj v u ∧ l u + 1 = l v) :
    RootedBy (initialGraph G l R) S.card R := by
  classical
  let T := S.subtype (fun v => l v ≤ R)
  have hwalk : ∀ n, ∀ v : {v // l v ≤ R}, l v.val = n →
      ∃ r ∈ T, ∃ w : (initialGraph G l R).Walk v r, w.length ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases hs : v.val ∈ S
      · exact ⟨v, Finset.mem_subtype.mpr hs, .nil, by simp⟩
      · obtain ⟨u, hvu, hu⟩ := hdesc v.val v.property hs
        have huR : l u ≤ R := by have := v.property; omega
        obtain ⟨r, hr, w, hw⟩ := ih (l u) (by omega) ⟨u, huR⟩ rfl
        refine ⟨r, hr, w.cons (show (initialGraph G l R).Adj v ⟨u, huR⟩ from hvu), ?_⟩
        simp only [Walk.length_cons]
        omega
  refine ⟨T, ?_, ?_⟩
  · exact (Finset.card_subtype _ S).trans_le (Finset.card_filter_le _ _)
  · intro v
    obtain ⟨r, hr, w, hw⟩ := hwalk (l v.val) v rfl
    exact ⟨r, hr, w, hw.trans v.property⟩

/-- The constructed prefix is rooted at its terminal vertices with height at most
`R`. This statement uses the actual terminal count, before applying the cut bound. -/
lemma initial_rootedBy [Finite V] (G : SimpleGraph V) (c : V → Bool) (R : ℕ) :
    RootedBy (initialGraph G (level (properGraph G c) c (terminals G c) R) R)
      (terminals G c).card R := by
  apply rootedBy_initialGraph_of_descent
  intro v hv hs
  obtain ⟨u, hvu, hu⟩ := exists_lower_neighbor (hasWeight_of_level_le hv) hs
  exact ⟨u, hvu.1, hu⟩

end Layering

/-- A cut with at most `t` monochromatic edges gives a graph layering whose
`R`-prefix has at most `2 * t` roots and root walks of length at most `R`.

The level function is allowed to depend on `R`: proper-edge components having no
bad-edge endpoint are placed above the prefix, rather than assigned distance zero.
No `Fintype` or decidable adjacency assumption is required. -/
theorem layering [Finite V] (G : SimpleGraph V) {t R : ℕ} (hcut : Cuts G t) :
    ∃ l : V → ℕ, Levelled G l ∧ RootedBy (initialGraph G l R) (2 * t) R := by
  obtain ⟨c, hc⟩ := hcut
  refine ⟨Layering.level (Layering.properGraph G c) c (Layering.terminals G c) R,
    Layering.levelled G c R, ?_⟩
  obtain ⟨S, hS, hroot⟩ := Layering.initial_rootedBy G c R
  refine ⟨S, hS.trans ?_, hroot⟩
  exact (Layering.card_terminals G c).trans (Nat.mul_le_mul_left 2 hc)

end Erdos74Finite
