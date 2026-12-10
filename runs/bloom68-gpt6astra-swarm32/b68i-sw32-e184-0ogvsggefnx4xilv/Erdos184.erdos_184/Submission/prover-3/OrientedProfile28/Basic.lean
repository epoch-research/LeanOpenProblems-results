import Submission.BipartiteProfileSupport
import Submission.LogDecomposition
import Mathlib.Data.Nat.Size

/-!
# Actual orientations and rank bins

An orientation is an arbitrary asymmetric relation covering exactly the edges.
No acyclicity or ordering of the vertices is assumed. All ranks are the
zero-aware binary length `Nat.size` of the actual outgoing degree.
-/

namespace OrientedProfile28

open SimpleGraph
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]

/-- An actual orientation of precisely the edges of `G`. -/
structure IsOrientation (G : SimpleGraph V) (R : V → V → Prop) : Prop where
  adj_iff : ∀ u v, G.Adj u v ↔ R u v ∨ R v u
  asymm : ∀ u v, R u v → ¬ R v u

/-- The actual outgoing neighbors, not the undirected neighbor set. -/
noncomputable def outNeighbors (R : V → V → Prop) (v : V) : Finset V :=
  Finset.univ.filter (R v)

/-- The actual outgoing degree. -/
noncomputable def outDegree (R : V → V → Prop) (v : V) : ℕ :=
  (outNeighbors R v).card

/-- Binary length of the outgoing degree; sinks have rank zero. -/
noncomputable def rank (R : V → V → Prop) (v : V) : ℕ :=
  Nat.size (outDegree R v)

@[simp] theorem mem_outNeighbors {R : V → V → Prop} {u v : V} :
    v ∈ outNeighbors R u ↔ R u v := by simp [outNeighbors]

theorem outDegree_pos {R : V → V → Prop} {u v : V} (huv : R u v) :
    0 < outDegree R u :=
  Finset.card_pos.mpr ⟨v, mem_outNeighbors.mpr huv⟩

theorem rank_pos {R : V → V → Prop} {u v : V} (huv : R u v) :
    0 < rank R u := Nat.size_pos.mpr (outDegree_pos huv)

theorem outDegree_lt_pow_rank (R : V → V → Prop) (v : V) :
    outDegree R v < 2 ^ rank R v := Nat.lt_size_self _

/-- Zero-aware logarithmic rank in the bipartite input is at most twice binary length. -/
theorem logRank_le_two_size (d : ℕ) : BipartiteProfile.logRank d ≤ 2 * Nat.size d := by
  by_cases hd : d = 0
  · simp [hd]
  have hp : 0 < Nat.size d := Nat.size_pos.mpr (Nat.pos_of_ne_zero hd)
  have hb : d + 1 ≤ 2 ^ Nat.size d := Nat.lt_size_self d
  have hl : Nat.log 2 (d + 1) ≤ Nat.size d := by
    calc
      Nat.log 2 (d + 1) ≤ Nat.log 2 (2 ^ Nat.size d) := Nat.log_mono_right hb
      _ = Nat.size d := Nat.log_pow (by decide) _
  rw [BipartiteProfile.logRank_of_ne_zero hd, Nat.log2_eq_log_two]
  omega

/-- Retain arcs satisfying `P`, as undirected original edges. -/
def orientedGraph (G : SimpleGraph V) (R : V → V → Prop) (P : V → V → Prop) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((R u v ∧ P u v) ∨ (R v u ∧ P v u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

omit [Fintype V] in
theorem orientedGraph_le (G : SimpleGraph V) (R P : V → V → Prop) :
    orientedGraph G R P ≤ G := fun _ _ h => h.1

omit [Fintype V] in
theorem orientedGraph_adj_of_arc {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) (P : V → V → Prop) {u v : V} (huv : R u v) :
    (orientedGraph G R P).Adj u v ↔ P u v := by
  constructor
  · rintro ⟨_, hp | hp⟩
    · exact hp.2
    · exact (h.asymm u v huv hp.1).elim
  · intro hp
    exact ⟨(h.adj_iff u v).mpr (Or.inl huv), Or.inl ⟨huv, hp⟩⟩

omit [Fintype V] in
/-- Disjoint arc predicates give edge-disjoint native simple graphs. -/
theorem orientedGraph_disjoint {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) (P Q : V → V → Prop)
    (hd : ∀ u v, R u v → P u v → Q u v → False) :
    Disjoint (orientedGraph G R P) (orientedGraph G R Q) := by
  apply disjoint_iff_inf_le.mpr
  intro u v huv
  rcases huv with ⟨⟨_, hp | hp⟩, ⟨_, hq | hq⟩⟩
  · exact (hd u v hp.1 hp.2 hq.2).elim
  · exact (h.asymm u v hp.1 hq.1).elim
  · exact (h.asymm v u hp.1 hq.1).elim
  · exact (hd v u hp.1 hp.2 hq.2).elim

/-- UP bin `i` has tail rank `i+1`, at most its head rank. -/
noncomputable def upGraph (G : SimpleGraph V) (R : V → V → Prop) (i : ℕ) :
    SimpleGraph V :=
  orientedGraph G R (fun u v => rank R u = i + 1 ∧ rank R u ≤ rank R v)

/-- DOWN bin `j` has head rank `j`, strictly below its tail rank. -/
noncomputable def downGraph (G : SimpleGraph V) (R : V → V → Prop) (j : ℕ) :
    SimpleGraph V :=
  orientedGraph G R (fun u v => rank R v = j ∧ j < rank R u)

/-- The actual support, with no charge for ambient isolated vertices. -/
noncomputable def upSupport (G : SimpleGraph V) (R : V → V → Prop) (i : ℕ) :
    Finset V := (upGraph G R i).support.toFinset

/-- Head-rank classes; these partition all ambient vertices, including sinks. -/
noncomputable def heads (R : V → V → Prop) (j : ℕ) : Finset V :=
  Finset.univ.filter (fun v => rank R v = j)

/-- The actual tails sending a DOWN arc into head-rank class `j`. -/
noncomputable def tails (R : V → V → Prop) (j : ℕ) : Finset V :=
  Finset.univ.filter (fun u => j < rank R u ∧ ∃ v, R u v ∧ rank R v = j)

@[simp] theorem mem_upSupport {G : SimpleGraph V} {R : V → V → Prop} {i : ℕ} {v : V} :
    v ∈ upSupport G R i ↔ ∃ w, (upGraph G R i).Adj v w := by
  simp [upSupport, SimpleGraph.mem_support]

@[simp] theorem mem_heads {R : V → V → Prop} {j : ℕ} {v : V} :
    v ∈ heads R j ↔ rank R v = j := by simp [heads]

@[simp] theorem mem_tails {R : V → V → Prop} {j : ℕ} {u : V} :
    u ∈ tails R j ↔ j < rank R u ∧ ∃ v, R u v ∧ rank R v = j := by
  simp [tails]

/-- Every endpoint of an UP edge has rank greater than its bin index. -/
theorem upSupport_rank {G : SimpleGraph V} {R : V → V → Prop} {i : ℕ} {v : V}
    (hv : v ∈ upSupport G R i) : i < rank R v := by
  obtain ⟨w, hw⟩ := mem_upSupport.mp hv
  rcases hw.2 with ⟨_, h₁, h₂⟩ | ⟨_, h₁, h₂⟩ <;> omega

/-- A finite range containing every rank, also on the empty vertex type. -/
noncomputable def rankBound (R : V → V → Prop) : ℕ :=
  Finset.univ.sup (rank R) + 1

theorem rank_lt_bound (R : V → V → Prop) (v : V) : rank R v < rankBound R := by
  have hv : rank R v ≤ Finset.univ.sup (rank R) := Finset.le_sup (Finset.mem_univ v)
  unfold rankBound
  omega

theorem upGraph_disjoint {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (upGraph G R i) (upGraph G R j) := by
  apply orientedGraph_disjoint h
  intro u v _ hp hq
  exact hij (by omega)

theorem downGraph_disjoint {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (downGraph G R i) (downGraph G R j) := by
  apply orientedGraph_disjoint h
  intro u v _ hp hq
  exact hij (hp.1.symm.trans hq.1)

theorem up_down_disjoint {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) (i j : ℕ) :
    Disjoint (upGraph G R i) (downGraph G R j) := by
  apply orientedGraph_disjoint h
  intro u v _ hp hq
  omega

/-- The finite supremum of all UP bins. -/
noncomputable def upPart (G : SimpleGraph V) (R : V → V → Prop) : SimpleGraph V :=
  (Finset.range (rankBound R)).sup (upGraph G R)

/-- The finite supremum of all DOWN bins. -/
noncomputable def downPart (G : SimpleGraph V) (R : V → V → Prop) : SimpleGraph V :=
  (Finset.range (rankBound R)).sup (downGraph G R)

/-- UP and DOWN native graphs have no common original edge. -/
theorem parts_disjoint {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) : Disjoint (upPart G R) (downPart G R) := by
  unfold upPart downPart
  rw [Finset.disjoint_sup_left]
  intro i _
  rw [Finset.disjoint_sup_right]
  intro j _
  exact up_down_disjoint h i j

/-- Exact edge coverage of the original graph, including cyclic orientations. -/
theorem parts_sup {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) : upPart G R ⊔ downPart G R = G := by
  apply le_antisymm
  · apply sup_le
    · exact Finset.sup_le (fun i _ => orientedGraph_le G R _)
    · exact Finset.sup_le (fun i _ => orientedGraph_le G R _)
  · intro u v huv
    have harc : ∀ {a b}, R a b → (upPart G R ⊔ downPart G R).Adj a b := by
      intro a b hab
      by_cases hr : rank R a ≤ rank R b
      · have hp := rank_pos hab
        have hidx : rank R a - 1 < rankBound R := by
          have := rank_lt_bound R a
          omega
        have he : (upGraph G R (rank R a - 1)).Adj a b :=
          (orientedGraph_adj_of_arc h _ hab).mpr ⟨by omega, hr⟩
        exact Or.inl ((Finset.le_sup (f := upGraph G R) (Finset.mem_range.mpr hidx)) he)
      · have he : (downGraph G R (rank R b)).Adj a b :=
          (orientedGraph_adj_of_arc h _ hab).mpr ⟨rfl, by omega⟩
        exact Or.inr ((Finset.le_sup (f := downGraph G R) (Finset.mem_range.mpr (rank_lt_bound R b))) he)
    rcases (h.adj_iff u v).mp huv with huv | hvu
    · exact harc huv
    · exact (harc hvu).symm

end OrientedProfile28
