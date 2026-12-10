import Submission.SplitApexGraphPower
import Submission.SplitApexRationalDescent

/-!
# Actual finite balanced graphs at every rational increment

`realize β` recursively applies the literal split operation to the single
rooted edge, along the denominator-decreasing negative-CF word. It comes
with finite vertex types, nonempty independent roots, connectedness,
no isolated vertices, a specified proper Boolean coloring, and ALL-SUBSET
balance. Its exact reduced counts are `e = β.den` and
`a = β.den - β.num.natAbs`. No upper bound is asserted in this file.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.SplitApex
open SimpleGraph Finset RootedGraph AlgebraicLower.Union

/-- Finite structural certificate; upper bounds are deliberately NOT fields. -/
structure Witness where
  R : Type
  U : Type
  [finiteR : Fintype R]
  [finiteU : Fintype U]
  [nonemptyR : Nonempty R]
  [nonemptyU : Nonempty U]
  graph : SimpleGraph (R ⊕ U)
  color : graph.Coloring Bool
  rootsIndependent : RootsIndependent graph
  connected : graph.Connected
  balanced : Balanced graph
  nonroots_le_edges : Fintype.card U ≤ graph.edgeFinset.card
  coprime : (Fintype.card U).Coprime graph.edgeFinset.card

attribute [instance] Witness.finiteR Witness.finiteU Witness.nonemptyR Witness.nonemptyU

namespace Witness

def a (C : Witness) : ℕ := Fintype.card C.U
def e (C : Witness) : ℕ := C.graph.edgeFinset.card
def beta (C : Witness) : ℚ := 1 - (C.a : ℚ)/C.e

theorem a_positive (C : Witness) : 0 < C.a := Fintype.card_pos
theorem e_positive (C : Witness) : 0 < C.e := lt_of_lt_of_le C.a_positive C.nonroots_le_edges

theorem bipartite (C : Witness) : C.graph.IsBipartite := by simpa using C.color.colorable

theorem no_isolated (C : Witness) : ∀ v, ∃ w, C.graph.Adj v w := by
  let r : C.R := Classical.choice inferInstance
  let u : C.U := Classical.choice inferInstance
  let : Nontrivial (C.R ⊕ C.U) := ⟨⟨.inl r,.inr u,by simp⟩⟩
  exact C.connected.preconnected.exists_adj_of_nontrivial

theorem beta_range (C : Witness) : 0 ≤ C.beta ∧ C.beta < 1 := by
  have ha : (0 : ℚ) < C.a := by exact_mod_cast C.a_positive
  have he : (0 : ℚ) < C.e := by exact_mod_cast C.e_positive
  have hae : (C.a : ℚ) ≤ C.e := by exact_mod_cast C.nonroots_le_edges
  have hle := (div_le_one he).mpr hae
  have hp := div_pos ha he
  constructor <;> unfold beta <;> linarith

/-- Perform the actual operation, inheriting no upper assumption. -/
def grow (C : Witness) (n : ℕ) : Witness where
  R := Roots C.color
  U := Nonroots C.color n
  graph := split C.color n
  color := splitColor C.color n
  rootsIndependent := split_rootsIndependent C.color n C.rootsIndependent
  connected := split_connected C.color n C.connected
  balanced := split_balanced C.color n C.balanced
  nonroots_le_edges := by rw [split_edges_eq_nonroots_add]; omega
  coprime := by
    rw [split_edges_eq_nonroots_add,Nat.coprime_self_add_right,split_nonroot_count,
      Nat.coprime_add_mul_right_left]
    exact C.coprime

@[simp] theorem grow_a (C : Witness) (n : ℕ) : (C.grow n).a = C.a+n*C.e :=
  split_nonroot_count C.color n

@[simp] theorem grow_e (C : Witness) (n : ℕ) : (C.grow n).e = C.a+(n+1)*C.e := by
  change (split C.color n).edgeFinset.card = _
  rw [split_edge_count]
  exact Nat.add_comm _ _

@[simp] theorem grow_beta (C : Witness) (n : ℕ) :
    (C.grow n).beta = Rational.step n C.beta :=
  split_beta C.color n C.e_positive

theorem grow_strict_edges (C : Witness) (n : ℕ) : (C.grow n).a < (C.grow n).e := by
  rw [grow_a,grow_e]
  have := C.e_positive
  nlinarith

theorem beta_fraction (C : Witness) : C.beta = ((C.e-C.a : ℕ) : ℚ)/C.e := by
  unfold beta
  rw [Nat.cast_sub (show C.a ≤ C.e from C.nonroots_le_edges)]
  have he : (C.e : ℚ) ≠ 0 := by exact_mod_cast C.e_positive.ne'
  field_simp

/-- The unimodular count recurrence preserves coprimality, so there is NO
hidden scaling factor in the constructed graphs. -/
theorem reduced_counts (C : Witness) :
    C.e = C.beta.den ∧ C.a = C.beta.den - C.beta.num.natAbs := by
  have hcop : (C.e-C.a).Coprime C.e :=
    (Nat.coprime_self_sub_left C.nonroots_le_edges).mpr C.coprime
  have hd : (C.e : ℤ) > 0 := by exact_mod_cast C.e_positive
  have hn := Rat.num_div_eq_of_coprime (a := ((C.e-C.a : ℕ) : ℤ)) hd
    (by simpa using hcop)
  have hden := Rat.den_div_eq_of_coprime (a := ((C.e-C.a : ℕ) : ℤ)) hd
    (by simpa using hcop)
  have hn' : C.beta.num = ((C.e-C.a : ℕ) : ℤ) := by
    rw [beta_fraction]
    simpa only [Int.cast_natCast] using hn
  have hden' : C.beta.den = C.e := by
    rw [beta_fraction]
    apply Int.ofNat_inj.mp
    simpa only [Int.cast_natCast] using hden
  refine ⟨hden'.symm,?_⟩
  rw [hden',hn',Int.natAbs_natCast]
  exact (Nat.sub_sub_self (show C.a ≤ C.e from C.nonroots_le_edges)).symm

end Witness

/-- One edge, with exactly one endpoint rooted. -/
def seedGraph : SimpleGraph (Unit ⊕ Unit) := ⊤

def seedColor : seedGraph.Coloring Bool where
  toFun
    | .inl _ => false
    | .inr _ => true
  map_rel' := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all [seedGraph]

theorem seed_rootsIndependent : RootsIndependent seedGraph := by
  rintro ⟨⟩ ⟨⟩
  exact seedGraph.irrefl

theorem seed_edgeFinset : seedGraph.edgeFinset = {s(Sum.inl (),Sum.inr ())} := by
  ext z
  rcases z with ⟨⟨⟩ | ⟨⟩,⟨⟩ | ⟨⟩⟩ <;> simp [seedGraph]

@[simp] theorem seed_edges : seedGraph.edgeFinset.card = 1 := by rw [seed_edgeFinset]; simp

theorem seed_connected : seedGraph.Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl (),?_⟩
  rintro (⟨⟩ | ⟨⟩)
  · exact Reachable.rfl
  · exact (show seedGraph.Adj (.inl ()) (.inr ()) by simp [seedGraph]).reachable

theorem seed_balanced : Balanced seedGraph := by
  intro S
  by_cases h : S = ∅
  · simp [h]
  · have hS : S = univ := by
      ext u
      simp only [mem_univ,iff_true]
      obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr h
      simpa only [Subsingleton.elim v u] using hv
    rw [hS,incidentEdges_univ seedGraph seed_rootsIndependent]
    simp

/-- Starting certificate: `a=e=1`, `beta=0`. -/
def seed : Witness where
  R := Unit
  U := Unit
  graph := seedGraph
  color := seedColor
  rootsIndependent := seed_rootsIndependent
  connected := seed_connected
  balanced := seed_balanced
  nonroots_le_edges := by simp
  coprime := by simp

@[simp] theorem seed_a : seed.a = 1 := rfl
@[simp] theorem seed_e : seed.e = 1 := seed_edges
@[simp] theorem seed_beta : seed.beta = 0 := by simp [Witness.beta]

/-- A finite expression made only of the rooted-edge seed and split operations.
The head is the last step; each step uses the CURRENT child's proper color. -/
def build : List ℕ → Witness
  | [] => seed
  | n :: w => (build w).grow n

@[simp] theorem build_beta (w : List ℕ) : (build w).beta = Rational.eval w := by
  induction w with
  | nil => exact seed_beta
  | cons n w ih => simp only [build,Witness.grow_beta,Rational.eval,ih]

/-- Canonical graph certificate at an input rational. -/
def realize (β : ℚ) : Witness := build (Rational.word β)

theorem realize_beta (β : ℚ) (h0 : 0 ≤ β) (h1 : β < 1) : (realize β).beta = β := by
  rw [realize,build_beta,Rational.word_correct β h0 h1]

/-- Exact counts at Rat's actual reduced numerator/denominator. -/
theorem realize_counts (β : ℚ) (h0 : 0 ≤ β) (h1 : β < 1) :
    (realize β).e = β.den ∧ (realize β).a = β.den-β.num.natAbs := by
  simpa only [realize_beta β h0 h1] using (realize β).reduced_counts

theorem realize_strict_edges (β : ℚ) (h0 : 0 < β) (h1 : β < 1) :
    (realize β).a < (realize β).e := by
  unfold realize
  obtain ⟨n,w,hw⟩ := List.exists_cons_of_ne_nil (Rational.word_nonempty β h0 h1)
  rw [hw]
  exact (build w).grow_strict_edges n

/-- Unconditional finite balanced realization. Upper bounds remain a separate
logical obligation and cannot be read out of this certificate. -/
theorem rational_realization (β : ℚ) (h0 : 0 < β) (h1 : β < 1) :
    ∃ C : Witness, C.beta = β ∧ C.e = β.den ∧ C.a = β.den-β.num.natAbs ∧ C.a < C.e :=
  ⟨realize β,realize_beta β h0.le h1,(realize_counts β h0.le h1).1,
    (realize_counts β h0.le h1).2,realize_strict_edges β h0 h1⟩

end Erdos571.SplitApex
