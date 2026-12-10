import Submission.RtUsed

/-! Partial routes with a used graph and a disjoint reservation for each batch member. -/
namespace EG.Rt
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V I : Type*}

def load (S : Finset I) (x y : I → V) (v : V) : ℝ :=
  (S.filter fun j => x j = v ∨ y j = v).card

/-- A pending request reserves both tips. A processed one reserves its whole simple path. -/
def region {G : SimpleGraph V} {x y : I → V} (S : Finset I) (p : ∀ i, G.Walk (x i) (y i))
    (i : I) : Finset V := if i ∈ S then (p i).support.toFinset else {x i, y i}

structure Hyp [Fintype V] [Fintype I] (G : SimpleGraph V) (s M L : ℝ) (P : Finset V)
    (batch : I → ℕ) (x y : I → V) : Prop where
  exp : Expands G s
  sMin : 10^6 ≤ s
  sb : s ≤ Fintype.card V
  nonnegM : 0 ≤ M
  long : 1 ≤ L
  enough : 6 * Fintype.card V / s ≤ L
  budget : 10^6 * L * (M+s) ≤ s^2
  protect : P.card * s ≤ 64*M
  requests : (Fintype.card I : ℝ) ≤ M
  ends : ∀ i, x i ≠ y i ∧ x i ∉ P ∧ y i ∉ P
  tipload : ∀ v, load univ x y v ≤ s/64
  batchSize : ∀ k, ((univ.filter (fun i => batch i = k)).card : ℝ) ≤ 2 + M/Fintype.card V
  distinct : ∀ i j, i ≠ j → batch i = batch j → Disjoint ({x i, y i} : Finset V) {x j, y j}

structure Good {G : SimpleGraph V} (s L : ℝ) (P : Finset V) (batch : I → ℕ) {x y : I → V}
    (S : Finset I) (U : SimpleGraph V) (p : ∀ i, G.Walk (x i) (y i)) : Prop where
  path : ∀ j ∈ S, (p j).IsPath
  short : ∀ j ∈ S, ((p j).length : ℝ) ≤ L
  avoid : ∀ j ∈ S, Disjoint (p j).support.toFinset P
  separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (p i).edges.toFinset (p j).edges.toFinset
  regions : ∀ i j, i ≠ j → batch i = batch j → Disjoint (region S p i) (region S p j)
  covered : ∀ j ∈ S, ∀ e ∈ (p j).edges, e ∈ U.edgeSet
  edgeBound : edgeCount U ≤ S.card * L
  degBound : ∀ v, deg U v ≤ s/16 + 2 + load S x y v

structure JoinOK {G : SimpleGraph V} (s L : ℝ) (P : Finset V) (batch : I → ℕ) {x y : I → V}
    (S : Finset I) (U : SimpleGraph V) (p : ∀ i, G.Walk (x i) (y i)) (i : I)
    (q : G.Walk (x i) (y i)) : Prop where
  path : q.IsPath
  short : (q.length : ℝ) ≤ L
  avoid : Disjoint q.support.toFinset P
  unused : ∀ e ∈ q.edges, e ∉ U.edgeSet
  reserved : ∀ j, i ≠ j → batch i = batch j → Disjoint q.support.toFinset (region S p j)
  cool : ∀ v ∈ q.support, ¬ (x i = v ∨ y i = v) → deg U v < s/16

variable [Fintype V] [Fintype I] {G U : SimpleGraph V} {s M L : ℝ} {P : Finset V}
    {batch : I → ℕ} {x y : I → V} {S : Finset I} {p : ∀ i, G.Walk (x i) (y i)}

theorem Hyp.spos (H : Hyp G s M L P batch x y) : 0 < s := lt_of_lt_of_le (by norm_num) H.sMin

theorem Good.degree_cap (h : Good s L P batch S U p) (H : Hyp G s M L P batch x y) (v : V) :
    deg U v ≤ s/4 := by
  have hload : load S x y v ≤ load univ x y v := by
    unfold load
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ S))
  linarith only [hload, H.tipload v, H.sMin, h.degBound v]

end
end EG.Rt
