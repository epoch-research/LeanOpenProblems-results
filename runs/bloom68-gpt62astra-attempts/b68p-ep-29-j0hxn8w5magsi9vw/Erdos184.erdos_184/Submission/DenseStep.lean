import Submission.Stage
import Submission.Select
import Submission.FoldBuild
import Submission.FoldParams
import Submission.Exceptional
import Submission.FoldLift
import Submission.Terminal
import Submission.ExpanderRoute

/-!
# The dense induction step

Route the exceptional payload first. Lift the packing of the folded child using the
remaining router, then recurse on just the residual returned by the terminal reduction.
Both routing ledgers come out of the internal edges, not out of either child budget.
-/

namespace EG184
open Finset SimpleGraph
universe u

/-- A sufficient absolute coefficient for the dense step of the order induction. -/
def denseC0 : ℕ := 100 * (selectorK + 100)

namespace DenseStep
open FoldParams Routing

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A P : Finset V} {R : ℕ}

open scoped Classical in
/-- The same oracle construction works before routing and after the exceptional job.
Only the missing vertices of `A` and the degree already spent are charged here. -/
private theorem portOracle (sel : DenseSelection G A P R)
    (s : Inputs (Fintype.card V) R A.card P.card) (L : FoldBuild.Child G A P R)
    (T : SimpleGraph V) (deg : ∀ x, T.degree x ≤ d (Fintype.card V) R) :
    ShortPathOracle (G \ T) L.D (h R) (F (Fintype.card V) R) (Δ (Fintype.card V) R) := by
  classical
  let n := Fintype.card V
  have lost : A \ L.D ⊆ L.Z := by
    intro x hx
    obtain ⟨ha, hnot⟩ := mem_sdiff.mp hx
    by_contra hz
    exact hnot (L.mem_D.mpr ⟨ha, hz⟩)
  have ex : CutExpands (G \ T) L.D (FoldParams.u n R - ((A \ L.D).card + d n R)) :=
    ExpanderRoute.cut_after_deletions sel.inner L.D_subset (ExpanderRoute.degree_budget T deg)
  have cut := ex.mono (s.after_deletions ((card_le_card lost).trans L.Z_card) le_rfl)
  intro x y
  exact ExpanderRoute.shortPathOracle_of_bounds cut s.v_pos (s.length_of_le (card_le_univ L.D))
    le_rfl le_rfl (x := x) (y := y)

/-- Move two disjoint subfamilies of the internal column to the exceptional and
ordinary columns. This preserves both coverage and the disjointness needed by `Packs.union`. -/
private theorem redistribute {α : Type*} [DecidableEq α] {g i j e p u₁ u₂ : Finset α}
    (inv : FoldBuild.Inventory g i j e p) (inside : u₁ ∪ u₂ ⊆ i) (sep : Disjoint u₁ u₂) :
    FoldBuild.Inventory g (i \ (u₁ ∪ u₂)) (j ∪ u₂) (e ∪ u₁) p := by
  have h₁ : u₁ ⊆ i := subset_union_left.trans inside
  have h₂ : u₂ ⊆ i := subset_union_right.trans inside
  have rest : i \ (u₁ ∪ u₂) ⊆ i := sdiff_subset
  have eqn : i \ (u₁ ∪ u₂) ∪ (j ∪ u₂) ∪ (e ∪ u₁) = i ∪ j ∪ e := calc
    _ = (i \ (u₁ ∪ u₂) ∪ (u₁ ∪ u₂)) ∪ j ∪ e := by ac_rfl
    _ = _ := by rw [sdiff_union_of_subset inside]
  refine ⟨by rw [eqn, inv.eq_union], ?_, ?_, by rw [eqn]; exact inv.disjoint_paid⟩
  · exact Finset.disjoint_union_right.mpr ⟨inv.disjoint_ord.mono_left rest,
      disjoint_sdiff_self_left.mono_right subset_union_right⟩
  · apply Finset.disjoint_union_right.mpr
    refine ⟨inv.disjoint_exc.mono_left (union_subset (rest.trans subset_union_left)
      (union_subset subset_union_right (h₂.trans subset_union_left))), ?_⟩
    exact Finset.disjoint_union_left.mpr ⟨disjoint_sdiff_self_left.mono_right subset_union_left,
      Finset.disjoint_union_left.mpr ⟨inv.disjoint_ord.symm.mono_right h₁, sep.symm⟩⟩

omit [Fintype V] in
/-- Undo induction of the vertex type. The image is precisely the internal ambient
edges of the graph, including when the selected vertices have isolates. -/
private theorem packs_edgesWithin (H : SimpleGraph V) (P : Finset V)
    [Fintype (H.induce (P : Set V)).edgeSet] {k : ℕ}
    (hp : Packs (H.induce (P : Set V)).edgeFinset k) : Packs (edgesWithin H P) k := by
  let f := Function.Embedding.subtype (· ∈ (P : Set V))
  have eqn : (H.induce (P : Set V)).edgeFinset.map f.sym2Map = edgesWithin H P := by
    ext e
    constructor
    · rintro he
      obtain ⟨z, hz, rfl⟩ := mem_map.mp he
      induction z using Sym2.inductionOn with | _ x y =>
      exact mk_mem_edgesWithin.mpr ⟨x.property, y.property, mem_edgeFinset.mp hz⟩
    · intro he
      induction e using Sym2.inductionOn with | _ x y =>
      obtain ⟨hx, hy, ha⟩ := mk_mem_edgesWithin.mp he
      exact mem_map.mpr ⟨s(⟨x,hx⟩, ⟨y,hy⟩), mem_edgeFinset.mpr ha, rfl⟩
  exact eqn ▸ hp.map f

open scoped Classical in
private theorem edgesWithin_sdiff (G U : SimpleGraph V) (P : Finset V) :
    edgesWithin (G \ U) P = edgesWithin G P \ U.edgeFinset := by
  ext e
  simp [edgesWithin, and_assoc]

open scoped Classical in
/-- Use the retained expansion on the actual subtype `P`. Only `pieceGraph W S`
recurses: the terminal theorem already pays for the exact complement of `S`. -/
private theorem terminal_packing {C : ℚ} (sel : DenseSelection G A P R)
    (s : Inputs (Fintype.card V) R A.card P.card) (ih : Smaller.{u} C (Fintype.card V))
    (U : SimpleGraph V) [∀ x, Fintype (U.neighborSet x)] (hle : U ≤ G) (hsupp : ∀ {x y}, U.Adj x y → x ∈ A)
    (deg : ∀ x, U.degree x ≤ d (Fintype.card V) R + d (Fintype.card V) R) :
    ∃ w k : ℕ, 100*w ≤ A.card ∧ Packs (edgesWithin G P \ U.edgeFinset) (12*P.card + k) ∧
      (k : ℚ) ≤ C * orderPotential w := by
  classical
  let H : SimpleGraph P := (G \ U).induce (P : Set V)
  obtain ⟨v, power, cut⟩ := sel.retained_exponent U hle hsupp
    (ExpanderRoute.degree_budget U deg) s.retention
  have cert : Pools.Expands19_20 H := Pools.expands19_20_of_cutExpands H
    (by simpa only [Fintype.card_coe] using (Nat.pow_le_pow_left (card_le_univ P) 19).trans power)
    cut.induce
  have cutoff : 10000^100 ≤ Fintype.card P := by
    rw [Fintype.card_coe]; exact s.terminal_cutoff (card_le_card sel.subset)
  obtain ⟨W, S, real, supp, size, paid⟩ := Terminal.exists_reduction_large H cutoff cert
  rw [Fintype.card_coe] at size paid
  have small := s.leftover_mul size
  have lt_parent : Fintype.card W < Fintype.card V := by
    rw [Fintype.card_coe]
    have := s.le_order
    have := s.large_R.trans s.R_le_a
    omega
  obtain ⟨k, child, bound⟩ := ih (pieceGraph W S) lt_parent
  rw [Fintype.card_coe] at bound
  have full : Packs H.edgeFinset (12*P.card + k) := paid.sdiff_union (child.of_pieceGraph supp
    (fun _ he => H.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (real he)))) real
  exact ⟨W.card, k, small, edgesWithin_sdiff G U P ▸ packs_edgesWithin (G \ U) P full, bound⟩

/-- The child saves at least `a/2` potential and the terminal residual needs at
most `2*a/100`. Reserve `a/4` for all the nonrecursive charges. -/
private theorem budget {C : ℚ} (hC : (denseC0 : ℚ) ≤ C) {n l w a p e c j k : ℕ}
    (room : 2*l + a ≤ 2*n) (small : 100*w ≤ a) (growth : p ≤ selectorK*a)
    (he : e ≤ 12*a) (hc : c ≤ a) (bj : (j : ℚ) ≤ C * orderPotential w)
    (bk : (k : ℚ) ≤ C * orderPotential l) :
    ((12*p + j + k + e + c : ℕ) : ℚ) ≤ C * orderPotential n := by
  have gap : (a : ℚ)/4 ≤ orderPotential n - orderPotential l - orderPotential w := by
    have hr : 2*(l : ℚ) + a ≤ 2*n := by exact_mod_cast room
    have hs : 100*(w : ℚ) ≤ a := by exact_mod_cast small
    have hl : l ≤ n := by omega
    linarith only [orderPotential_gap hl, orderPotential_le w, hr, hs, Nat.cast_nonneg (α := ℚ) a]
  have costs : 12*p + e + c ≤ (12*selectorK + 13)*a := calc
    _ ≤ 12*(selectorK*a) + 12*a + a := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 growth) he) hc
    _ = _ := by ring
  have rate : 4*(12*(selectorK : ℚ) + 13) ≤ C := by
    apply le_trans _ hC
    exact_mod_cast (show 4*(12*selectorK + 13) ≤ denseC0 by unfold denseC0; omega)
  have paid : 12*(p : ℚ) + e + c ≤ C * (orderPotential n - orderPotential l - orderPotential w) := calc
    _ ≤ (12*(selectorK : ℚ) + 13)*a := by exact_mod_cast costs
    _ = (4*(12*(selectorK : ℚ) + 13)) * ((a : ℚ)/4) := by ring
    _ ≤ _ := mul_le_mul rate gap (by positivity) ((Nat.cast_nonneg _).trans hC)
  rw [mul_sub, mul_sub] at paid
  push_cast
  linarith only [paid, bj, bk]

/-- Integrate both recursions for a fixed selector. In particular the lift on `L.H`
uses a fresh oracle on `G \ U₁`, so the two sets of committed physical edges are disjoint. -/
private theorem selected {C : ℚ} (hC : (denseC0 : ℚ) ≤ C) (sel : DenseSelection G A P R)
    (large : 2^64 ≤ selectorEll (Fintype.card V)) (ih : Smaller.{u} C (Fintype.card V)) :
    Within C G := by
  classical
  let n := Fintype.card V
  let s := sel.foldParams large
  let L := sel.foldBuild
  have room : 2*Fintype.card L.W + A.card ≤ 2*n := by
    rw [L.room]; exact s.child_room L.Z_card L.D_card
  have lt_parent : Fintype.card L.W < n := by
    rw [L.room]; exact s.child_lt L.Z_card L.D_card
  obtain ⟨k, child, bk⟩ := ih L.H lt_parent

  have oracle₀ : ShortPathOracle G L.D (h R) (F n R) (Δ n R) := by
    have init : ShortPathOracle (G \ (⊥ : SimpleGraph V)) L.D (h R) (F n R) (Δ n R) :=
      portOracle sel s L _ (fun x => by simp [SimpleGraph.degree])
    rwa [sdiff_bot] at init
  have hx : L.X.card ≤ zmax n R := L.X_card.trans L.Z_card
  obtain ⟨U₁, h₁, supp₁, deg₁, _, exc⟩ := Exceptional.exists_packs L.E_bipartite oracle₀
    s.b_pos (exceptional_load hx) s.degree (s.exceptional_bans hx)
  have image_pack : Packs (L.J.edgeFinset.image (Sym2.map L.f)) k := by
    rw [← L.child_edges]
    convert! child using 1
    ext e; simp only [mem_edgeFinset]
  obtain ⟨U₂, h₂, supp₂, deg₂, ord⟩ := L.model.lift_packs image_pack
    (portOracle sel s L U₁ deg₁) s.b_pos s.ordinary_degree s.ordinary_bans

  let U := U₁ ⊔ U₂
  have sub : U ≤ G := sup_le h₁ (h₂.trans sdiff_le)
  have supp : ∀ {x y}, U.Adj x y → x ∈ A := fun ha =>
    L.D_subset (Or.elim ha (fun h₁ => supp₁ h₁) (fun h₂ => supp₂ h₂))
  have deg (x : V) : U.degree x ≤ d n R + d n R := calc
    _ = (U₁.neighborFinset x ∪ U₂.neighborFinset x).card := by simp only [U, SimpleGraph.degree, neighborFinset_sup]
    _ ≤ U₁.degree x + U₂.degree x := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (deg₁ x) ((deg₂ x).trans (ordinary_degree_le_d n R))
  obtain ⟨w, j, small, internal, bj⟩ := terminal_packing sel s ih U sub supp deg

  have inside : U₁.edgeFinset ∪ U₂.edgeFinset ⊆ edgesWithin G P := by
    rw [← edgeFinset_sup, ← FoldBuild.inside_edgeFinset]
    apply edgeFinset_mono
    intro x y hxy
    exact ⟨sub hxy, Or.inl ⟨sel.subset (supp hxy), sel.subset (supp hxy.symm)⟩⟩
  have sep : Disjoint U₁.edgeFinset U₂.edgeFinset :=
    disjoint_edgeFinset.mpr (disjoint_sdiff_self_right.mono_right h₂)
  have inv := redistribute L.inventory inside sep
  have pi : Packs (edgesWithin G P \ (U₁.edgeFinset ∪ U₂.edgeFinset)) (12*P.card + j) := by
    simpa only [U, edgeFinset_sup] using internal
  have pack := ((pi.union ord inv.disjoint_ord).union exc inv.disjoint_exc).union L.paid inv.disjoint_paid
  refine ⟨_, inv.eq_union.symm ▸ pack, budget hC room small s.growth ?_ (s.cycles_le L.charge) bj bk⟩
  have hd : L.D.card ≤ A.card := card_le_card L.D_subset
  have hz : zmax n R ≤ A.card := by
    have hr : 2 * (zmax n R + m n R) ≤ A.card := s.room
    omega
  have := hx.trans hz
  omega

end DenseStep

/-- The large dense case of the order induction. The edge count may use the caller's
finite enumeration; the two invocations of `ih` are on vertex types in universe `u`. -/
theorem within_dense {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {C : ℚ} (hC : (denseC0 : ℚ) ≤ C) (large : 2^64 ≤ selectorEll (Fintype.card V))
    (dense : (Fintype.card V)^2 < G.edgeFinset.card * (selectorEll (Fintype.card V))^32)
    (ih : Smaller.{u} C (Fintype.card V)) : Within C G := by
  obtain ⟨A, P, R, sel⟩ := exists_dense_selection G large dense
  exact DenseStep.selected hC sel large ih

end EG184
