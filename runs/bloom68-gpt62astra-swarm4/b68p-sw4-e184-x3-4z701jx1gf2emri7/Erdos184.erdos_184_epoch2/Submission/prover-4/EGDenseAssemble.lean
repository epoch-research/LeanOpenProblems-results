import Submission.EGCore
import Submission.EGSchedule
import Submission.EGTrim

/-!
# Assembling a dense-graph decomposition from a routing oracle

Only the monochromatic graph needs an input path partition. The paths need no
bound on their endpoint loads. The other input is an edge-partition bound for
bipartite subgraphs, expressed using an ordinary Boolean two-coloring.
-/

namespace Erdos184.EG
open EGRoute Finset SimpleGraph
universe u
variable {V : Type u}

/-- The spanning monochromatic subgraph. -/
def monoGraph (G : SimpleGraph V) (c : V → Fin 4) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ c a = c b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

open scoped Classical in
/-- An exact edge partition by a linearly bounded number of simple paths. -/
def PathBound [Fintype V] (H : SimpleGraph V) : Prop :=
  ∃ h ≤ 10 * Fintype.card V, ∃ (x y : Fin h → V) (P : (i : Fin h) → RPath H (x i) (y i)),
    (Pairwise fun i j ↦ Disjoint (Schedule.edges (P i).verts) (Schedule.edges (P j).verts)) ∧
    univ.biUnion (fun i ↦ Schedule.edges (P i).verts) = H.edgeFinset

open scoped Classical in
/-- A linear piece bound for every two-colored bipartite subgraph. -/
def BipBound [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (K : SimpleGraph V), K ≤ G → ∀ (b : V → Bool),
    (∀ ⦃u v⦄, K.Adj u v → b u ≠ b v) → Admits K.edgeFinset (3 * Fintype.card V)

/-- Recover the interior of a list path with two distinct endpoints. -/
private theorem split_path {H : SimpleGraph V} {x y : V} (p : RPath H x y) (hxy : x ≠ y) :
    ∃ l : List V, p.verts = (x :: l) ++ [y] := by
  have hh := List.cons_head?_tail p.head_eq
  obtain ht | ⟨l, b, ht⟩ := List.eq_nil_or_concat' p.verts.tail
  · rw [ht] at hh
    have he := p.last_eq
    rw [← hh] at he
    exact (hxy (by simpa using he)).elim
  · rw [ht] at hh
    have he := p.last_eq
    rw [← hh] at he
    change ((x :: l) ++ [b]).getLast? = some y at he
    have hby : b = y := by simpa only [List.getLast?_concat, Option.some.injEq] using he
    exact ⟨l, hby ▸ hh.symm⟩

/-- A monochromatic path stays in the color class of its first vertex. -/
private theorem path_color {G : SimpleGraph V} {c : V → Fin 4} {x y : V}
    (p : RPath (monoGraph G c) x y) {v : V} (hv : v ∈ p.verts) : c v = c x := by
  let R := fun a b : V ↦ c a = c b
  let : Trans R R R := ⟨Eq.trans⟩
  have hc : p.verts.IsChain R := p.chain.imp fun _ _ h ↦ h.2
  have hh := List.cons_head?_tail p.head_eq
  rw [← hh] at hv hc
  rcases List.mem_cons.mp hv with rfl | hv
  · rfl
  · exact (hc.rel_cons hv).symm

open scoped Classical in
private theorem edges_step (x y : V) (l : List V) :
    Schedule.edges (x :: y :: l) = insert s(x,y) (Schedule.edges (y :: l)) := by
  classical simp [Schedule.edges]

open scoped Classical in
/-- Split a walk's edges at a vertex shared by its two consecutive subwalks. -/
private theorem edges_splice (l : List V) (y : V) (r : List V) :
    Schedule.edges (l ++ y :: r) = Schedule.edges (l ++ [y]) ∪ Schedule.edges (y :: r) := by
  induction l with
  | nil => simp [Schedule.edges]
  | cons a l ih =>
    cases l with
    | nil => simp [Schedule.edges]
    | cons b l => simp only [List.cons_append, edges_step] at ih ⊢; rw [ih, insert_union]

open scoped Classical in
/-- A retained monochromatic path and its certified return route give one simple cycle. -/
theorem isPiece_mono_route {G : SimpleGraph V} {c : V → Fin 4} {x y : V} {T : ℕ}
    (p : RPath (monoGraph G c) x y) (q : RPath G y x) (hxy : x ≠ y)
    (hq : Schedule.RouteOK T c ∅ ∅ q) : IsPiece (Schedule.edges p.verts ∪ Schedule.edges q.verts) := by
  obtain ⟨l, hp⟩ := split_path p hxy
  obtain ⟨r, hr⟩ := split_path q hxy.symm
  have hy : y ∈ p.verts := by simp [hp]
  have hn := q.nodup
  rw [hr, List.cons_append, List.nodup_cons, List.nodup_append] at hn
  have hi (v : V) (hv : v ∈ r) : c v ≠ c x := by
    apply (hq.interior v ?_).2
    apply Schedule.mem_internal.mpr
    refine ⟨by simp [hr, hv], ?_, ?_⟩
    · rintro rfl; exact hn.1 (List.mem_append_left _ hv)
    · exact hn.2.2.2 v hv x (by simp)
  have hrne : r ≠ [] := by
    rintro rfl
    have hc := hq.hetero
    rw [hr] at hc
    exact hc.rel (path_color p hy)
  refine Or.inr ⟨p.verts ++ r, List.nodup_append.mpr ⟨p.nodup, hn.2.1, ?_⟩, ?_, ?_⟩
  · rintro a ha b hb rfl
    exact hi a hb (path_color p ha)
  · have hrlen : 0 < r.length := List.length_pos_iff.mpr hrne
    simp [hp]; omega
  · change Schedule.edges ((p.verts ++ r) ++ (p.verts ++ r).take 1) = _
    simpa [hp, hr, List.append_assoc] using edges_splice (x :: l) y (r ++ [x])

private theorem piece_admits {A : Edges V} (ha : IsPiece A) : Admits A 1 := by
  classical
  exact ⟨{A}, by simpa using ha, by simp [Partitions], by simp⟩

open scoped Classical in
private theorem join_admits {A B : Edges V} {k l : ℕ} (hd : Disjoint A B)
    (ha : Admits A k) (hb : Admits B l) : Admits (A ∪ B) (k + l) := by
  obtain ⟨D, hp, ⟨hd₁, hu₁⟩, hc₁⟩ := ha
  obtain ⟨F, hq, ⟨hd₂, hu₂⟩, hc₂⟩ := hb
  have cross {a b} (h : a ∈ D) (h' : b ∈ F) : Disjoint a b := by
    apply hd.mono
    · rw [← hu₁]; exact subset_biUnion_of_mem id h
    · rw [← hu₂]; exact subset_biUnion_of_mem id h'
  refine ⟨D ∪ F, fun a h ↦ (mem_union.mp h).elim (hp a) (hq a), ⟨?_, ?_⟩,
    (card_union_le D F).trans (Nat.add_le_add hc₁ hc₂)⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hd₁ ha hb hab
    · exact cross ha hb
    · exact (cross hb ha).symm
    · exact hd₂ ha hb hab
  · rw [union_biUnion, hu₁, hu₂]

open scoped Classical in
private theorem family_admits {ι : Type*} (s : Finset ι) (A : ι → Edges V) {k : ℕ}
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j)) (ha : ∀ i, Admits (A i) k) :
    Admits (s.biUnion A) (s.card * k) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [Partitions], by simp⟩
  | @insert i s hi ih =>
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    refine join_admits ((disjoint_biUnion_right ..).mpr ?_) (ha i) ih
    exact fun j hj ↦ hd (fun h ↦ hi (h ▸ hj))

private theorem singles_admit (E : Edges V) : Admits E E.card := by
  classical
  have h := family_admits E (fun e ↦ {e}) (k := 1) (fun i j hij ↦ by simpa using hij)
    (fun e ↦ piece_admits (Or.inl (card_singleton e)))
  simpa only [biUnion_singleton_eq_self, Nat.mul_one] using h

open scoped Classical in
/-- Pay separately for the six possible unordered pairs of distinct colors. -/
private theorem pay_heterochromatic [Fintype V] (G : SimpleGraph V) (c : V → Fin 4)
    (hb : BipBound G) (R : Edges V) (hR : R ⊆ G.edgeFinset)
    (hc : ∀ u v, s(u,v) ∈ R → c u ≠ c v) : Admits R (18 * Fintype.card V) := by
  let I := {p : Sym2 (Fin 4) // ¬p.IsDiag}
  let bucket (p : I) := R.filter (fun e ↦ Sym2.map c e = p.val)
  have hsub (p : I) : bucket p ⊆ G.edgeFinset := (filter_subset ..).trans hR
  have hd : Pairwise fun i j ↦ Disjoint (bucket i) (bucket j) := by
    intro i j hij
    exact disjoint_left.mpr fun {_} he hf ↦ hij (Subtype.ext
      ((mem_filter.mp he).2.symm.trans (mem_filter.mp hf).2))
  have hcover : univ.biUnion bucket = R := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩; exact (mem_filter.mp hp).1
    · induction e using Sym2.ind with
      | h u v =>
        intro he
        exact ⟨⟨s(c u,c v), fun h ↦ hc u v he (Sym2.mk_isDiag_iff.mp h)⟩,
          mem_filter.mpr ⟨he, rfl⟩⟩
  have hpay (p : I) : Admits (bucket p) (3 * Fintype.card V) := by
    let K := fromEdgeSet (bucket p : Set (Sym2 V))
    have heq (inst : Fintype K.edgeSet) : @edgeFinset V K inst = bucket p := by
      ext e
      rw [mem_edgeFinset, edgeSet_fromEdgeSet]
      exact ⟨And.left, fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeFinset (hsub p he)⟩⟩
    have hle : K ≤ G := fun _ _ h ↦ mem_edgeFinset.mp (hsub p h.1)
    obtain ⟨⟨i, j⟩, hij⟩ := Sym2.mk_surjective p.val
    let b (v : V) := decide (c v = i)
    have hcolor : ∀ ⦃u v⦄, K.Adj u v → b u ≠ b v := by
      intro u v huv
      have hm : s(u,v) ∈ bucket p := huv.1
      obtain ⟨hr, hm'⟩ := mem_filter.mp hm
      have hne := hc u v hr
      rcases Sym2.eq_iff.mp (hm'.trans hij.symm) with ⟨hu, _⟩ | ⟨_, hv⟩
      · have hv : c v ≠ i := fun e ↦ hne (hu.trans e.symm)
        simp [b, hu, hv]
      · have hu : c u ≠ i := fun e ↦ hne (e.trans hv.symm)
        simp [b, hu, hv]
    have hp := hb K hle b hcolor
    rwa [heq] at hp
  have hcard : Fintype.card I = 6 := by
    rw [show Fintype.card I = _ from Sym2.card_subtype_not_diag]; decide
  have h := family_admits univ bucket hd hpay
  rwa [hcover, card_univ, hcard, ← Nat.mul_assoc] at h

private theorem trim_edges_eq [Fintype V] (l : List V) : Trim.edges l = Schedule.edges l := by
  classical rw [Trim.edges_eq_zipWith, Schedule.edges_eq_zipWith]

private theorem trim_budgets {n h T : ℕ} (hT : 100 ≤ T) (hn : n ≤ T ^ 100) (hh : h ≤ 10 * n) :
    h ≤ T ^ 101 ∧ (2 * h).sqrt + 1 ≤ T ^ 52 := by
  have h₀ : 0 < T := by omega
  constructor
  · calc h ≤ 10 * T ^ 100 := by omega
         _ ≤ T * T ^ 100 := Nat.mul_le_mul_right _ (by omega)
         _ = T ^ 101 := (pow_succ' T 100).symm
  · apply Nat.sqrt_lt'.mpr
    calc 2 * h ≤ 20 * T ^ 100 := by omega
         _ < T * T ^ 100 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos h₀ _)
         _ = T ^ 101 := (pow_succ' T 100).symm
         _ ≤ T ^ (52 * 2) := Nat.pow_le_pow_right h₀ (by decide)
         _ = (T ^ 52) ^ 2 := pow_mul T 52 2

/-- Raising the piece budget does not change the witnessing partition. -/
private theorem relax_admits {E : Edges V} {k l : ℕ} (h : Admits E k) (hl : k ≤ l) : Admits E l := by
  obtain ⟨D, hp, hd, hk⟩ := h
  exact ⟨D, hp, hd, hk.trans hl⟩

open scoped Classical in
/-- Finset bookkeeping: close the monochromatic rows, add the peeled edges,
then partition precisely the part of the graph not yet paid for. -/
private theorem assemble_rows [Fintype V] {ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (c : V → Fin 4) (S : Edges V) (M Q : ι → Edges V)
    (hcover : S ∪ univ.biUnion M = (monoGraph G c).edgeFinset)
    (hsm : Disjoint S (univ.biUnion M)) (hm : Pairwise fun i j ↦ Disjoint (M i) (M j))
    (hq : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (hsep : ∀ i, Disjoint (monoGraph G c).edgeFinset (Q i)) (hqG : ∀ i, Q i ⊆ G.edgeFinset)
    (hpiece : ∀ i, IsPiece (M i ∪ Q i)) (hb : BipBound G) :
    Admits G.edgeFinset (S.card + Fintype.card ι + 18 * Fintype.card V) := by
  let W (i : ι) := M i ∪ Q i
  let U := S ∪ univ.biUnion W
  have hS : S ⊆ (monoGraph G c).edgeFinset := hcover ▸ subset_union_left
  have hM (i : ι) : M i ⊆ (monoGraph G c).edgeFinset := by
    rw [← hcover]; exact (subset_biUnion_of_mem M (mem_univ i)).trans subset_union_right
  have cross (i j : ι) : Disjoint (M i) (Q j) := (hsep j).mono_left (hM i)
  have hd : Pairwise fun i j ↦ Disjoint (W i) (W j) := by
    intro i j hij
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hm hij, cross i j⟩,
      disjoint_union_right.mpr ⟨(cross j i).symm, hq hij⟩⟩
  have hsW : Disjoint S (univ.biUnion W) := by
    apply (disjoint_biUnion_right ..).mpr
    intro i _
    exact disjoint_union_right.mpr ⟨hsm.mono_right (subset_biUnion_of_mem M (mem_univ i)),
      (hsep i).mono_left hS⟩
  have hU : Admits U (S.card + Fintype.card ι) := by
    apply join_admits hsW (singles_admit S)
    simpa only [card_univ, Nat.mul_one] using
      family_admits univ W hd (fun i ↦ piece_admits (hpiece i))
  have hMG : (monoGraph G c).edgeFinset ⊆ G.edgeFinset :=
    edgeFinset_mono (show monoGraph G c ≤ G from fun _ _ h ↦ h.1)
  have hUG : U ⊆ G.edgeFinset := union_subset (hS.trans hMG) (biUnion_subset.mpr
    fun i _ ↦ union_subset ((hM i).trans hMG) (hqG i))
  have hMU : (monoGraph G c).edgeFinset ⊆ U := by
    rw [← hcover]; exact union_subset_union_right (biUnion_mono fun _ _ ↦ subset_union_left)
  have hR := pay_heterochromatic G c hb (G.edgeFinset \ U) sdiff_subset (by
    intro u v he hsame
    obtain ⟨hG, hnot⟩ := mem_sdiff.mp he
    exact hnot (hMU (mem_edgeFinset.mpr (show (monoGraph G c).Adj u v from
      ⟨mem_edgeFinset.mp hG, hsame⟩))))
  simpa only [union_sdiff_of_subset hUG] using join_admits sdiff_disjoint.symm hU hR

open scoped Classical in
/-- The explicit accounting bound: at most `30n` monochromatic/closed pieces and
at most `18n` pieces in the six residual two-color graphs. -/
theorem dense_assemble_48 [Fintype V] (G : SimpleGraph V) {T : ℕ} (hT : 100 ≤ T)
    (hn : Fintype.card V ≤ T ^ 100) (c : V → Fin 4) (oracle : Schedule.RouteOracle G T c)
    (hp : PathBound (monoGraph G c)) (hb : BipBound G) :
    Admits G.edgeFinset (48 * Fintype.card V) := by
  obtain ⟨h, hh, x, y, P, hd, hcover⟩ := hp
  obtain ⟨hnum, hr⟩ := trim_budgets hT hn hh
  obtain ⟨O⟩ := Trim.exists_trim_sqrt P (by simpa only [trim_edges_eq] using hd)
  have hkeep : Fintype.card O.keep ≤ h := by simpa only [Fintype.card_coe] using O.keep_card_le
  have hcolor (j : O.keep) : c (O.src j) = c (O.dst j) :=
    (path_color (O.path j) (List.mem_of_getLast? (O.path j).last_eq)).symm
  obtain ⟨A⟩ := Schedule.exists_schedule_finite G hT (hkeep.trans hnum) c O.src O.dst
    O.nontrivial hcolor (fun v ↦ (O.endpoint_bound v).trans hr) oracle
  let M (i : O.keep) := Schedule.edges (O.path i).verts
  let Q (i : O.keep) := Schedule.edges (A.path i).verts
  have heq : O.singles ∪ univ.biUnion M = (monoGraph G c).edgeFinset := by
    refine Eq.trans ?_ hcover
    simpa only [Trim.familyEdges, trim_edges_eq, M] using O.partition
  have hsep (i : O.keep) : Disjoint (monoGraph G c).edgeFinset (Q i) := by
    apply Finset.disjoint_left.mpr
    intro e he hq
    induction e using Sym2.ind with
    | h a b => exact (A.ok i).edge_color a b hq ((mem_edgeFinset.mp he : (monoGraph G c).Adj a b).2)
  have hpaid := assemble_rows G c O.singles M Q heq
    (by simpa only [Trim.familyEdges, trim_edges_eq, M] using O.singles_disjoint)
    (by simpa only [trim_edges_eq, M] using O.path_disjoint) A.disjoint hsep
    (fun i ↦ Schedule.edges_subset_graph (A.path i).chain)
    (fun i ↦ isPiece_mono_route (O.path i) (A.path i) (O.nontrivial i) (A.ok i)) hb
  exact relax_admits hpaid (by have := O.singles_bound; omega)

open scoped Classical in
/-- Conditional dense assembly, stated with a round uniform constant. -/
theorem dense_assemble [Fintype V] (G : SimpleGraph V) {T : ℕ} (hT : 100 ≤ T)
    (hn : Fintype.card V ≤ T ^ 100) (c : V → Fin 4) (oracle : Schedule.RouteOracle G T c)
    (hp : PathBound (monoGraph G c)) (hb : BipBound G) :
    Admits G.edgeFinset (100 * Fintype.card V) :=
  relax_admits (dense_assemble_48 G hT hn c oracle hp hb) (by omega)

open scoped Classical in
/-- A partition stated using mathlib's simple walks supplies the list-path input. -/
theorem pathBound_of_walks [Fintype V] (H : SimpleGraph V) {h : ℕ} (hh : h ≤ 10 * Fintype.card V)
    (x y : Fin h → V) (w : (i : Fin h) → H.Walk (x i) (y i)) (hw : ∀ i, (w i).IsPath)
    (hd : Pairwise fun i j ↦ Disjoint (w i).edges.toFinset (w j).edges.toFinset)
    (hU : univ.biUnion (fun i ↦ (w i).edges.toFinset) = H.edgeFinset) : PathBound H := by
  let P (i : Fin h) := Trim.ofWalk (w i) (hw i)
  have he (i) : Schedule.edges (P i).verts = (w i).edges.toFinset := by
    change Schedule.edges (w i).support = _
    rw [Schedule.edges_eq_zipWith, ← Trim.edges_eq_zipWith, Trim.edges_support]
  exact ⟨h, hh, x, y, P, fun i j hij ↦ by simpa only [he] using hd hij, by simpa only [he] using hU⟩

/-- Convert a supported two-color cost bound (e.g. `Erdos184.Bip.bip_cost` in
`Submission.BipCost`) to the graph form needed by `dense_assemble`. -/
theorem bipBound_of_supported_cost [Fintype V] (G : SimpleGraph V)
    (bound : ∀ (S : Finset V) (E : Edges V), Supported E S → ∀ (b : V → Bool),
      (∀ {u v}, s(u,v) ∈ E → b u ≠ b v) → cost E ≤ 2 * S.card) : BipBound G := by
  classical
  have best (E : Edges V) : Admits E (cost E) :=
    Nat.sInf_mem (s := {k | Admits E k}) ⟨E.card, singles_admit E⟩
  intro K _ b hb
  have hc := bound univ K.edgeFinset (fun _ _ _ _ ↦ mem_univ _) b
    (fun he ↦ hb (mem_edgeFinset.mp he))
  rw [card_univ] at hc
  exact relax_admits (best _) (by omega)

end Erdos184.EG
