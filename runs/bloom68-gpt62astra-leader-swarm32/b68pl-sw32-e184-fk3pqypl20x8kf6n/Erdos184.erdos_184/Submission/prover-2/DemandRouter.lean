import FormalConjecturesUtil

/-!
# Greedy assignment of edge-disjoint routes

The core counting argument is stated for finite option families with sets of
resources (edges), points (vertices) and bounded incidence (two for a path).
This permits imposing extra requirements on the paths such as membership in a
reservoir while reusing the same congestion argument.
-/

namespace Erdos184.DemandRouting

open Finset
set_option linter.unusedSectionVars false
open scoped BigOperators Classical

variable {I V E B : Type*} [Fintype I] [Fintype V]

/-- The number of indices of `S` whose sets contain `v`. -/
noncomputable def hits (S : Finset I) (A : I → Finset V) (v : V) : ℕ :=
  (S.filter fun i ↦ v ∈ A i).card

theorem hits_le_of_subset {S T : Finset I} {A A' : I → Finset V} {v : V}
    (h : ∀ i ∈ S, v ∈ A i → i ∈ T ∧ v ∈ A' i) : hits S A v ≤ hits T A' v := by
  apply Finset.card_le_card
  simp only [Finset.subset_iff, Finset.mem_filter, and_imp]
  exact h

theorem sum_hits (S : Finset I) (A : I → Finset V) :
    ∑ v : V, hits S A v = ∑ i ∈ S, (A i).card := by
  simp only [hits, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem count_saturated_le (S : Finset I) (A : I → Finset V) {d b : ℕ}
    (hb : 0 < b) (hsize : ∀ i ∈ S, (A i).card ≤ d) :
    (Finset.univ.filter fun v ↦ b ≤ hits S A v).card ≤ Fintype.card I * d / b := by
  apply (Nat.le_div_iff_mul_le hb).mpr
  let T := Finset.univ.filter fun v ↦ b ≤ hits S A v
  calc
    T.card * b = ∑ _v ∈ T, b := by simp
    _ ≤ ∑ v ∈ T, hits S A v := by
      exact Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : V, hits S A v := Finset.sum_le_univ_sum_of_nonneg fun _v ↦ Nat.zero_le _
    _ = ∑ i ∈ S, (A i).card := sum_hits S A
    _ ≤ ∑ _i ∈ S, d := Finset.sum_le_sum hsize
    _ ≤ Fintype.card I * d := by simpa using Nat.mul_le_mul_right d (Finset.card_le_univ S)

/-- Bound on how many used resources touch one point. -/
theorem incidence_biUnion_le (S : Finset I) (A : I → Finset V) (Q : I → Finset E)
    (touch : V → E → Prop) (v : V) {r : ℕ}
    (h : ∀ i ∈ S, ((Q i).filter (touch v)).card ≤ if v ∈ A i then r else 0) :
    (((S.biUnion Q).filter (touch v)).card) ≤ r * hits S A v := by
  classical
  calc
    ((S.biUnion Q).filter (touch v)).card = (S.biUnion (fun i ↦ (Q i).filter (touch v))).card := by
      congr 1
      ext e
      simp
      aesop
    _ ≤ ∑ i ∈ S, ((Q i).filter (touch v)).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ S, if v ∈ A i then r else 0 := Finset.sum_le_sum h
    _ = r * hits S A v := by
      rw [← Finset.sum_filter]
      simp [hits, Nat.mul_comm]

/-- Split the load into point occurrences at ends, and interior occurrences. -/
theorem hits_le_ends_add (S : Finset I) (sup ends : I → Finset V) (v : V) :
    hits S sup v ≤ hits S ends v + hits S (fun i ↦ sup i \ ends i) v := by
  calc
    hits S sup v ≤ ((S.filter fun i ↦ v ∈ ends i) ∪
        (S.filter fun i ↦ v ∈ sup i \ ends i)).card := by
      exact Finset.card_le_card (by intro i hi; simp [Finset.mem_filter] at *; tauto)
    _ ≤ _ := Finset.card_union_le _ _

/-- A dependent family of candidate routes with their ends, supports and resources. -/
structure Data (I V E B : Type*) where
  /-- Candidate type for the i-th demand, such as walks between its ends. -/
  P : I → Type*
  /-- Group/cycle in which the route is used. -/
  batch : I → B
  /-- Ends, exempt from the interior point-congestion budget. -/
  ends : I → Finset V
  /-- Extra pre-existing points that the interior must avoid for this demand. -/
  avoid : I → Finset V
  /-- All points on a route. -/
  sup : ∀ i, P i → Finset V
  /-- All resources consumed by a route. -/
  edges : ∀ i, P i → Finset E
  /-- Vertex-edge incidence predicate. -/
  touch : V → E → Prop
  /-- Additional oracle certificates (e.g. simplicity and belonging to a subgraph). -/
  ok : ∀ i, P i → Prop

namespace Data

variable (D : Data I V E B)

noncomputable def inner (i : I) (p : D.P i) : Finset V := D.sup i p \ D.ends i
noncomputable def kin (i : I) : Finset I := Finset.univ.filter fun j ↦ D.batch j = D.batch i

/-- The oracle only needs to deal with limited forbidden points and edge incidence. -/
def HasOracle (H load m : ℕ) : Prop :=
  ∀ (i : I) (X : Finset V) (U : Finset E),
    X.card ≤ H → U.card ≤ m →
    (∀ v, (U.filter (D.touch v)).card ≤ load) →
    ∃ p : D.P i, D.ok i p ∧ Disjoint (D.edges i p) U ∧ Disjoint (D.inner i p) X

/-- Valid partial assignment. The invariant on forbidden endpoints quantifies
    over the full family (including demands yet to be routed). -/
structure Valid (S : Finset I) (f : ∀ i, D.P i) (b : ℕ) : Prop where
  ok : ∀ i ∈ S, D.ok i (f i)
  avoid : ∀ i ∈ S, Disjoint (D.inner i (f i)) (D.avoid i)
  avoidsEnds : ∀ i ∈ S, ∀ j ∈ D.kin i, Disjoint (D.inner i (f i)) (D.ends j)
  edges : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D.edges i (f i)) (D.edges j (f j))
  internals : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D.batch i = D.batch j →
    Disjoint (D.inner i (f i)) (D.inner j (f j))
  load : ∀ v, hits S (fun i ↦ D.inner i (f i)) v ≤ b

/-- Quantitative bounds on the demands and on every locally valid route. Here
`b` is batch size, `L` bounds the number of points on one route (typically
length + 1), and `T` is the number of demands having any given point as end. -/
structure Caps (b L T z r : ℕ) : Prop where
  card_kin : ∀ i, (D.kin i).card ≤ b
  card_ends : ∀ i, (D.ends i).card ≤ 2
  ends_load : ∀ v, hits Finset.univ D.ends v ≤ T
  card_avoid : ∀ i, (D.avoid i).card ≤ z
  card_sup : ∀ i p, D.ok i p → (D.sup i p).card ≤ L
  card_edges : ∀ i p, D.ok i p → (D.edges i p).card ≤ L
  touch_cap : ∀ i p, D.ok i p → ∀ v,
    ((D.edges i p).filter (D.touch v)).card ≤ if v ∈ D.sup i p then r else 0

variable {D}

/-- A valid partial assignment satisfies the resource-incidence budget. -/
theorem Valid.incidence_bound {b L T z r W : ℕ} (C : D.Caps b L T z r)
    {S : Finset I} {f : ∀ i, D.P i} (vld : D.Valid S f W) (v : V) :
    (((S.biUnion fun i ↦ D.edges i (f i)).filter (D.touch v)).card) ≤ r * (W + T) := by
  apply (incidence_biUnion_le S (fun i ↦ D.sup i (f i)) _ D.touch v
    (fun i hi ↦ C.touch_cap i _ (vld.ok i hi) v)).trans
  apply Nat.mul_le_mul_left
  have h := hits_le_ends_add S (fun i ↦ D.sup i (f i)) D.ends v
  have he : hits S D.ends v ≤ T :=
    (hits_le_of_subset (fun _i _hi hv ↦ ⟨Finset.mem_univ _, hv⟩)).trans (C.ends_load v)
  have hinner := vld.load v
  change hits S (fun i ↦ D.sup i (f i) \ D.ends i) v ≤ W at hinner
  omega

/-- The sum of point occupancies of all previous routes allows a uniform
bound on saturated vertices, and hence sequential disjoint routing. -/
theorem solve {b L T z r W H : ℕ} (C : D.Caps b L T z r) (hw : 0 < W)
    (bound : z + b * (L + 2) + Fintype.card I * L / W ≤ H)
    (oracle : D.HasOracle H (r * (W + T)) (Fintype.card I * L)) :
    ∃ f : ∀ i, D.P i, D.Valid Finset.univ f W := by
  classical
  suffices ∀ S : Finset I, ∃ f : ∀ i, D.P i, D.Valid S f W from this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have : ∀ i, Nonempty (D.P i) := fun i ↦
      let ⟨p, _hp⟩ := oracle i ∅ ∅ (by simp) (by simp) (by simp)
      ⟨p⟩
    exact ⟨fun i ↦ Classical.choice (this i), ⟨by simp, by simp, by simp, by simp, by simp, by simp [hits]⟩⟩
  | @insert a S ha ih =>
    rcases ih with ⟨f, hf⟩
    let U := S.biUnion (fun i ↦ D.edges i (f i))
    let S' := S ∩ D.kin a
    let old := S'.biUnion (fun i ↦ D.inner i (f i))
    let endSet := (D.kin a).biUnion D.ends
    let sat := Finset.univ.filter fun v ↦ W ≤ hits S (fun i ↦ D.inner i (f i)) v
    let X := D.avoid a ∪ endSet ∪ old ∪ sat
    have cardU : U.card ≤ Fintype.card I * L := by
      calc
        U.card ≤ ∑ i ∈ S, (D.edges i (f i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ S, L := Finset.sum_le_sum fun i hi ↦ C.card_edges i _ (hf.ok i hi)
        _ ≤ _ := by simpa using Nat.mul_le_mul_right L (Finset.card_le_univ S)
    have innerle : ∀ i ∈ S, (D.inner i (f i)).card ≤ L :=
      fun i hi ↦ (Finset.card_le_card Finset.sdiff_subset).trans (C.card_sup i _ (hf.ok i hi))
    have cardX : X.card ≤ H := by
      have hsat := count_saturated_le S (fun i ↦ D.inner i (f i)) hw innerle
      have hold : old.card ≤ b * L := by
        calc
          old.card ≤ ∑ i ∈ S', (D.inner i (f i)).card := Finset.card_biUnion_le
          _ ≤ ∑ i ∈ S', L := Finset.sum_le_sum fun i hi ↦ innerle i (Finset.mem_inter.mp hi).1
          _ ≤ b * L := by
            simpa using Nat.mul_le_mul_right L
              ((Finset.card_le_card (Finset.inter_subset_right : S' ⊆ D.kin a)).trans (C.card_kin a))
      have hend : endSet.card ≤ b * 2 := by
        calc
          endSet.card ≤ ∑ i ∈ D.kin a, (D.ends i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ D.kin a, 2 := Finset.sum_le_sum fun i _hi ↦ C.card_ends i
          _ ≤ _ := by simpa using Nat.mul_le_mul_right 2 (C.card_kin a)
      have h₁ := Finset.card_union_le (D.avoid a) endSet
      have h₂ := Finset.card_union_le (D.avoid a ∪ endSet) old
      have h₃ := Finset.card_union_le (D.avoid a ∪ endSet ∪ old) sat
      have h₀ := C.card_avoid a
      change sat.card ≤ _ at hsat
      change (D.avoid a ∪ endSet ∪ old ∪ sat).card ≤ H
      rw [Nat.mul_add] at bound
      omega
    rcases oracle a X U cardX cardU (hf.incidence_bound C) with ⟨p, hp, hed, hX⟩
    let f' := Function.update f a p
    have fa : f' a = p := Function.update_self ..
    have fS (i) (hi : i ∈ S) : f' i = f i :=
      Function.update_of_ne (ne_of_mem_of_not_mem hi ha) ..
    have hin (i) (hi : i ∈ insert a S) : i = a ∨ i ∈ S := Finset.mem_insert.mp hi
    have disX {K : Finset V} (hK : K ⊆ X) : Disjoint (D.inner a p) K := hX.mono_right hK
    refine ⟨f', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi
      rcases hin _ hi with rfl | hi
      · simpa only [fa] using hp
      · simpa only [fS i hi] using hf.ok i hi
    · intro i hi
      rcases hin _ hi with rfl | hi
      · rw [fa]; exact disX (by simp [X])
      · rw [fS i hi]; exact hf.avoid i hi
    · intro i hi j hj
      rcases hin _ hi with rfl | hi
      · rw [fa]
        exact disX (fun v hv ↦ by simp [X, endSet, Finset.mem_biUnion.mpr ⟨j, hj, hv⟩])
      · rw [fS i hi]; exact hf.avoidsEnds i hi j hj
    · have newDis (j) (hj : j ∈ S) : Disjoint (D.edges a p) (D.edges j (f j)) :=
        hed.mono_right (Finset.subset_biUnion_of_mem (fun i ↦ D.edges i (f i)) hj)
      intro i hi j hj hij
      rcases hin _ hi with hai | hii <;> rcases hin _ hj with haj | hjj
      · exact (hij (hai.trans haj.symm)).elim
      · subst i; simpa only [fa, fS j hjj] using newDis j hjj
      · subst j; simpa only [fa, fS i hii] using (newDis i hii).symm
      · simpa only [fS i hii, fS j hjj] using hf.edges i hii j hjj hij
    · have newDis (j) (hj : j ∈ S) (hba : D.batch j = D.batch a) :
          Disjoint (D.inner a p) (D.inner j (f j)) := by
        have hjk : j ∈ D.kin a := by simp [kin, hba]
        have hjS' : j ∈ S' := Finset.mem_inter.mpr ⟨hj, hjk⟩
        apply disX
        exact (Finset.subset_biUnion_of_mem (fun i ↦ D.inner i (f i)) hjS').trans (fun v hv ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hv))
      intro i hi j hj hij hba
      rcases hin _ hi with hai | hii <;> rcases hin _ hj with haj | hjj
      · exact (hij (hai.trans haj.symm)).elim
      · subst i; simpa only [fa, fS j hjj] using newDis j hjj hba.symm
      · subst j; simpa only [fa, fS i hii] using (newDis i hii hba).symm
      · simpa only [fS i hii, fS j hjj] using hf.internals i hii j hjj hij hba
    · intro v
      have eqold : (S.filter (fun i ↦ v ∈ D.inner i (f' i))) =
          (S.filter (fun i ↦ v ∈ D.inner i (f i))) := by
        ext i
        by_cases hi : i ∈ S <;> simp [hi, fS]
      have oldcap := hf.load v
      unfold hits at oldcap ⊢
      simp only [Finset.filter_insert, fa, eqold]
      split_ifs with hnew
      · have hnv : v ∉ X := Finset.disjoint_left.mp hX hnew
        have hnvs : v ∉ sat := fun h ↦ hnv <| Finset.mem_union_right _ h
        have hs : hits S (fun i ↦ D.inner i (f i)) v < W := by simpa [sat] using hnvs
        unfold hits at hs
        rw [Finset.card_insert_of_notMem (fun h ↦ ha <| (Finset.mem_filter.mp h).1)]
        exact Nat.succ_le_of_lt hs
      · exact oldcap

/-- In a batch every route interior avoids the whole support of the other routes. -/
theorem Valid.inner_disjoint_sup {S : Finset I} {f : ∀ i, D.P i} {W : ℕ}
    (h : D.Valid S f W) {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hb : D.batch i = D.batch j) : Disjoint (D.inner i (f i)) (D.sup j (f j)) := by
  refine Finset.disjoint_left.mpr fun v hv hv' ↦ ?_
  by_cases hends : v ∈ D.ends j
  · exact (Finset.disjoint_left.mp (h.avoidsEnds i hi j (by simp [kin, hb])) hv hends)
  · exact Finset.disjoint_left.mp (h.internals i hi j hj hne hb) hv (Finset.mem_sdiff.mpr ⟨hv', hends⟩)

end Data

open SimpleGraph

private lemma incidence_cap' {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hp : p.IsPath) (v : V) :
    (p.edges.toFinset.filter fun e ↦ v ∈ e).card ≤
      if v ∈ p.support then (if v = x then 1 else 2) else 0 := by
  induction p with
  | nil => simp
  | @cons a b y hab q ih =>
    obtain ⟨hpath, ha⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
    have H := ih hpath
    by_cases h : v = a
    · subst v
      simp only [ha, if_false] at H
      simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons,
        SimpleGraph.Walk.support_cons, List.mem_cons, true_or, if_true]
      have : a ∈ s(a,b) := by simp
      rw [Finset.filter_insert, if_pos this]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · by_cases h' : v = b
      · subst v
        have hb := q.start_mem_support
        simp only [hb, if_true] at H
        simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons,
          SimpleGraph.Walk.support_cons, List.mem_cons, h, false_or, hb, if_true, if_false]
        have : b ∈ s(a,b) := by simp
        rw [Finset.filter_insert, if_pos this]
        exact (Finset.card_insert_le _ _).trans (by omega)
      · have hout : v ∉ s(a,b) := by simp [Sym2.mem_iff, h, h']
        simpa [SimpleGraph.Walk.edges_cons, Finset.filter_insert, hout, h, h'] using H

lemma path_incidence_cap {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hp : p.IsPath) (v : V) :
    (p.edges.toFinset.filter fun e ↦ v ∈ e).card ≤ if v ∈ p.support.toFinset then 2 else 0 := by
  have h := incidence_cap' p hp v
  simpa only [List.mem_toFinset] using h.trans (show
    (if v ∈ p.support then (if v = x then 1 else 2) else 0) ≤ (if v ∈ p.support then 2 else 0) by
      split_ifs <;> omega)

/-- Interior vertices of a path/walk as a finset, also handling trivial paths. -/
noncomputable def interior {G : SimpleGraph V} {x y : V} (p : G.Walk x y) : Finset V :=
  p.support.toFinset \ {x,y}

/-- Generic sequential routing, including a per-path optional certificate `localOK`
(e.g. the interior lies in a given reservoir). The resource oracle may assume
that the number of forbidden edges incident at each vertex is at most `2*(w+T)`.
The output has the same bound for all used edges together. Equal endpoints are
allowed when a demand can be routed by a trivial path. -/
theorem route_walks (G : SimpleGraph V) (src dst : I → V) (batch : I → B)
    (avoid : I → Finset V) (localOK : ∀ i, G.Walk (src i) (dst i) → Prop)
    {b L T z w H : ℕ} (hw : 0 < w)
    (hbatch : ∀ i, (Finset.univ.filter fun j ↦ batch j = batch i).card ≤ b)
    (hload : ∀ v, (Finset.univ.filter fun i ↦ v = src i ∨ v = dst i).card ≤ T)
    (havoid : ∀ i, (avoid i).card ≤ z)
    (bound : z + b * (L + 2) + Fintype.card I * L / w ≤ H)
    (oracle : ∀ (i : I) (X : Finset V) (U : Finset (Sym2 V)), X.card ≤ H →
      U.card ≤ Fintype.card I * L → (∀ v, (U.filter fun e ↦ v ∈ e).card ≤ 2*(w+T)) →
      ∃ p : G.Walk (src i) (dst i), p.IsPath ∧ p.length < L ∧ localOK i p ∧
        Disjoint p.edges.toFinset U ∧ Disjoint (interior p) X) :
    ∃ p : ∀ i, G.Walk (src i) (dst i),
      (∀ i, (p i).IsPath ∧ (p i).length < L ∧ localOK i (p i)) ∧
      Pairwise (fun i j ↦ Disjoint (p i).edges.toFinset (p j).edges.toFinset) ∧
      (∀ i, Disjoint (interior (p i)) (avoid i)) ∧
      (∀ i j, i ≠ j → batch i = batch j → Disjoint (interior (p i)) (p j).support.toFinset) ∧
      (∀ v, (((Finset.univ.biUnion fun i ↦ (p i).edges.toFinset).filter fun e ↦ v ∈ e).card) ≤ 2*(w+T)) := by
  classical
  let D : Data I V (Sym2 V) B := {
    P i := G.Walk (src i) (dst i)
    batch := batch
    ends i := {src i, dst i}
    avoid := avoid
    sup i p := p.support.toFinset
    edges i p := p.edges.toFinset
    touch v e := v ∈ e
    ok i p := p.IsPath ∧ p.length < L ∧ localOK i p }
  have C : D.Caps b L T z 2 := by
    refine ⟨hbatch, ?_, ?_, havoid, ?_, ?_, ?_⟩
    · intro i; apply Finset.card_le_two
    · intro v; simpa [D, hits] using hload v
    · intro i p hp; exact ((p.support).toFinset_card_le).trans <| by simpa using hp.2.1
    · intro i p hp; exact ((p.edges).toFinset_card_le).trans <| by simpa using Nat.le_of_lt hp.2.1
    · intro i p hp v; convert! path_incidence_cap p hp.1 v using 1; congr 1; ext; simp [D]
  have ho : D.HasOracle H (2*(w+T)) (Fintype.card I*L) := by
    intro i X U hx hu hi
    obtain ⟨p, h₁,h₂,h₃,h₄,h₅⟩ := oracle i X U hx hu (fun v ↦ by convert! hi v using 1; congr 1; ext; simp [D])
    exact ⟨p, ⟨h₁,h₂,h₃⟩,h₄,h₅⟩
  obtain ⟨f, hf⟩ := D.solve C hw bound ho
  exact ⟨f, fun i ↦ hf.ok i (Finset.mem_univ _),
    fun i j h ↦ hf.edges i (Finset.mem_univ _) j (Finset.mem_univ _) h,
    fun i ↦ hf.avoid i (Finset.mem_univ _),
    fun i j h hb ↦ hf.inner_disjoint_sup (Finset.mem_univ _) (Finset.mem_univ _) h hb,
    fun v ↦ by convert! hf.incidence_bound C v using 1; congr 1; ext; simp [D]⟩

end Erdos184.DemandRouting

#print axioms Erdos184.DemandRouting.route_walks
