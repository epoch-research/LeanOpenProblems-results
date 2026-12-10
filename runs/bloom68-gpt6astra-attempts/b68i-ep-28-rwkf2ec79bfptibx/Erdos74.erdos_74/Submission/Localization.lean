import Submission.Framework
import Submission.Witness
import Submission.Caps

/-!
# Finite annular localization

An optimal binary cut has at most twice its cost many bad-edge endpoints.
Distance to these endpoints supplies the labels for a clean annular cap.
A non-three-colorable component of the cap either has smaller cost, with
all small connected nonbipartite graphs lifting to the original graph, or
its old component supplies a bounded-radius full-cost witness.
-/

namespace BipartiteProfile

open SimpleGraph

universe u v

variable {V : Type u}

/-- The least length of a walk to the endpoint set. -/
private noncomputable def endpointDistance (G : SimpleGraph V) (T : Set V) (x : V) : ℕ :=
  sInf {n | ∃ s ∈ T, ∃ p : G.Walk x s, p.length = n}

private lemma endpointDistance_le {G : SimpleGraph V} {T : Set V} {x s : V}
    (hs : s ∈ T) (p : G.Walk x s) : endpointDistance G T x ≤ p.length :=
  csInf_le' ⟨s, hs, p, rfl⟩

private lemma endpointDistance_walk (G : SimpleGraph V) (hG : G.Connected)
    (T : Set V) (hT : T.Nonempty) (x : V) :
    ∃ s ∈ T, ∃ p : G.Walk x s, p.length = endpointDistance G T x := by
  change sInf {n | ∃ s ∈ T, ∃ p : G.Walk x s, p.length = n} ∈
    {n | ∃ s ∈ T, ∃ p : G.Walk x s, p.length = n}
  apply csInf_mem
  obtain ⟨s, hs⟩ := hT
  obtain ⟨p⟩ := hG x s
  exact ⟨p.length, s, hs, p, rfl⟩

private lemma endpointDistance_zero {G : SimpleGraph V} {T : Set V} {s : V}
    (hs : s ∈ T) : endpointDistance G T s = 0 :=
  Nat.eq_zero_of_le_zero (endpointDistance_le hs Walk.nil)

private lemma endpointDistance_step (G : SimpleGraph V) (hG : G.Connected)
    (T : Set V) (hT : T.Nonempty) {x y : V} (hxy : G.Adj x y) :
    endpointDistance G T x ≤ endpointDistance G T y + 1 ∧
      endpointDistance G T y ≤ endpointDistance G T x + 1 := by
  have step {v w : V} (hvw : G.Adj v w) :
      endpointDistance G T v ≤ endpointDistance G T w + 1 := by
    obtain ⟨s, hs, p, hp⟩ := endpointDistance_walk G hG T hT w
    simpa only [Walk.length_cons, hp] using endpointDistance_le hs (p.cons hvw)
  exact ⟨step hxy, step hxy.symm⟩

private lemma endpointDistance_support {G : SimpleGraph V} {T : Set V} {x s : V}
    (hs : s ∈ T) (p : G.Walk x s) :
    ∀ z ∈ p.support, endpointDistance G T z ≤ p.length := by
  induction p with
  | @nil x =>
    intro z hz
    have hz' : z = x := by simpa using hz
    subst z
    exact endpointDistance_le hs Walk.nil
  | @cons x y s hxy p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact endpointDistance_le hs (p.cons hxy)
    · exact (ih hs z hz).trans (by simp)

/-- Restricting a walk to its connected component preserves its length. -/
private lemma localization_component_walk {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (D : G.ConnectedComponent) :
    ∀ hx : x ∈ D.supp, ∃ (hy : y ∈ D.supp)
      (q : D.toSimpleGraph.Walk ⟨x, hx⟩ ⟨y, hy⟩), q.length = p.length := by
  induction p with
  | nil => exact fun hx => ⟨hx, Walk.nil, rfl⟩
  | cons h p ih =>
    intro hx
    obtain ⟨hy, q, hq⟩ := ih (D.mem_supp_of_adj_mem_supp hx h)
    have h' : D.toSimpleGraph.Adj ⟨_, hx⟩ ⟨_, D.mem_supp_of_adj_mem_supp hx h⟩ := h
    exact ⟨hy, q.cons h', by simpa only [Walk.length_cons] using congrArg (· + 1) hq⟩

/-- Every component of the retained ball is covered by its own endpoints. -/
private lemma endpoint_ball_component_cover [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) (T : Set V) (hT : T.Nonempty) (R : ℕ)
    (D : (G.induce {x | endpointDistance G T x ≤ R}).ConnectedComponent) :
    ∃ U : Finset D, U.card ≤ T.ncard ∧
      ∀ v : D, ∃ s ∈ U, ∃ p : D.toSimpleGraph.Walk v s, p.length ≤ R := by
  classical
  let U : Set D := {v | v.val.val ∈ T}
  refine ⟨(Set.toFinite U).toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card]
    exact Set.ncard_le_ncard_of_injOn (fun v : D => v.val.val)
      (fun _ hv => hv) (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
  · intro v
    obtain ⟨s, hs, p, hp⟩ := endpointDistance_walk G hG T hT v.val.val
    have hsupport : ∀ z ∈ p.support, endpointDistance G T z ≤ R := by
      intro z hz
      exact (endpointDistance_support hs p z hz).trans (hp ▸ v.val.property)
    let q := p.induce {x | endpointDistance G T x ≤ R} hsupport
    have hq : q.length = p.length := by
      simpa only [q, Walk.length_map] using!
        congrArg Walk.length (Walk.map_induce
          (s := {x | endpointDistance G T x ≤ R}) p hsupport)
    obtain ⟨ht, r, hr⟩ := localization_component_walk q D v.property
    refine ⟨⟨⟨s, hsupport s p.end_mem_support⟩, ht⟩, ?_, r, ?_⟩
    · exact (Set.toFinite U).mem_toFinset.mpr hs
    · exact (hr.trans hq).le.trans (hp ▸ v.val.property)

/-- Among `k+1` disjoint five-layer annuli, one contains no bad edge. -/
private lemma localization_clean_annulus [Finite V] (G : SimpleGraph V)
    (d : V → ℕ) (c : V → Bool) (k m : ℕ) (hc : defect G c ≤ k) :
    ∃ j ≤ k, ∀ ⦃x y : V⦄, G.Adj x y →
      (m + 1 + 5 * j ≤ d x ∧ d x ≤ m + 1 + 5 * j + 4) →
      (m + 1 + 5 * j ≤ d y ∧ d y ≤ m + 1 + 5 * j + 4) → c x ≠ c y := by
  classical
  by_contra hn
  have hbad (j : Fin (k + 1)) :
      ∃ x y : V, G.Adj x y ∧
        (m + 1 + 5 * j.val ≤ d x ∧ d x ≤ m + 1 + 5 * j.val + 4) ∧
        (m + 1 + 5 * j.val ≤ d y ∧ d y ≤ m + 1 + 5 * j.val + 4) ∧ c x = c y := by
    by_contra hj
    apply hn
    refine ⟨j.val, by omega, ?_⟩
    intro x y hxy hx hy hcc
    exact hj ⟨x, y, hxy, hx, hy, hcc⟩
  choose x y hadj hx hy hmono using hbad
  let f : Fin (k + 1) → (badGraph G c).edgeSet := fun j =>
    ⟨s(x j, y j), hadj j, hmono j⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : s(x i, y i) = s(x j, y j) := congrArg Subtype.val hij
    apply Fin.ext
    rcases Sym2.eq_iff.mp he with he | he
    · have hxi := hx i
      have hxj := hx j
      rw [he.1] at hxi
      omega
    · have hxi := hx i
      have hyj := hy j
      rw [he.1] at hxi
      omega
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin, Nat.card_coe_set_eq] at hcard
  change k + 1 ≤ defect G c at hcard
  omega

/-- Passing to the induced image preserves a connected cost witness. -/
private lemma localization_core_of_injectiveHom [Finite V] {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {k N : ℕ}
    (f : H →g G) (hf : Function.Injective f) (hcore : Core H k N) : Core G k N := by
  classical
  obtain ⟨S, hS, hcard, hconn, hcost⟩ := hcore
  let g : H.induce S →g G.induce (f '' S) :=
    { toFun := fun x => ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
      map_rel' := fun h => f.map_adj h }
  have hginj : Function.Injective g := by
    intro x y h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  have hgsurj : Function.Surjective g := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨f '' S, hS.image f, ?_, Connected.map g hgsurj hconn,
    hcost.trans (cost_mono_injectiveHom g hginj)⟩
  rwa [Set.ncard_image_of_injective S hf]

/-- A computable uniform bound for the connected core in the localization alternative. -/
def localizationBound (k m : ℕ) : ℕ :=
  radiusWitnessBound k (2 * k) (m + 5 * (k + 1))

/-- A finite connected non-three-colorable graph of cost `k` has either a bounded
connected cost-`k` core, or a smaller-cost connected non-three-colorable graph
whose small connected nonbipartite induced subgraphs lift injectively. -/
theorem localization_step (k m : ℕ) : LocalStep.{u} k m (localizationBound k m) := by
  classical
  intro V _ G hG hnon hk
  have hnb : ¬G.IsBipartite := fun h => hnon (Colorable.mono (by decide : 2 ≤ 3) h)
  by_cases hkzero : k = 0
  · exact (hnb ((cost_zero_iff_bipartite G).mp (hk.trans hkzero))).elim
  obtain ⟨b, hb⟩ := exists_optimal G
  obtain ⟨T, _hTfin, hcard, hbad⟩ := exists_bad_endpoints G b
  have hT : T.Nonempty := by
    by_contra hn
    apply hnb
    apply (isBipartite_iff_exists_bool G).mpr
    exact ⟨b, fun x _ hxy heq => hn ⟨x, (hbad hxy heq).1⟩⟩
  let d : V → ℕ := endpointDistance G T
  let R : ℕ := m + 5 * (k + 1)
  let B := G.induce {x | d x ≤ R}
  obtain ⟨c, hc⟩ := exists_optimal B
  have hcle : defect B c ≤ k :=
    hc.le.trans ((induce_mono G {x | d x ≤ R}).trans_eq hk)
  obtain ⟨j, hjk, hclean⟩ :=
    localization_clean_annulus B (fun x => d x.val) c k m hcle
  let C : AnnularCap V :=
    { G := G
      d := d
      b := b
      R := R
      a := m + 1 + 5 * j
      a_pos := by omega
      radius := by dsimp [R]; omega
      step := fun _ _ h => endpointDistance_step G hG T hT h
      bad_zero := fun _ _ h heq =>
        ⟨endpointDistance_zero (hbad h heq).1, endpointDistance_zero (hbad h heq).2⟩ }
  have hCclean : C.Clean c := by
    intro x y hxy
    exact hclean (x := C.annToOld x) (y := C.annToOld y) hxy x.property y.property
  have hCnon : ¬C.graph.Colorable 3 := C.cap_not_colorable hnon
  obtain ⟨E, hE⟩ : ∃ E : C.graph.ConnectedComponent, ¬E.toSimpleGraph.Colorable 3 := by
    rw [colorable_iff_forall_connectedComponent] at hCnon
    exact not_forall.mp hCnon
  let D := C.componentEquiv E
  have hED : cost E.toSimpleGraph ≤ cost D.toSimpleGraph :=
    C.component_cost_le c hCclean hc E
  by_cases hElow : cost E.toSimpleGraph < k
  · right
    refine ⟨E, inferInstance, E.toSimpleGraph, E.connected_toSimpleGraph, hE, hElow, ?_⟩
    intro S _hS hScard hSconn hSnb
    let f : E.toSimpleGraph.induce S →g C.graph :=
      E.toSimpleGraph_hom.comp (Embedding.induce S).toHom
    exact C.small_injectiveHom_to_original hSconn hSnb f
      (Subtype.val_injective.comp Subtype.val_injective)
      (m := m) (by rwa [Nat.card_coe_set_eq]) (by dsimp [C]; omega)
  · left
    have hDcost : k ≤ cost D.toSimpleGraph := (Nat.le_of_not_gt hElow).trans hED
    obtain ⟨U, hU, hcover⟩ := endpoint_ball_component_cover G hG T hT R D
    have hUcard : U.card ≤ 2 * k := hU.trans (by simpa only [hb, hk] using hcard)
    have hcore : Core D.toSimpleGraph k (localizationBound k m) :=
      bounded_radius_witness_explicit k (2 * k) R D.toSimpleGraph
        D.connected_toSimpleGraph hDcost U hUcard hcover
    let f : D.toSimpleGraph →g G :=
      (Embedding.induce {x | d x ≤ R}).toHom.comp D.toSimpleGraph_hom
    exact localization_core_of_injectiveHom f
      (Subtype.val_injective.comp Subtype.val_injective) hcore

end BipartiteProfile
