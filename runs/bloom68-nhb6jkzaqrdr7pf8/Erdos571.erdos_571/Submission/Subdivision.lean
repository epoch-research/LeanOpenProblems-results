import Submission.Densification

/-!
# 1-Subdivision of Rooted Bipartite Graphs and Balancedness

This file formalizes:
1. Edge-indexed base configurations `EdgeIndexedBase r a₀ b₀` and their 1-subdivisions
   `B.subdivide : RootedBipartiteGraph r (a₀ + b₀)`.
2. Kang–Kim–Liu Proposition 4.4 (`isBalanced_subdivide` and `isStrictlyBalanced_subdivide`):
   If `B` is (strictly) balanced with `a₀ ≤ b₀` (`a₀ < b₀`), then `B.subdivide` is (strictly)
   balanced with `a₀ + b₀` non-roots and `2 * b₀` edges.
3. The Bukh–Conlon base tree `baseTree a₀ k : EdgeIndexedBase (k + 1) a₀ (a₀ + k)` for `a₀ ≥ 1`
   and `k = b₀ - a₀ ≥ 1`, and the telescoping proof that `baseTree a₀ k` is balanced.
-/

open SimpleGraph Finset

namespace Erdos571

namespace RootedBipartiteGraph

/-- A rooted bipartite graph `F` is strictly balanced if it is balanced and every proper nonempty
subset `S` of non-root vertices satisfies the strict inequality
`#S * #F.G.edgeFinset < a * #(F.incidentEdges S)`. -/
def IsStrictlyBalanced {r a : ℕ} (F : RootedBipartiteGraph r a) : Prop :=
  F.IsBalanced ∧
    ∀ S : Finset (Fin a), S.Nonempty → S ≠ univ →
      #S * #F.G.edgeFinset < a * #(F.incidentEdges S)

/-- If `F` is balanced and `Nat.Coprime a (#F.G.edgeFinset)`, then `F` is automatically
strictly balanced. -/
lemma isStrictlyBalanced_of_coprime {r a : ℕ} (F : RootedBipartiteGraph r a)
    (hbal : F.IsBalanced) (hcop : Nat.Coprime a (#F.G.edgeFinset)) :
    F.IsStrictlyBalanced := by
  refine ⟨hbal, fun S hne hne_univ => ?_⟩
  have hle := hbal S
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hdvd : a ∣ #S * #F.G.edgeFinset := ⟨#(F.incidentEdges S), heq⟩
    rw [Nat.mul_comm] at hdvd
    have hdvdS : a ∣ #S := hcop.dvd_of_dvd_mul_left hdvd
    have hpos : 0 < #S := card_pos.mpr hne
    have hlt_a : #S < a := by
      have := card_lt_card (ssubset_univ_iff.mpr hne_univ)
      simpa using this
    exact Nat.not_lt_of_ge (Nat.le_of_dvd hpos hdvdS) hlt_a

/-- Densification preserves strict balancedness. -/
lemma isStrictlyBalanced_densify {r a : ℕ} (F : RootedBipartiteGraph r a)
    (hsbal : F.IsStrictlyBalanced) : (F.densify).IsStrictlyBalanced := by
  refine ⟨F.isBalanced_densify hsbal.1, fun S hne hne_univ => ?_⟩
  rw [F.card_densify_edgeFinset, F.card_densify_incidentEdges S]
  have hlt := hsbal.2 S hne hne_univ
  calc #S * (#F.G.edgeFinset + a)
    _ = #S * #F.G.edgeFinset + #S * a := Nat.mul_add _ _ _
    _ < a * #(F.incidentEdges S) + a * #S := by
      rw [Nat.mul_comm #S a]
      exact Nat.add_lt_add_right hlt (a * #S)
    _ = a * (#(F.incidentEdges S) + #S) := (Nat.mul_add _ _ _).symm

/-- Number of roots after `d` densification steps, defined so `densifyRoots r (d + 1)` is
definitionally `densifyRoots r d + 2`. -/
def densifyRoots (r : ℕ) : ℕ → ℕ
  | 0 => r
  | d + 1 => densifyRoots r d + 2

/-- Iterated densification `d` times (`F_*(d)`). -/
def densifyIter {r a : ℕ} (F : RootedBipartiteGraph r a) :
    ∀ d : ℕ, RootedBipartiteGraph (densifyRoots r d) a
  | 0 => F
  | d + 1 => (F.densifyIter d).densify

lemma card_densifyIter_incidentEdges {r a : ℕ} (F : RootedBipartiteGraph r a)
    (d : ℕ) (S : Finset (Fin a)) :
    #((F.densifyIter d).incidentEdges S) = #(F.incidentEdges S) + d * #S := by
  induction d with
  | zero => simp; rfl
  | succ d ih =>
    change #(((F.densifyIter d).densify).incidentEdges S) = #(F.incidentEdges S) + (d + 1) * #S
    rw [(F.densifyIter d).card_densify_incidentEdges S, ih]
    ring

lemma card_densifyIter_edgeFinset {r a : ℕ} (F : RootedBipartiteGraph r a) (d : ℕ) :
    #((F.densifyIter d).G.edgeFinset) = #F.G.edgeFinset + d * a := by
  induction d with
  | zero => simp; rfl
  | succ d ih =>
    change #(((F.densifyIter d).densify).G.edgeFinset) = #F.G.edgeFinset + (d + 1) * a
    rw [(F.densifyIter d).card_densify_edgeFinset, ih]
    ring

lemma isBalanced_densifyIter {r a : ℕ} (F : RootedBipartiteGraph r a)
    (hF : F.IsBalanced) (d : ℕ) :
    (F.densifyIter d).IsBalanced := by
  induction d with
  | zero => exact hF
  | succ d ih => exact (F.densifyIter d).isBalanced_densify ih

lemma isStrictlyBalanced_densifyIter {r a : ℕ} (F : RootedBipartiteGraph r a)
    (hF : F.IsStrictlyBalanced) (d : ℕ) :
    (F.densifyIter d).IsStrictlyBalanced := by
  induction d with
  | zero => exact hF
  | succ d ih => exact (F.densifyIter d).isStrictlyBalanced_densify ih

end RootedBipartiteGraph

/-- An edge-indexed base configuration with `r` roots, `a₀` non-roots, and `b₀` edges.
Each edge `e : Fin b₀` connects `ep₁ e : Fin r ⊕ Fin a₀` and `Sum.inr (ep₂ e)` with
`ep₁ e ≠ Sum.inr (ep₂ e)`. -/
structure EdgeIndexedBase (r a₀ b₀ : ℕ) where
  ep₁ : Fin b₀ → Fin r ⊕ Fin a₀
  ep₂ : Fin b₀ → Fin a₀
  ep_ne : ∀ e : Fin b₀, ep₁ e ≠ Sum.inr (ep₂ e)

namespace EdgeIndexedBase

variable {r a₀ b₀ : ℕ} (B : EdgeIndexedBase r a₀ b₀)

/-- Original non-root vertex `u : Fin a₀` embedded as `< a₀` in `Fin (a₀ + b₀)`. -/
def origVert (a₀ b₀ : ℕ) (u : Fin a₀) : Fin (a₀ + b₀) :=
  ⟨u.val, by omega⟩

/-- Subdivision vertex for edge `e : Fin b₀` embedded as `a₀ + e.val` in `Fin (a₀ + b₀)`. -/
def subVert (a₀ b₀ : ℕ) (e : Fin b₀) : Fin (a₀ + b₀) :=
  ⟨a₀ + e.val, by omega⟩

lemma origVert_inj (a₀ b₀ : ℕ) : Function.Injective (origVert a₀ b₀) := by
  intro u v h
  have hval : (origVert a₀ b₀ u).val = (origVert a₀ b₀ v).val := congrArg Fin.val h
  exact Fin.ext hval

lemma subVert_inj (a₀ b₀ : ℕ) : Function.Injective (subVert a₀ b₀) := by
  intro e₁ e₂ h
  have hval : a₀ + e₁.val = a₀ + e₂.val := congrArg Fin.val h
  exact Fin.ext (by omega)

lemma origVert_ne_subVert (a₀ b₀ : ℕ) (u : Fin a₀) (e : Fin b₀) :
    origVert a₀ b₀ u ≠ subVert a₀ b₀ e := by
  intro h
  have hval : u.val = a₀ + e.val := congrArg Fin.val h
  have := u.isLt
  omega

/-- Embedding of `Fin r ⊕ Fin a₀` into `Fin r ⊕ Fin (a₀ + b₀)`. -/
def embedOrig (r a₀ b₀ : ℕ) : Fin r ⊕ Fin a₀ ↪ Fin r ⊕ Fin (a₀ + b₀) where
  toFun
    | Sum.inl i => Sum.inl i
    | Sum.inr u => Sum.inr (origVert a₀ b₀ u)
  inj' := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (Sum.inl.inj h)
      | inr v => exact nomatch h
    | inr u =>
      cases y with
      | inl j => exact nomatch h
      | inr v => exact congrArg Sum.inr (origVert_inj a₀ b₀ (Sum.inr.inj h))

/-- 2-coloring of `Fin r ⊕ Fin (a₀ + b₀)` where original vertices have color `false` and
subdivision vertices (`≥ a₀`) have color `true`. -/
def subColor (r a₀ b₀ : ℕ) : Fin r ⊕ Fin (a₀ + b₀) → Bool
  | Sum.inl _ => false
  | Sum.inr w => decide (a₀ ≤ w.val)

/-- Endpoint of subdivision edge `(e, bit)` in `Fin r ⊕ Fin (a₀ + b₀)`. -/
def subEdgeEnd (e : Fin b₀) (bit : Bool) : Fin r ⊕ Fin (a₀ + b₀) :=
  if bit then Sum.inr (origVert a₀ b₀ (B.ep₂ e)) else embedOrig r a₀ b₀ (B.ep₁ e)

lemma subColor_subEdgeEnd (e : Fin b₀) (bit : Bool) :
    subColor r a₀ b₀ (B.subEdgeEnd e bit) = false := by
  cases bit
  · dsimp [subEdgeEnd]
    rcases B.ep₁ e with i | u
    · rfl
    · simp [embedOrig, origVert, subColor, Nat.not_le_of_lt u.isLt]
  · simp [subEdgeEnd, origVert, subColor, Nat.not_le_of_lt (B.ep₂ e).isLt]

lemma subColor_subVert (r a₀ b₀ : ℕ) (e : Fin b₀) :
    subColor r a₀ b₀ (Sum.inr (subVert a₀ b₀ e)) = true := by
  dsimp [subVert, subColor]
  simp

lemma subEdgeEnd_inj (e : Fin b₀) {b₁ b₂ : Bool}
    (h : B.subEdgeEnd e b₁ = B.subEdgeEnd e b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    dsimp [subEdgeEnd] at h
    have h2 : B.ep₁ e = Sum.inr (B.ep₂ e) := by
      apply (embedOrig r a₀ b₀).injective
      exact h
    exact B.ep_ne e h2
  · exfalso
    dsimp [subEdgeEnd] at h
    have h2 : B.ep₁ e = Sum.inr (B.ep₂ e) := by
      apply (embedOrig r a₀ b₀).injective
      exact h.symm
    exact B.ep_ne e h2
  · rfl

/-- Directed subdivision edge predicate: `x` is one of the two original endpoints of `e` and
`y` is the subdivision vertex `subVert e`. -/
def isSubEdge (e : Fin b₀) (x y : Fin r ⊕ Fin (a₀ + b₀)) : Prop :=
  y = Sum.inr (subVert a₀ b₀ e) ∧ (x = B.subEdgeEnd e false ∨ x = B.subEdgeEnd e true)

instance (e : Fin b₀) : DecidableRel (B.isSubEdge e) := fun x y => by
  unfold isSubEdge
  infer_instance

lemma isSubEdge_color {e : Fin b₀} {x y : Fin r ⊕ Fin (a₀ + b₀)} (h : B.isSubEdge e x y) :
    subColor r a₀ b₀ x = false ∧ subColor r a₀ b₀ y = true := by
  rcases h with ⟨rfl, rfl | rfl⟩
  · exact ⟨B.subColor_subEdgeEnd e false, subColor_subVert r a₀ b₀ e⟩
  · exact ⟨B.subColor_subEdgeEnd e true, subColor_subVert r a₀ b₀ e⟩

/-- The underlying `SimpleGraph` of the 1-subdivision `B.subdivide`. -/
def subdivideGraph : SimpleGraph (Fin r ⊕ Fin (a₀ + b₀)) where
  Adj x y := (∃ e : Fin b₀, B.isSubEdge e x y) ∨ (∃ e : Fin b₀, B.isSubEdge e y x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨e, he⟩ | ⟨e, he⟩ <;> {
      have hc := B.isSubEdge_color he
      rw [hc.1] at hc
      exact Bool.false_ne_true hc.2
    }⟩

instance : DecidableRel B.subdivideGraph.Adj := fun x y => by
  unfold subdivideGraph
  infer_instance

/-- The 1-subdivision of `B` as a `RootedBipartiteGraph r (a₀ + b₀)`. -/
def subdivide : RootedBipartiteGraph r (a₀ + b₀) where
  G := B.subdivideGraph
  color := subColor r a₀ b₀
  valid_color := by
    intro x y hadj
    rcases hadj with ⟨e, he⟩ | ⟨e, he⟩
    · have hc := B.isSubEdge_color he
      rw [hc.1, hc.2]
      exact Bool.false_ne_true
    · have hc := B.isSubEdge_color he
      rw [hc.1, hc.2]
      exact Ne.symm Bool.false_ne_true
  root_indep := by
    intro i j hadj
    rcases hadj with ⟨e, he⟩ | ⟨e, he⟩
    · have hc := B.isSubEdge_color he
      exact Bool.false_ne_true hc.2
    · have hc := B.isSubEdge_color he
      exact Bool.false_ne_true hc.2

/-- Embedding of `Fin b₀ × Bool` into `Sym2 (Fin r ⊕ Fin (a₀ + b₀))` giving all `2 * b₀`
edges of `B.subdivide`. -/
def subEdge : Fin b₀ × Bool ↪ Sym2 (Fin r ⊕ Fin (a₀ + b₀)) where
  toFun eb := s(B.subEdgeEnd eb.1 eb.2, Sum.inr (subVert a₀ b₀ eb.1))
  inj' := by
    rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
    dsimp at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have he : e₁ = e₂ := subVert_inj a₀ b₀ (Sum.inr.inj h2)
      subst he
      have hb : b₁ = b₂ := B.subEdgeEnd_inj e₁ h1
      subst hb
      rfl
    · exfalso
      have hc1 := B.subColor_subEdgeEnd e₁ b₁
      have hc2 := subColor_subVert r a₀ b₀ e₂
      rw [h1] at hc1
      exact Bool.false_ne_true (hc1.symm.trans hc2)

/-- Predicate that `(e, bit) : Fin b₀ × Bool` is incident to `S : Finset (Fin (a₀ + b₀))`. -/
def edgeBitIncident (S : Finset (Fin (a₀ + b₀))) (eb : Fin b₀ × Bool) : Prop :=
  subVert a₀ b₀ eb.1 ∈ S ∨ (∃ u ∈ S, Sum.inr u = B.subEdgeEnd eb.1 eb.2)

instance (S : Finset (Fin (a₀ + b₀))) : DecidablePred (B.edgeBitIncident S) := fun eb => by
  unfold edgeBitIncident
  infer_instance

lemma subEdge_mem_edgeFinset (eb : Fin b₀ × Bool) :
    B.subEdge eb ∈ (B.subdivide).G.edgeFinset := by
  rw [mem_edgeFinset]
  change (B.subdivide).G.Adj (B.subEdgeEnd eb.1 eb.2) (Sum.inr (subVert a₀ b₀ eb.1))
  left
  refine ⟨eb.1, rfl, ?_⟩
  cases eb.2 <;> simp

lemma mem_subdivide_edgeFinset_iff (e_sym : Sym2 (Fin r ⊕ Fin (a₀ + b₀))) :
    e_sym ∈ (B.subdivide).G.edgeFinset ↔ ∃ eb : Fin b₀ × Bool, B.subEdge eb = e_sym := by
  constructor
  · intro he
    induction e_sym using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset] at he
    rcases he with ⟨e, rfl, rfl | rfl⟩ | ⟨e, rfl, rfl | rfl⟩
    · exact ⟨(e, false), rfl⟩
    · exact ⟨(e, true), rfl⟩
    · exact ⟨(e, false), Sym2.eq_swap⟩
    · exact ⟨(e, true), Sym2.eq_swap⟩
  · rintro ⟨eb, rfl⟩
    exact B.subEdge_mem_edgeFinset eb

lemma subdivide_incidentEdges_eq (S : Finset (Fin (a₀ + b₀))) :
    (B.subdivide).incidentEdges S =
      (univ.filter (B.edgeBitIncident S)).map B.subEdge := by
  ext e_sym
  simp only [RootedBipartiteGraph.incidentEdges, mem_filter, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨he, u, huS, hue⟩
    rcases (B.mem_subdivide_edgeFinset_iff e_sym).mp he with ⟨eb, rfl⟩
    refine ⟨eb, ?_, rfl⟩
    change subVert a₀ b₀ eb.1 ∈ S ∨ (∃ u ∈ S, Sum.inr u = B.subEdgeEnd eb.1 eb.2)
    change Sum.inr u ∈ s(B.subEdgeEnd eb.1 eb.2, Sum.inr (subVert a₀ b₀ eb.1)) at hue
    rw [Sym2.mem_iff] at hue
    rcases hue with h1 | h2
    · right; exact ⟨u, huS, h1⟩
    · left; exact (Sum.inr.inj h2) ▸ huS
  · rintro ⟨eb, heb, rfl⟩
    refine ⟨B.subEdge_mem_edgeFinset eb, ?_⟩
    rcases heb with hsub | ⟨u, huS, huend⟩
    · refine ⟨subVert a₀ b₀ eb.1, hsub, Sym2.mem_mk_right _ _⟩
    · refine ⟨u, huS, ?_⟩
      change Sum.inr u ∈ s(B.subEdgeEnd eb.1 eb.2, Sum.inr (subVert a₀ b₀ eb.1))
      rw [huend]
      exact Sym2.mem_mk_left _ _

lemma card_subdivide_incidentEdges (S : Finset (Fin (a₀ + b₀))) :
    #((B.subdivide).incidentEdges S) =
      ∑ e : Fin b₀, ((if B.edgeBitIncident S (e, false) then 1 else 0) +
        (if B.edgeBitIncident S (e, true) then 1 else 0)) := by
  rw [B.subdivide_incidentEdges_eq S, card_map, card_filter]
  rw [← univ_product_univ, sum_product]
  refine sum_congr rfl (fun e _ => ?_)
  have hbool : (univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
  rw [hbool, sum_pair Bool.false_ne_true]

lemma card_subdivide_edgeFinset :
    #(B.subdivide).G.edgeFinset = 2 * b₀ := by
  rw [← (B.subdivide).card_incidentEdges_univ, B.card_subdivide_incidentEdges univ]
  have htrue : ∀ (e : Fin b₀) (bit : Bool), B.edgeBitIncident univ (e, bit) := by
    intro e bit
    left
    exact mem_univ _
  simp [htrue, Nat.mul_comm]

/-- Original non-root vertices in `S : Finset (Fin (a₀ + b₀))`. -/
def origPart (a₀ b₀ : ℕ) (S : Finset (Fin (a₀ + b₀))) : Finset (Fin a₀) :=
  univ.filter (fun u : Fin a₀ => origVert a₀ b₀ u ∈ S)

/-- Subdivision vertices in `S : Finset (Fin (a₀ + b₀))`. -/
def subPart (a₀ b₀ : ℕ) (S : Finset (Fin (a₀ + b₀))) : Finset (Fin b₀) :=
  univ.filter (fun e : Fin b₀ => subVert a₀ b₀ e ∈ S)

lemma card_eq_origPart_add_subPart (a₀ b₀ : ℕ) (S : Finset (Fin (a₀ + b₀))) :
    #S = #(origPart a₀ b₀ S) + #(subPart a₀ b₀ S) := by
  have hS : S = (origPart a₀ b₀ S).map ⟨origVert a₀ b₀, origVert_inj a₀ b₀⟩ ∪
      (subPart a₀ b₀ S).map ⟨subVert a₀ b₀, subVert_inj a₀ b₀⟩ := by
    ext w
    simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk,
      origPart, subPart]
    constructor
    · intro hw
      by_cases hlt : w.val < a₀
      · left
        refine ⟨⟨w.val, hlt⟩, ?_, rfl⟩
        exact hw
      · right
        have hsub : w.val - a₀ < b₀ := by omega
        have heq : subVert a₀ b₀ ⟨w.val - a₀, hsub⟩ = w := by
          ext
          dsimp [subVert]
          omega
        refine ⟨⟨w.val - a₀, hsub⟩, ?_, heq⟩
        rw [heq]
        exact hw
    · rintro (⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩)
      · exact hu
      · exact he
  have hdisj : Disjoint ((origPart a₀ b₀ S).map ⟨origVert a₀ b₀, origVert_inj a₀ b₀⟩)
      ((subPart a₀ b₀ S).map ⟨subVert a₀ b₀, subVert_inj a₀ b₀⟩) := by
    rw [disjoint_iff_ne]
    intro x hx y hy
    simp only [mem_map, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨u, _, rfl⟩
    rcases hy with ⟨e, _, rfl⟩
    exact origVert_ne_subVert a₀ b₀ u e
  calc #S = #((origPart a₀ b₀ S).map ⟨origVert a₀ b₀, origVert_inj a₀ b₀⟩ ∪
        (subPart a₀ b₀ S).map ⟨subVert a₀ b₀, subVert_inj a₀ b₀⟩) := by rw [← hS]
    _ = #(origPart a₀ b₀ S) + #(subPart a₀ b₀ S) := by
        rw [card_union_of_disjoint hdisj, card_map, card_map]

/-- An edge `e : Fin b₀` of the base configuration is incident to `S₀ : Finset (Fin a₀)`
if `B.ep₂ e ∈ S₀` or `∃ u ∈ S₀, B.ep₁ e = Sum.inr u`. -/
def baseIncident (S₀ : Finset (Fin a₀)) (e : Fin b₀) : Prop :=
  B.ep₂ e ∈ S₀ ∨ (∃ u ∈ S₀, B.ep₁ e = Sum.inr u)

instance (S₀ : Finset (Fin a₀)) (e : Fin b₀) : Decidable (B.baseIncident S₀ e) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Number of edges of `B` incident to `S₀ : Finset (Fin a₀)`. -/
def baseEdgeCount (S₀ : Finset (Fin a₀)) : ℕ :=
  ∑ e : Fin b₀, if B.baseIncident S₀ e then 1 else 0

/-- `B` is balanced if `b₀ * #S₀ ≤ a₀ * B.baseEdgeCount S₀` for all `S₀ ⊆ Fin a₀`. -/
def IsBaseBalanced : Prop :=
  ∀ S₀ : Finset (Fin a₀), b₀ * #S₀ ≤ a₀ * B.baseEdgeCount S₀

/-- `B` is strictly balanced if `b₀ * #S₀ < a₀ * B.baseEdgeCount S₀` for all proper nonempty `S₀`. -/
def IsBaseStrictlyBalanced : Prop :=
  B.IsBaseBalanced ∧
    ∀ S₀ : Finset (Fin a₀), S₀.Nonempty → S₀ ≠ univ → b₀ * #S₀ < a₀ * B.baseEdgeCount S₀

lemma baseEdgeCount_empty : B.baseEdgeCount ∅ = 0 := by
  simp [baseEdgeCount, baseIncident]

lemma baseEdgeCount_univ : B.baseEdgeCount univ = b₀ := by
  have h : ∀ e : Fin b₀, B.baseIncident univ e := fun e => Or.inl (mem_univ _)
  simp [baseEdgeCount, h]

lemma isBaseStrictlyBalanced_of_coprime (hB : B.IsBaseBalanced) (hcop : Nat.Coprime a₀ b₀) :
    B.IsBaseStrictlyBalanced := by
  refine ⟨hB, fun S₀ hne hne_univ => ?_⟩
  have hle := hB S₀
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hdvd : a₀ ∣ b₀ * #S₀ := ⟨B.baseEdgeCount S₀, heq⟩
    have hdvdS : a₀ ∣ #S₀ := hcop.dvd_of_dvd_mul_left hdvd
    have hpos : 0 < #S₀ := card_pos.mpr hne
    have hlt_card : #S₀ < a₀ := by
      simpa using card_lt_card (ssubset_univ_iff.mpr hne_univ)
    exact Nat.not_lt.mpr (Nat.le_of_dvd hpos hdvdS) hlt_card

/-- Per-edge subdivision edge count for `S`. -/
def eSub (S : Finset (Fin (a₀ + b₀))) (e : Fin b₀) : ℕ :=
  (if B.edgeBitIncident S (e, false) then 1 else 0) +
    (if B.edgeBitIncident S (e, true) then 1 else 0)

/-- Per-edge indicator of `subVert e ∈ S ∧ baseIncident (origPart S) e`. -/
def v1Sub (S : Finset (Fin (a₀ + b₀))) (e : Fin b₀) : ℕ :=
  if subVert a₀ b₀ e ∈ S ∧ B.baseIncident (origPart a₀ b₀ S) e then 1 else 0

/-- Per-edge indicator of `subVert e ∈ S ∧ ¬ baseIncident (origPart S) e`. -/
def v0Sub (S : Finset (Fin (a₀ + b₀))) (e : Fin b₀) : ℕ :=
  if subVert a₀ b₀ e ∈ S ∧ ¬ B.baseIncident (origPart a₀ b₀ S) e then 1 else 0

lemma subVert_indicator_eq_v1_add_v0 (S : Finset (Fin (a₀ + b₀))) (e : Fin b₀) :
    (if subVert a₀ b₀ e ∈ S then 1 else 0) = B.v1Sub S e + B.v0Sub S e := by
  by_cases h1 : subVert a₀ b₀ e ∈ S <;> by_cases h2 : B.baseIncident (origPart a₀ b₀ S) e <;>
    simp [v1Sub, v0Sub, h1, h2]

lemma v1Sub_le_baseIncident (S : Finset (Fin (a₀ + b₀))) (e : Fin b₀) :
    B.v1Sub S e ≤ (if B.baseIncident (origPart a₀ b₀ S) e then 1 else 0) := by
  by_cases h1 : subVert a₀ b₀ e ∈ S <;> by_cases h2 : B.baseIncident (origPart a₀ b₀ S) e <;>
    simp [v1Sub, h1, h2]

lemma baseIncident_imp_edgeBitIncident (S : Finset (Fin (a₀ + b₀))) (e : Fin b₀)
    (h : B.baseIncident (origPart a₀ b₀ S) e) :
    B.edgeBitIncident S (e, false) ∨ B.edgeBitIncident S (e, true) := by
  rcases h with hep₂ | ⟨u, hu, hep₁⟩
  · right
    right
    simp only [origPart, mem_filter, mem_univ, true_and] at hep₂
    exact ⟨origVert a₀ b₀ (B.ep₂ e), hep₂, rfl⟩
  · left
    right
    simp only [origPart, mem_filter, mem_univ, true_and] at hu
    refine ⟨origVert a₀ b₀ u, hu, ?_⟩
    simp [subEdgeEnd, hep₁]
    rfl

lemma pointwise_eSub_bound (S : Finset (Fin (a₀ + b₀))) (e : Fin b₀) :
    (if B.baseIncident (origPart a₀ b₀ S) e then 1 else 0) +
      B.v1Sub S e + 2 * B.v0Sub S e ≤ B.eSub S e := by
  by_cases h1 : subVert a₀ b₀ e ∈ S
  · have hf : B.edgeBitIncident S (e, false) := Or.inl h1
    have ht : B.edgeBitIncident S (e, true) := Or.inl h1
    by_cases h2 : B.baseIncident (origPart a₀ b₀ S) e <;>
      simp [v1Sub, v0Sub, eSub, h1, h2, hf, ht]
  · by_cases h2 : B.baseIncident (origPart a₀ b₀ S) e
    · rcases B.baseIncident_imp_edgeBitIncident S e h2 with hf | ht
      · simp [v1Sub, v0Sub, eSub, h1, h2, hf]
      · simp [v1Sub, v0Sub, eSub, h1, h2, ht]
    · simp [v1Sub, v0Sub, eSub, h1, h2]

lemma isBalanced_subdivide (hab : a₀ ≤ b₀) (hB : B.IsBaseBalanced) :
    (B.subdivide).IsBalanced := by
  intro S
  rw [B.card_subdivide_edgeFinset]
  set S₀ := origPart a₀ b₀ S
  set V₁ := ∑ e : Fin b₀, B.v1Sub S e
  set V₀ := ∑ e : Fin b₀, B.v0Sub S e
  set I := B.baseEdgeCount S₀
  set E := #((B.subdivide).incidentEdges S)
  have hS_card : #S = #S₀ + V₁ + V₀ := by
    rw [card_eq_origPart_add_subPart a₀ b₀ S, Nat.add_assoc]
    congr 1
    rw [subPart, card_filter]
    calc ∑ e : Fin b₀, (if subVert a₀ b₀ e ∈ S then 1 else 0)
      _ = ∑ e : Fin b₀, (B.v1Sub S e + B.v0Sub S e) :=
          sum_congr rfl (fun e _ => B.subVert_indicator_eq_v1_add_v0 S e)
      _ = V₁ + V₀ := sum_add_distrib
  have hV1 : V₁ ≤ I := sum_le_sum (fun e _ => B.v1Sub_le_baseIncident S e)
  have hE : I + V₁ + 2 * V₀ ≤ E := by
    change I + V₁ + 2 * V₀ ≤ #((B.subdivide).incidentEdges S)
    rw [B.card_subdivide_incidentEdges S]
    calc I + V₁ + 2 * V₀
      _ = ∑ e : Fin b₀, ((if B.baseIncident S₀ e then 1 else 0) +
            B.v1Sub S e + 2 * B.v0Sub S e) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
          rfl
      _ ≤ ∑ e : Fin b₀, B.eSub S e :=
          sum_le_sum (fun e _ => B.pointwise_eSub_bound S e)
  have hbase : b₀ * #S₀ ≤ a₀ * I := hB S₀
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [hS_card]
  nlinarith

lemma isStrictlyBalanced_subdivide (ha₀ : 0 < a₀) (hab : a₀ < b₀)
    (hB : B.IsBaseStrictlyBalanced) :
    (B.subdivide).IsStrictlyBalanced := by
  refine ⟨B.isBalanced_subdivide (le_of_lt hab) hB.1, fun S hne hne_univ => ?_⟩
  rw [B.card_subdivide_edgeFinset]
  set S₀ := origPart a₀ b₀ S
  set V₁ := ∑ e : Fin b₀, B.v1Sub S e
  set V₀ := ∑ e : Fin b₀, B.v0Sub S e
  set I := B.baseEdgeCount S₀
  set E := #((B.subdivide).incidentEdges S)
  have hS_card : #S = #S₀ + V₁ + V₀ := by
    rw [card_eq_origPart_add_subPart a₀ b₀ S, Nat.add_assoc]
    congr 1
    rw [subPart, card_filter]
    calc ∑ e : Fin b₀, (if subVert a₀ b₀ e ∈ S then 1 else 0)
      _ = ∑ e : Fin b₀, (B.v1Sub S e + B.v0Sub S e) :=
          sum_congr rfl (fun e _ => B.subVert_indicator_eq_v1_add_v0 S e)
      _ = V₁ + V₀ := sum_add_distrib
  have hV1 : V₁ ≤ I := sum_le_sum (fun e _ => B.v1Sub_le_baseIncident S e)
  have hE : I + V₁ + 2 * V₀ ≤ E := by
    change I + V₁ + 2 * V₀ ≤ #((B.subdivide).incidentEdges S)
    rw [B.card_subdivide_incidentEdges S]
    calc I + V₁ + 2 * V₀
      _ = ∑ e : Fin b₀, ((if B.baseIncident S₀ e then 1 else 0) +
            B.v1Sub S e + 2 * B.v0Sub S e) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
          rfl
      _ ≤ ∑ e : Fin b₀, B.eSub S e :=
          sum_le_sum (fun e _ => B.pointwise_eSub_bound S e)
  have hbase : b₀ * #S₀ ≤ a₀ * I := hB.1 S₀
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hab)
  have hd_pos : 0 < d := by omega
  by_contra hnot_lt
  have heq_global : (#S₀ + V₁ + V₀) * (2 * b₀) = (a₀ + b₀) * E := by
    have hle : #S * (2 * b₀) ≤ (a₀ + b₀) * E := by
      rw [← B.card_subdivide_edgeFinset]
      exact B.isBalanced_subdivide (le_of_lt hab) hB.1 S
    rw [hS_card] at hle hnot_lt
    omega
  have hV0_zero : V₀ = 0 := by nlinarith
  have hV1_eq_I : V₁ = I := by nlinarith
  have hbase_eq : b₀ * #S₀ = a₀ * I := by nlinarith
  by_cases hS0_empty : S₀ = ∅
  · have hI0 : I = 0 := by
      change B.baseEdgeCount S₀ = 0
      rw [hS0_empty, B.baseEdgeCount_empty]
    have hS0_card : #S₀ = 0 := card_eq_zero.mpr hS0_empty
    have hS_pos : 0 < #S := card_pos.mpr hne
    omega
  · by_cases hS0_univ : S₀ = univ
    · have hIb : I = b₀ := by
        change B.baseEdgeCount S₀ = b₀
        rw [hS0_univ, B.baseEdgeCount_univ]
      have hS0_card : #S₀ = a₀ := by
        rw [hS0_univ, card_univ, Fintype.card_fin]
      have hS_lt : #S < a₀ + b₀ := by
        simpa using card_lt_card (ssubset_univ_iff.mpr hne_univ)
      omega
    · have hstrict := hB.2 S₀ (nonempty_iff_ne_empty.mpr hS0_empty) hS0_univ
      exact absurd hbase_eq (ne_of_lt hstrict)

end EdgeIndexedBase

section BaseTree

/-- Ceiling `⌈(q * k) / a₀⌉` written in integer arithmetic as `(q * k + a₀ - 1) / a₀`. -/
def baseJ (a₀ k q : ℕ) : ℕ :=
  (q * k + a₀ - 1) / a₀

/-- Remainder `a₀ * baseJ a₀ k q - q * k ∈ {0, ..., a₀ - 1}`. -/
def baseR (a₀ k q : ℕ) : ℕ :=
  a₀ * baseJ a₀ k q - q * k

lemma baseJ_bounds {a₀ k : ℕ} (ha₀ : 0 < a₀) (q : ℕ) :
    q * k ≤ a₀ * baseJ a₀ k q ∧ a₀ * baseJ a₀ k q + 1 ≤ q * k + a₀ := by
  dsimp [baseJ]
  have hdiv := Nat.div_add_mod (q * k + a₀ - 1) a₀
  have hmod := Nat.mod_lt (q * k + a₀ - 1) ha₀
  omega

lemma div_lt_iff_lt_baseJ {a₀ k : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k) (j q : ℕ) :
    (j * a₀) / k < q ↔ j < baseJ a₀ k q := by
  rw [Nat.div_lt_iff_lt_mul hk]
  have hb := baseJ_bounds ha₀ (k := k) q
  constructor <;> intro h <;> nlinarith

lemma div_eq_iff_baseJ {a₀ k : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k) (j q : ℕ) :
    (j * a₀) / k = q ↔ baseJ a₀ k q ≤ j ∧ j < baseJ a₀ k (q + 1) := by
  have h1 := div_lt_iff_lt_baseJ ha₀ hk j q
  have h2 := div_lt_iff_lt_baseJ ha₀ hk j (q + 1)
  omega

lemma baseJ_zero {a₀ k : ℕ} (ha₀ : 0 < a₀) : baseJ a₀ k 0 = 0 := by
  have h := (baseJ_bounds ha₀ (k := k) 0).2
  nlinarith

lemma baseJ_self {a₀ k : ℕ} (ha₀ : 0 < a₀) : baseJ a₀ k a₀ = k := by
  have h1 := (baseJ_bounds ha₀ (k := k) a₀).1
  have h2 := (baseJ_bounds ha₀ (k := k) a₀).2
  nlinarith

lemma baseR_zero {a₀ k : ℕ} (ha₀ : 0 < a₀) : baseR a₀ k 0 = 0 := by
  simp [baseR, baseJ_zero ha₀]

lemma baseR_self {a₀ k : ℕ} (ha₀ : 0 < a₀) : baseR a₀ k a₀ = 0 := by
  simp [baseR, baseJ_self ha₀]

lemma baseR_lt {a₀ k : ℕ} (ha₀ : 0 < a₀) (q : ℕ) : baseR a₀ k q < a₀ := by
  have h1 := (baseJ_bounds ha₀ (k := k) q).1
  have h2 := (baseJ_bounds ha₀ (k := k) q).2
  dsimp [baseR]
  omega

lemma baseJ_mono {a₀ k : ℕ} (ha₀ : 0 < a₀) (q : ℕ) :
    baseJ a₀ k q ≤ baseJ a₀ k (q + 1) := by
  have h1 := (baseJ_bounds ha₀ (k := k) q).2
  have h2 := (baseJ_bounds ha₀ (k := k) (q + 1)).1
  nlinarith

lemma baseJ_step_eq {a₀ k : ℕ} (ha₀ : 0 < a₀) (q : ℕ) :
    a₀ * (baseJ a₀ k (q + 1) - baseJ a₀ k q) + baseR a₀ k q = k + baseR a₀ k (q + 1) := by
  have hle := baseJ_mono ha₀ (k := k) q
  have hle_mul : a₀ * baseJ a₀ k q ≤ a₀ * baseJ a₀ k (q + 1) := Nat.mul_le_mul_left _ hle
  have h1 := (baseJ_bounds ha₀ (k := k) q).1
  have h2 := (baseJ_bounds ha₀ (k := k) (q + 1)).1
  have hmul : a₀ * (baseJ a₀ k (q + 1) - baseJ a₀ k q) =
      a₀ * baseJ a₀ k (q + 1) - a₀ * baseJ a₀ k q := Nat.mul_sub_left_distrib _ _ _
  have hqk : (q + 1) * k = q * k + k := by ring
  dsimp [baseR]
  omega

lemma card_leaf_fiber {a₀ k : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k) (q : Fin a₀) :
    #(univ.filter (fun j : Fin k => (j.val * a₀) / k = q.val)) =
      baseJ a₀ k (q.val + 1) - baseJ a₀ k q.val := by
  have hmap : (univ.filter (fun j : Fin k => (j.val * a₀) / k = q.val)).map
      ⟨Fin.val, Fin.val_injective⟩ =
      Finset.Ico (baseJ a₀ k q.val) (baseJ a₀ k (q.val + 1)) := by
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_Ico]
    constructor
    · rintro ⟨⟨j, hj⟩, hdiv, rfl⟩
      exact (div_eq_iff_baseJ ha₀ hk j q.val).mp hdiv
    · intro hj
      have hdiv : (j * a₀) / k = q.val := (div_eq_iff_baseJ ha₀ hk j q.val).mpr hj
      have hjk : j < k := by
        have hlt_a : (j * a₀) / k < a₀ := hdiv ▸ q.isLt
        have := (Nat.div_lt_iff_lt_mul hk).mp hlt_a
        nlinarith
      exact ⟨⟨j, hjk⟩, hdiv, rfl⟩
  rw [← card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Nat.card_Ico]

/-- Leaf endpoint `⟨(j * a₀) / k, _⟩` in `Fin a₀` for leaf `j : Fin k`. -/
def leafEnd {a₀ k : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k) (j : Fin k) : Fin a₀ :=
  ⟨(j.val * a₀) / k, by
    rw [Nat.div_lt_iff_lt_mul hk]
    have := j.isLt
    nlinarith⟩

/-- The base caterpillar configuration `baseTree a₀ k` with `k + 1` roots, `a₀` non-roots,
and `a₀ + k` edges. -/
def baseTree (a₀ k : ℕ) (ha₀ : 0 < a₀) (hk : 0 < k) :
    EdgeIndexedBase (k + 1) a₀ (a₀ + k) where
  ep₁ e :=
    if h : e.val < a₀ then
      if h1 : e.val + 1 < a₀ then
        Sum.inr ⟨e.val + 1, h1⟩
      else
        Sum.inl ⟨k, Nat.lt_succ_self k⟩
    else
      Sum.inl ⟨e.val - a₀, by omega⟩
  ep₂ e :=
    if h : e.val < a₀ then
      ⟨e.val, h⟩
    else
      leafEnd ha₀ hk ⟨e.val - a₀, by omega⟩
  ep_ne e := by
    dsimp
    split_ifs with h h1
    · intro heq
      have hval : e.val + 1 = e.val := congrArg Fin.val (Sum.inr.inj heq)
      omega
    · intro heq; exact nomatch heq
    · intro heq; exact nomatch heq

/-- Indicator of `⟨q, h⟩ ∈ S₀` extended by `0` for `q ≥ a₀`. -/
def inS₀ {a₀ : ℕ} (S₀ : Finset (Fin a₀)) (q : ℕ) : ℕ :=
  if h : q < a₀ then (if ⟨q, h⟩ ∈ S₀ then 1 else 0) else 0

/-- Indicator of a spine crossing `⟨q, _⟩ ∉ S₀ ∧ ⟨q + 1, _⟩ ∈ S₀`. -/
def stepS₀ {a₀ : ℕ} (S₀ : Finset (Fin a₀)) (q : ℕ) : ℕ :=
  if h : q + 1 < a₀ then
    if ⟨q, by omega⟩ ∉ S₀ ∧ ⟨q + 1, h⟩ ∈ S₀ then 1 else 0
  else 0

lemma chain_edge_bound {a₀ k : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    (S₀ : Finset (Fin a₀)) (q : Fin a₀) :
    inS₀ S₀ q.val + stepS₀ S₀ q.val ≤
      if (baseTree a₀ k ha₀ hk).baseIncident S₀ (Fin.castAdd k q) then 1 else 0 := by
  have hep₂ : (baseTree a₀ k ha₀ hk).ep₂ (Fin.castAdd k q) = q := by
    dsimp [baseTree]
    rw [dif_pos q.isLt]
  by_cases hq : q ∈ S₀
  · have hinc : (baseTree a₀ k ha₀ hk).baseIncident S₀ (Fin.castAdd k q) := by
      left
      rw [hep₂]
      exact hq
    have hin : inS₀ S₀ q.val = 1 := by simp [inS₀, q.isLt, hq]
    have hstep : stepS₀ S₀ q.val = 0 := by
      dsimp [stepS₀]
      split_ifs with h1 h2
      · exfalso; exact h2.1 hq
      · rfl
      · rfl
    simp [hinc, hin, hstep]
  · have hin : inS₀ S₀ q.val = 0 := by simp [inS₀, q.isLt, hq]
    by_cases h1 : q.val + 1 < a₀
    · by_cases hq1 : (⟨q.val + 1, h1⟩ : Fin a₀) ∈ S₀
      · have hinc : (baseTree a₀ k ha₀ hk).baseIncident S₀ (Fin.castAdd k q) := by
          right
          refine ⟨⟨q.val + 1, h1⟩, hq1, ?_⟩
          dsimp [baseTree]
          rw [dif_pos q.isLt, dif_pos h1]
        have hstep : stepS₀ S₀ q.val = 1 := by
          dsimp [stepS₀]
          rw [dif_pos h1, if_pos ⟨hq, hq1⟩]
        simp [hinc, hin, hstep]
      · have hstep : stepS₀ S₀ q.val = 0 := by
          dsimp [stepS₀]
          rw [dif_pos h1, if_neg (by tauto)]
        simp [hin, hstep]
    · have hstep : stepS₀ S₀ q.val = 0 := by simp [stepS₀, h1]
      simp [hin, hstep]

lemma leaf_edge_sum {a₀ k : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k) (S₀ : Finset (Fin a₀)) :
    (∑ j : Fin k, if (baseTree a₀ k ha₀ hk).baseIncident S₀ (Fin.natAdd a₀ j) then 1 else 0) =
      ∑ q : Fin a₀, inS₀ S₀ q.val * (baseJ a₀ k (q.val + 1) - baseJ a₀ k q.val) := by
  have hleaf : ∀ j : Fin k,
      (baseTree a₀ k ha₀ hk).baseIncident S₀ (Fin.natAdd a₀ j) ↔ leafEnd ha₀ hk j ∈ S₀ := by
    intro j
    have hnot : ¬ a₀ + j.val < a₀ := by omega
    constructor
    · rintro (hep₂ | ⟨u, _, hep₁⟩)
      · dsimp [baseTree] at hep₂
        rw [dif_neg hnot] at hep₂
        simpa using hep₂
      · dsimp [baseTree] at hep₁
        rw [dif_neg hnot] at hep₁
        exact nomatch hep₁
    · intro hj
      left
      dsimp [baseTree]
      rw [dif_neg hnot]
      simpa using hj
  calc (∑ j : Fin k, if (baseTree a₀ k ha₀ hk).baseIncident S₀ (Fin.natAdd a₀ j) then 1 else 0)
    _ = ∑ j : Fin k, if leafEnd ha₀ hk j ∈ S₀ then 1 else 0 := by
        refine sum_congr rfl (fun j _ => ?_)
        by_cases h : leafEnd ha₀ hk j ∈ S₀ <;> simp [hleaf j, h]
    _ = ∑ j : Fin k, ∑ q : Fin a₀, (if q ∈ S₀ then (if leafEnd ha₀ hk j = q then 1 else 0) else 0) := by
        refine sum_congr rfl (fun j _ => ?_)
        have := (sum_ite_eq univ (leafEnd ha₀ hk j) (fun q => if q ∈ S₀ then 1 else 0)).symm
        rw [if_pos (mem_univ _)] at this
        refine this.trans (sum_congr rfl (fun q _ => ?_))
        by_cases hq : q ∈ S₀ <;> by_cases hjeq : leafEnd ha₀ hk j = q <;> simp [hq, hjeq]
    _ = ∑ q : Fin a₀, ∑ j : Fin k, (if q ∈ S₀ then (if leafEnd ha₀ hk j = q then 1 else 0) else 0) :=
        sum_comm
    _ = ∑ q : Fin a₀, inS₀ S₀ q.val * (baseJ a₀ k (q.val + 1) - baseJ a₀ k q.val) := by
        refine sum_congr rfl (fun q _ => ?_)
        have hfib : (∑ j : Fin k, if leafEnd ha₀ hk j = q then 1 else 0) =
            baseJ a₀ k (q.val + 1) - baseJ a₀ k q.val := by
          rw [← card_leaf_fiber ha₀ hk q, card_filter]
          refine sum_congr rfl (fun j _ => ?_)
          simp [leafEnd, Fin.ext_iff]
        by_cases hq : q ∈ S₀
        · simp [inS₀, q.isLt, hq, hfib]
        · simp [inS₀, q.isLt, hq]

lemma pointwise_telescope_bound {a₀ k : ℕ} (ha₀ : 0 < a₀) (S₀ : Finset (Fin a₀))
    {q : ℕ} (hq_lt : q < a₀) :
    k * inS₀ S₀ q + inS₀ S₀ (q + 1) * baseR a₀ k (q + 1) ≤
      a₀ * (inS₀ S₀ q * (baseJ a₀ k (q + 1) - baseJ a₀ k q) + stepS₀ S₀ q) +
        inS₀ S₀ q * baseR a₀ k q := by
  by_cases hq : (⟨q, hq_lt⟩ : Fin a₀) ∈ S₀
  · have hin : inS₀ S₀ q = 1 := by simp [inS₀, hq_lt, hq]
    have hin1 : inS₀ S₀ (q + 1) ≤ 1 := by
      dsimp [inS₀]
      split_ifs <;> omega
    have hstep_eq := baseJ_step_eq ha₀ (k := k) q
    rw [hin]
    nlinarith
  · have hin : inS₀ S₀ q = 0 := by simp [inS₀, hq_lt, hq]
    by_cases h1 : q + 1 < a₀
    · by_cases hq1 : (⟨q + 1, h1⟩ : Fin a₀) ∈ S₀
      · have hin1 : inS₀ S₀ (q + 1) = 1 := by simp [inS₀, h1, hq1]
        have hstep : stepS₀ S₀ q = 1 := by
          dsimp [stepS₀]
          rw [dif_pos h1, if_pos ⟨hq, hq1⟩]
        have hR : baseR a₀ k (q + 1) < a₀ := baseR_lt ha₀ (q + 1)
        rw [hin, hin1, hstep]
        omega
      · have hin1 : inS₀ S₀ (q + 1) = 0 := by simp [inS₀, h1, hq1]
        rw [hin, hin1]
        omega
    · have hin1 : inS₀ S₀ (q + 1) = 0 := by simp [inS₀, h1]
      rw [hin, hin1]
      omega

lemma isBaseBalanced_baseTree {a₀ k : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k) :
    (baseTree a₀ k ha₀ hk).IsBaseBalanced := by
  intro S₀
  set B := baseTree a₀ k ha₀ hk
  have hsplit : B.baseEdgeCount S₀ =
      (∑ q : Fin a₀, if B.baseIncident S₀ (Fin.castAdd k q) then 1 else 0) +
      (∑ j : Fin k, if B.baseIncident S₀ (Fin.natAdd a₀ j) then 1 else 0) := by
    dsimp [EdgeIndexedBase.baseEdgeCount]
    exact Fin.sum_univ_add _
  have hchain : ∑ q : Fin a₀, (inS₀ S₀ q.val + stepS₀ S₀ q.val) ≤
      ∑ q : Fin a₀, if B.baseIncident S₀ (Fin.castAdd k q) then 1 else 0 :=
    sum_le_sum (fun q _ => chain_edge_bound ha₀ hk S₀ q)
  have hleaf := leaf_edge_sum ha₀ hk S₀
  have hcard_S₀ : #S₀ = ∑ q : Fin a₀, inS₀ S₀ q.val := by
    have hfilter : S₀ = univ.filter (fun q : Fin a₀ => q ∈ S₀) := by ext; simp
    conv_lhs => rw [hfilter]
    rw [card_filter]
    refine sum_congr rfl (fun q _ => ?_)
    simp [inS₀, q.isLt]
  set f : ℕ → ℕ := fun q => inS₀ S₀ q * baseR a₀ k q
  have hf0 : f 0 = 0 := by simp [f, baseR_zero ha₀]
  have hfa : f a₀ = 0 := by simp [f, baseR_self ha₀]
  have hf_shift : ∑ q ∈ range a₀, f (q + 1) = ∑ q ∈ range a₀, f q := by
    have h1 := sum_range_succ f a₀
    have h2 := sum_range_succ' f a₀
    omega
  have hsum_tele : ∑ q ∈ range a₀, (k * inS₀ S₀ q + f (q + 1)) ≤
      ∑ q ∈ range a₀, (a₀ * (inS₀ S₀ q * (baseJ a₀ k (q + 1) - baseJ a₀ k q) + stepS₀ S₀ q) + f q) := by
    refine sum_le_sum (fun q hq => ?_)
    exact pointwise_telescope_bound ha₀ S₀ (mem_range.mp hq)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hf_shift] at hsum_tele
  have hk_bound : k * (∑ q ∈ range a₀, inS₀ S₀ q) ≤
      a₀ * ∑ q ∈ range a₀, (inS₀ S₀ q * (baseJ a₀ k (q + 1) - baseJ a₀ k q) + stepS₀ S₀ q) := by
    omega
  rw [← Fin.sum_univ_eq_sum_range (fun q => inS₀ S₀ q),
      ← Fin.sum_univ_eq_sum_range (fun q => inS₀ S₀ q * (baseJ a₀ k (q + 1) - baseJ a₀ k q) + stepS₀ S₀ q),
      sum_add_distrib, ← hcard_S₀, ← hleaf] at hk_bound
  rw [sum_add_distrib, ← hcard_S₀] at hchain
  rw [hsplit]
  nlinarith

lemma isBaseStrictlyBalanced_baseTree {a₀ k : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    (hcop : Nat.Coprime a₀ (a₀ + k)) :
    (baseTree a₀ k ha₀ hk).IsBaseStrictlyBalanced :=
  (baseTree a₀ k ha₀ hk).isBaseStrictlyBalanced_of_coprime
    (isBaseBalanced_baseTree ha₀ hk) hcop

lemma isStrictlyBalanced_baseTree_subdivide {a₀ k : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    (hcop : Nat.Coprime a₀ (a₀ + k)) :
    ((baseTree a₀ k ha₀ hk).subdivide).IsStrictlyBalanced :=
  (baseTree a₀ k ha₀ hk).isStrictlyBalanced_subdivide ha₀ (by omega)
    (isBaseStrictlyBalanced_baseTree ha₀ hk hcop)

lemma isStrictlyBalanced_baseTree_subdivide_densifyIter {a₀ k d : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    (hcop : Nat.Coprime a₀ (a₀ + k)) :
    (((baseTree a₀ k ha₀ hk).subdivide).densifyIter d).IsStrictlyBalanced :=
  ((baseTree a₀ k ha₀ hk).subdivide).isStrictlyBalanced_densifyIter
    (isStrictlyBalanced_baseTree_subdivide ha₀ hk hcop) d

end BaseTree

end Erdos571
