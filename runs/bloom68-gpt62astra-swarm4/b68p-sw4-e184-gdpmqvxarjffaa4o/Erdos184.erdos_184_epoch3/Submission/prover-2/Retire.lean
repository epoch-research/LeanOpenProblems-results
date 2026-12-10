import Submission.Core
import Submission.Cost

/-!
# Retiring the edges incident to a light vertex set

Restrict to the closed neighborhood of the retired vertices before applying weighted
pruning. The surviving induced graph satisfies the dense bound. The crossing edges
of the pruning cut, and then the crossing edges of the peeled vertex cover, are each
bipartite. Only the graph internal to the peeled part of the cover needs a log bound.
-/

open SimpleGraph

namespace Erdos184

universe u

variable {V : Type u}

/-- The spanning graph consisting of the edges of `G` incident to `S`. -/
def hitGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1.ne rfl

@[simp] theorem hitGraph_adj {G : SimpleGraph V} {S : Finset V} {x y : V} :
    (hitGraph G S).Adj x y ↔ G.Adj x y ∧ (x ∈ S ∨ y ∈ S) := Iff.rfl

theorem hitGraph_le (G : SimpleGraph V) (S : Finset V) : hitGraph G S ≤ G := fun _ _ h ↦ h.1

/-- Removing the hit graph leaves precisely the edges with both endpoints outside `S`. -/
@[simp high] theorem sdiff_hitGraph_adj {G : SimpleGraph V} {S : Finset V} {x y : V} :
    (G \ hitGraph G S).Adj x y ↔ G.Adj x y ∧ x ∉ S ∧ y ∉ S := by
  rw [sdiff_adj, hitGraph_adj]
  tauto

theorem hitGraph_singleton_isBipartite (G : SimpleGraph V) (v : V) :
    (hitGraph G {v}).IsBipartite := by
  apply IsBipartiteWith.isBipartite (s := {v}) (t := ({v} : Set V)ᶜ)
  refine ⟨disjoint_compl_right, fun {x y} h ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  rcases h.2 with hx | hy
  · have e := Finset.mem_singleton.mp hx
    exact Or.inl ⟨e, fun f ↦ h.ne (e.trans f.symm)⟩
  · have f := Finset.mem_singleton.mp hy
    exact Or.inr ⟨fun e ↦ h.ne (e.trans f.symm), f⟩

variable [Fintype V]

open scoped Classical in
theorem support_hitGraph_subset (G : SimpleGraph V) (S : Finset V) :
    (hitGraph G S).support ⊆ (↑(S.biUnion (G.neighborFinset ·) ∪ S) : Set V) := by
  rintro x ⟨y, h⟩
  rcases (hitGraph_adj.mp h).2 with hx | hy
  · exact Finset.mem_union_right _ hx
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨y, hy, (G.mem_neighborFinset y x).mpr h.1.symm⟩)

open scoped Classical in
/-- On the incident vertices, restriction to any set containing the hit graph's support
preserves the original degrees. -/
theorem degree_induce_hitGraph_of_mem (G : SimpleGraph V) (S U : Finset V)
    (hs : (hitGraph G S).support ⊆ (U : Set V)) (v : U) (hv : (v : V) ∈ S) :
    ((hitGraph G S).induce (U : Set V)).degree v = G.degree v := by
  apply degree_transfer_subtype G U
  · intro w hw
    exact hs ((show (hitGraph G S).Adj v w from ⟨hw, Or.inl hv⟩).mem_support_right)
  · intro w
    simp only [induce_adj, hitGraph_adj, hv, true_or, and_true]

open scoped Classical in
/-- Pay one bipartite layer to split into the induced graphs on the sides of a cut. -/
private theorem cost_split (J : SimpleGraph V) (A : Finset V) {b : ℕ}
    (hb : BipartiteBound.{u} b) :
    cost J ≤ cost (coreSpanning J A) + cost (coreSpanning J Aᶜ) + b * Fintype.card V := by
  let K := coreSpanning J A
  let L := coreSpanning J Aᶜ
  let C := J.between (A : Set V) (A : Set V)ᶜ
  have hL : L ≤ J \ K := by
    intro x y h
    simp only [L, coreSpanning_adj, Finset.mem_compl] at h
    simp only [sdiff_adj, K, coreSpanning_adj]
    tauto
  have hC : (J \ K) \ L = C := by
    ext x y
    simp only [sdiff_adj, K, L, coreSpanning_adj, Finset.mem_compl, C, between_adj,
      Set.mem_compl_iff, Finset.mem_coe]
    tauto
  have h₁ : cost J ≤ cost K + cost (J \ K) := cost_le_add_sdiff (coreSpanning_le J A)
  have h₂ := cost_le_add_sdiff hL
  rw [hC] at h₂
  have h₃ : cost C ≤ b * Fintype.card V := hb _ (between_isBipartite disjoint_compl_right)
  change cost J ≤ cost K + cost L + b * Fintype.card V
  omega

open scoped Classical in
/-- After removing the edges internal to a vertex cover, a single bipartite layer suffices. -/
private theorem cost_of_cover (J : SimpleGraph V) (P : Finset V) {b : ℕ}
    (hb : BipartiteBound.{u} b) (hhit : ∀ ⦃x y⦄, J.Adj x y → x ∈ P ∨ y ∈ P) :
    cost J ≤ b * P.card * (Nat.log 2 P.card + 1) + b * Fintype.card V := by
  have hempty : coreSpanning J Pᶜ = ⊥ := by
    ext x y
    simp only [coreSpanning_adj, Finset.mem_compl, bot_adj, iff_false]
    rintro ⟨h, hx, hy⟩
    exact (hhit h).elim hx hy
  have hs : (coreSpanning J P).support ⊆ (P : Set V) := by
    rintro x ⟨y, h⟩
    exact (coreSpanning_adj.mp h).2.1
  have h := cost_split J P hb
  rw [hempty, cost_bot, Nat.add_zero] at h
  exact h.trans (Nat.add_le_add_right (cost_le_log_on_support hb _ P hs) _)

open scoped Classical in
/-- Work entirely on the small ambient type. The two cut costs use its order, whereas
only the peeled vertices of `A` enter the logarithmic charge. -/
private theorem cost_of_light_cover {b D : ℕ} (hb : BipartiteBound.{u} b)
    (hd : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      (∀ v, Fintype.card W ^ 99 ≤ (H.degree v) ^ 100) → cost H ≤ D * Fintype.card W)
    (J : SimpleGraph V) (A : Finset V) (hV : Fintype.card V ≤ 3 * A.card)
    (hhit : ∀ ⦃x y⦄, J.Adj x y → x ∈ A ∨ y ∈ A) (hpos : ∀ v ∈ A, 0 < J.degree v)
    (hlight : (∑ v ∈ A, degreeWeight (J.degree v)) ≤ 1) :
    cost J ≤ (3 * D + 312531 * b) * A.card := by
  obtain ⟨T, hdense, hsmall⟩ := exists_weighted_pruned_core_decidable J A hV hpos hlight
  let K := coreSpanning J T
  let L := coreSpanning J Tᶜ
  let P := A \ T
  have hT : Fintype.card (T : Set V) = T.card := Fintype.card_coe T
  have hK : cost K ≤ D * Fintype.card V := by
    calc
      cost K ≤ cost (J.induce (T : Set V)) := cost_map_le (.subtype _) _
      _ ≤ D * Fintype.card (T : Set V) := hd _ (fun v ↦ by
        rw [hT]
        simpa only [Fintype.card_coe, degree_eq_ncard] using hdense v)
      _ ≤ D * Fintype.card V := by
        rw [hT]
        exact Nat.mul_le_mul_left _ (Finset.card_le_univ T)
  have hhitL : ∀ ⦃x y⦄, L.Adj x y → x ∈ P ∨ y ∈ P := by
    intro x y h
    obtain ⟨hJ, hx, hy⟩ := coreSpanning_adj.mp h
    exact (hhit hJ).imp (fun ha ↦ Finset.mem_sdiff.mpr ⟨ha, Finset.mem_compl.mp hx⟩)
      (fun ha ↦ Finset.mem_sdiff.mpr ⟨ha, Finset.mem_compl.mp hy⟩)
  have hP : b * P.card * (Nat.log 2 P.card + 1) ≤ b * (312525 * A.card) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left b hsmall
  have hL := (cost_of_cover L P hb hhitL).trans (Nat.add_le_add_right hP _)
  calc
    cost J ≤ cost K + cost L + b * Fintype.card V := cost_split J T hb
    _ ≤ D * Fintype.card V + (b * (312525 * A.card) + b * Fintype.card V) + b * Fintype.card V :=
      Nat.add_le_add_right (Nat.add_le_add hK hL) _
    _ = (D + 2 * b) * Fintype.card V + b * (312525 * A.card) := by ring
    _ ≤ (D + 2 * b) * (3 * A.card) + b * (312525 * A.card) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hV) _
    _ = (3 * D + 312531 * b) * A.card := by ring

open scoped Classical in
/-- Retire all edges incident to `S` at linear cost in `S.card`, provided its outside
neighborhood is small and `S` either is a singleton or has degree weight at most one. -/
theorem cost_retire {b D : ℕ} (hb : BipartiteBound.{u} b)
    (hd : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      (∀ v, Fintype.card W ^ 99 ≤ (H.degree v) ^ 100) → cost H ≤ D * Fintype.card W)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hN : (S.biUnion (G.neighborFinset ·) \ S).card ≤ 2 * S.card)
    (hpos : ∀ v ∈ S, 0 < G.degree v)
    (hcase : S.card = 1 ∨ (∑ v ∈ S, degreeWeight (G.degree v)) ≤ 1) :
    cost (hitGraph G S) ≤ (3 * D + 312531 * b + 3) * S.card := by
  let U := S.biUnion (G.neighborFinset ·) ∪ S
  have hU : U.card ≤ 3 * S.card := by
    dsimp only [U]
    rw [← Finset.card_sdiff_add_card]
    omega
  have hs : (hitGraph G S).support ⊆ (U : Set V) := support_hitGraph_subset G S
  rcases hcase with hone | hlight
  · obtain ⟨v, hS⟩ := Finset.card_eq_one.mp hone
    have hbip : (hitGraph G S).IsBipartite := hS ▸ hitGraph_singleton_isBipartite G v
    calc
      cost (hitGraph G S) ≤ b * U.card := cost_le_bipartite_on_support hb hbip U hs
      _ ≤ b * (3 * S.card) := Nat.mul_le_mul_left b hU
      _ = 3 * b * S.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · let J : SimpleGraph U := (hitGraph G S).induce (U : Set V)
    let A := S.subtype (· ∈ U)
    have hSU : S ⊆ U := Finset.subset_union_right
    have hA : A.card = S.card := by
      dsimp only [A]
      rw [Finset.card_subtype, Finset.filter_true_of_mem (fun _ hx ↦ hSU hx)]
    have hV : Fintype.card U ≤ 3 * A.card := by rwa [Fintype.card_coe, hA]
    have hhit : ∀ ⦃x y⦄, J.Adj x y → x ∈ A ∨ y ∈ A := by
      intro x y h
      exact (hitGraph_adj.mp (induce_adj.mp h)).2.imp Finset.mem_subtype.mpr Finset.mem_subtype.mpr
    have hdeg (v : U) (hv : v ∈ A) : J.degree v = G.degree v :=
      degree_induce_hitGraph_of_mem G S U hs v (Finset.mem_subtype.mp hv)
    have hposJ (v : U) (hv : v ∈ A) : 0 < J.degree v := by
      rw [hdeg v hv]
      exact hpos _ (Finset.mem_subtype.mp hv)
    have hlightJ : (∑ v ∈ A, degreeWeight (J.degree v)) ≤ 1 := by
      calc
        _ = ∑ v ∈ A, degreeWeight (G.degree (v : V)) :=
          Finset.sum_congr rfl fun v hv ↦ congrArg degreeWeight (hdeg v hv)
        _ = ∑ v ∈ S, degreeWeight (G.degree v) :=
          Finset.sum_subtype_of_mem (fun v : V ↦ degreeWeight (G.degree v)) (fun _ hx ↦ hSU hx)
        _ ≤ 1 := hlight
    calc
      cost (hitGraph G S) ≤ cost J := cost_le_induce_of_support_subset _ U hs
      _ ≤ (3 * D + 312531 * b) * A.card := cost_of_light_cover hb hd J A hV hhit hposJ hlightJ
      _ ≤ _ := by rw [hA]; exact Nat.mul_le_mul_right _ (by omega)

open scoped Classical in
/-- Instance-parametric form of `cost_retire` when the caller has equality and
adjacency decisions (so its neighbor finsets need not be the classical ones). -/
theorem cost_retire_decidable {b D : ℕ} (hb : BipartiteBound.{u} b)
    (hd : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      (∀ v, Fintype.card W ^ 99 ≤ (H.degree v) ^ 100) → cost H ≤ D * Fintype.card W)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hN : (S.biUnion (G.neighborFinset ·) \ S).card ≤ 2 * S.card)
    (hpos : ∀ v ∈ S, 0 < G.degree v)
    (hcase : S.card = 1 ∨ (∑ v ∈ S, degreeWeight (G.degree v)) ≤ 1) :
    cost (hitGraph G S) ≤ (3 * D + 312531 * b + 3) * S.card :=
  cost_retire hb hd G S (by convert! hN)
    (fun v hv ↦ by simpa only [degree_eq_ncard] using hpos v hv)
    (by simpa only [degree_eq_ncard] using hcase)

end Erdos184
