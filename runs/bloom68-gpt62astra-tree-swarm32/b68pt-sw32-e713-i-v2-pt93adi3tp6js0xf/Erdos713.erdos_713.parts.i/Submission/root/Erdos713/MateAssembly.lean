import Submission.Erdos713.MateReroute
import Submission.Erdos713.RoleSchedule

/-! # Simultaneous rerouting of the books belonging to the role vertices

The initial marks need only be light at all roles. A newly rerouted list avoids the initial
marks and every previous list, and its marks are light at every other role. -/

namespace E713.RoleMate

open Finset SimpleGraph
open scoped Classical

/-- A usable role-book assignment. The supports of the books can be passed as occupied
sets to subsequent packing arguments. -/
structure Picks {I X : Type*} [DecidableEq X] (N : I → Finset X)
    (Q : I → X → ℕ → Type*) (support : ∀ {i z l}, Q i z l → Finset X)
    (len : ℕ) (U S : Finset X) where
  mate : I ↪ X
  cert : ∀ i, Q i (mate i) len
  candidate : ∀ i, mate i ∈ N i
  fresh : ∀ i, mate i ∉ U
  spare : ∀ i, Disjoint (support (cert i)) S
  sep : Pairwise fun i j ↦ Disjoint (support (cert i)) (support (cert j))
  core : ∀ i, Disjoint (support (cert i)) U
  no_mate : ∀ i j, mate i ∉ support (cert j)

set_option maxHeartbeats 2000000 in
/-- Assemble the role books using one canonical raw book per candidate edge, a small failure
budget at each pair of distinct roles, and a local rerouting rule. All cardinality costs are
uniform in the identity of the previously chosen mates. `D i` is the set of labels with high
codegree at the role `a i`. -/
theorem assemble {I X : Type*} [Fintype I] [Fintype X]
    (G : SimpleGraph X) [DecidableRel G.Adj]
    (a : I → X) (N D : I → Finset X) (Q : I → X → ℕ → Type*)
    (support : ∀ {i z l}, Q i z l → Finset X)
    (raw : I → X → Finset X) (safe : I → Finset X → X → Prop) (U₀ S₀ : Finset X)
    (len q K s H b J Umax Smax : ℕ)
    (hN : ∀ i, N i ⊆ G.neighborFinset (a i))
    (hraw : ∀ i z, z ∈ N i → ∃ e : Q i z q, support e ⊆ raw i z)
    (hbad : ∀ i j, i ≠ j → ((N i).filter fun z ↦ ¬Disjoint (raw i z) (D j)).card ≤ b)
    (hbase : ∀ i w, w ∈ S₀ → w ∉ D i) (hD : ∀ i, (D i).card ≤ J)
    (hlight : ∀ i w, w ∉ D i → ((G.neighborFinset (a i)) ∩ (G.neighborFinset w)).card ≤ H)
    (hunsafe : ∀ i (S : Finset X), S.card ≤ Smax → (∀ w ∈ S, w ∉ D i) →
      ((G.neighborFinset (a i)).filter (fun z ↦ ¬safe i S z)).card ≤ S.card * (1 + 2*s*(K+1)))
    (hU : U₀.card + Fintype.card I ≤ Umax) (hS : S₀.card + Fintype.card I*(2*len) ≤ Smax)
    (hK : Smax + Fintype.card I * J + Umax + 2*q ≤ K) (hcap : len + Umax ≤ q)
    (hsize : ∀ i, Fintype.card I*b + Smax*(1+2*s*(K+1)) + Smax*H + Umax + Smax < (N i).card)
    (route : ∀ i z (S T U : Finset X) (e : Q i z q), Disjoint (support e) T → safe i S z →
      (∀ w ∈ S, ¬G.Adj z w) → S.card + T.card + U.card + 2*q ≤ K →
      ∃ e' : Q i z (q-U.card), Disjoint (support e') (S∪T∪U))
    (trim : ∀ i z l (e : Q i z l), len ≤ l → ∃ e' : Q i z len, support e' ⊆ support e)
    (hself : ∀ i z (e : Q i z len), z ∉ support e) (hwidth : ∀ i z (e : Q i z len), (support e).card ≤ 2*len) :
    Nonempty (Picks N Q support len U₀ S₀) := by
  classical
  let Wit (i : I) := (z : X) × Q i z len
  let lab (i : I) (w : Wit i) := w.1
  let marks (i : I) (w : Wit i) := support w.2
  let valid (i : I) (w : Wit i) := lab i w ∈ N i
  let light (i : I) (w : X) := w ∉ D i
  obtain ⟨h,hv,hi,hf,hs,hp,hc,hn⟩ := schedule Wit lab marks valid light U₀ S₀ (2*len) hbase <| by
    intro A i hiA U S huc hsc hl
    have hA : A.card ≤ Fintype.card I := card_le_univ _
    have hu : U.card ≤ Umax := (huc.trans (Nat.add_le_add_left hA _)).trans hU
    have hs : S.card ≤ Smax := (hsc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hA) _)).trans hS
    let rem := univ.erase i
    let T := rem.biUnion D
    have hrem : rem.card ≤ Fintype.card I := card_le_univ _
    have ht : T.card ≤ Fintype.card I*J :=
      (card_biUnion_le_card_mul rem D J (fun j _ ↦ hD j)).trans (Nat.mul_le_mul_right _ hrem)
    have hbadT : ((N i).filter (fun z ↦ ¬ ∃ e : Q i z q, Disjoint (support e) T)).card ≤ Fintype.card I*b := by
      calc
        _ ≤ ((N i).filter (fun z ↦ ¬Disjoint (raw i z) T)).card := by
          apply card_le_card
          intro z hz; obtain ⟨hzN,hzB⟩ := mem_filter.mp hz
          refine mem_filter.mpr ⟨hzN,fun hd ↦ hzB ?_⟩
          obtain ⟨e,he⟩ := hraw i z hzN
          exact ⟨e,disjoint_of_subset_left he hd⟩
        _ ≤ ∑ j ∈ rem, ((N i).filter fun z ↦ ¬Disjoint (raw i z) (D j)).card := card_bad_lists_le (N i) (raw i) rem D
        _ ≤ ∑ _j ∈ rem, b := sum_le_sum fun j hj ↦ hbad i j (ne_of_mem_erase hj).symm
        _ ≤ _ := by simpa using Nat.mul_le_mul_right b hrem
    obtain ⟨z,hz,hzU,hzS,e,he⟩ := exists_rerouted_pick G (a i) (N i) S T U K q len s H _ (safe i S)
      (Q i) (fun {_ _} e L ↦ Disjoint (support e) L) (hN _) hbadT
      (hunsafe i S hs (hl i hiA)) (fun w hw ↦ hlight i w (hl i hiA w hw))
      (lt_of_le_of_lt (by gcongr) (hsize i)) (by omega) (by omega)
      (fun z e ↦ route i z S T U e) (fun z e hlen hdis ↦ by
        obtain ⟨e',he'⟩ := trim i z _ e hlen
        exact ⟨e',disjoint_of_subset_left he' hdis⟩)
    refine ⟨⟨z,e⟩, hz, hzU, hzS, hself _ _ _, disjoint_of_subset_right subset_union_right he,
      disjoint_of_subset_right (subset_union_left.trans subset_union_left) he, hwidth _ _ _, ?_⟩
    intro j _ hji w hw hD
    have hj : j ∈ rem := mem_erase.mpr ⟨hji, mem_univ _⟩
    exact disjoint_left.mp he hw (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨_,hj,hD⟩)))
  exact ⟨⟨⟨fun i ↦ (h i).1,hi⟩,(fun i ↦ (h i).2),hv,hf,hs,hp,hc,hn⟩⟩

end E713.RoleMate
