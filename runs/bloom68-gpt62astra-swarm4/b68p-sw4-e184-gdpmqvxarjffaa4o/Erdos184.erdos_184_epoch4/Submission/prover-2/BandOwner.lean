import Submission.OwnerAssign
import Submission.OwnerIterate
import Submission.Cheap

/-! # Paying for packets hit by an owner pool -/

namespace EGApprox
open SimpleGraph Finset Erdos184

universe u

/-- Extend a paid graph by the internal edges of a finite family of small packets.
At each insertion only edges missing from the current graph are charged. -/
private theorem pay_remaining_packets {V : Type u} [Fintype V] (G P : SimpleGraph V)
    (S : Finset (Finset V)) (M : ℕ) {k : ℕ} (hPG : P ≤ G) (hP : CostLE P k)
    (hs : ∀ Q ∈ S, Q.card ≤ M) :
    ∃ H : SimpleGraph V, P ≤ H ∧ H ≤ G ∧ CostLE H (k + S.card * ((Nat.clog 2 M + 2) * M)) ∧
      ∀ Q ∈ S, ∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → H.Adj x y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨P, le_rfl, hPG, by simpa using hP, by simp⟩
  | @insert Q S hQ ih =>
    obtain ⟨A, hPA, hAG, hA, hcov⟩ := ih (fun q hq ↦ hs q (mem_insert_of_mem hq))
    let B := ((⊤ : (G \ A).Subgraph).induce (Q : Set V)).spanningCoe
    have hB : B ≤ G \ A := Subgraph.spanningCoe_le _
    have hsupp : B.support ⊆ (Q : Set V) := fun _ ⟨_, hxy⟩ ↦ hxy.1
    have hsize := hs Q (mem_insert_self ..)
    have hcost : CostLE B ((Nat.clog 2 M + 2) * M) :=
      (costLE_logarithmic_of_support B Q hsupp).mono
        (Nat.mul_le_mul (Nat.add_le_add_right (Nat.clog_mono_right 2 hsize) 2) hsize)
    refine ⟨A ⊔ B, hPA.trans le_sup_left, sup_le hAG (hB.trans sdiff_le), ?_, ?_⟩
    · simpa only [card_insert_of_notMem hQ, Nat.succ_mul, Nat.add_assoc] using
        hA.sup hcost (disjoint_sdiff_self_right.mono_right hB)
    · intro q hq x hx y hy hxy
      rcases mem_insert.mp hq with rfl | hq
      · by_cases h : A.Adj x y
        · exact Or.inl h
        · exact Or.inr ⟨hx, hy, hxy, h⟩
      · exact Or.inl (hcov q hq x hx y hy hxy)

open scoped Classical in
/-- Pay for all internal edges of packets with two available owners per vertex.
Owner cycles cost at most the number of assigned paths. At most `Z.card` packet
colors remain, each of which can be paid for at the logarithmic bound on `M` vertices. -/
theorem pay_hit_packets {V : Type u} [Fintype V] (h : FewPaths.{u}) (G : SimpleGraph V)
    (T : Finset (Finset V)) (Z : Finset V) (M : ℕ)
    (hd : (T : Set (Finset V)).PairwiseDisjoint id) (hZ : ∀ Q ∈ T, Disjoint Q Z)
    (hs : ∀ Q ∈ T, Q.card ≤ M)
    (hN : ∀ Q ∈ T, ∀ x ∈ Q, 2 ≤ (G.neighborFinset x ∩ Z).card) :
    ∃ P : SimpleGraph V, P ≤ G ∧ Erdos184.CostLE P
      ((∑ Q ∈ T, Q.card) + Z.card * ((Nat.clog 2 M + 2) * M)) ∧
      ∀ Q ∈ T, ∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → P.Adj x y := by
  classical
  obtain ⟨m, p, c, hm, hc, hcover, ho, hcli, he⟩ := owner_assign h G T Z hd hZ hN
  obtain ⟨R, _, hcolors, P, hPG, hcost, hPe⟩ := owner_iterate (univ : Finset (Fin m)) Z p c
    (fun i _ ↦ ho i) (fun i _ j _ hne ↦ (hd (hc i) (hc j) hne).mono (hcli i) (hcli j))
    (by simpa only [coe_univ] using he)
  have hP : CostLE P (∑ Q ∈ T, Q.card) := hcost.mono <| by
    simpa only [card_univ, Fintype.card_fin] using (Nat.sub_le m R.card).trans hm
  have hsize : ∀ Q ∈ R.image c, Q.card ≤ M := by
    intro Q hQ
    obtain ⟨i, _, rfl⟩ := mem_image.mp hQ
    exact hs _ (hc i)
  obtain ⟨H, hPH, hHG, hH, hrem⟩ := pay_remaining_packets G P (R.image c) M hPG hP hsize
  refine ⟨H, hHG, hH.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcolors) _), ?_⟩
  intro Q hQ x hx y hy hxy
  by_cases hR : Q ∈ R.image c
  · exact hrem Q hR x hx y hy hxy
  · obtain ⟨i, hiQ, hi⟩ := hcover Q hQ x hx y hy hxy
    have hiR : i ∉ R := fun hir ↦ hR (mem_image.mpr ⟨i, hir, hiQ⟩)
    apply hPH
    apply (P.mem_edgeSet).mp
    apply mem_edgeFinset.mp
    rw [hPe]
    refine mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ i, hiR⟩, ?_⟩
    rw [(p i).edges_eq]
    exact mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.mpr hi))

end EGApprox
