import Submission.DenseSetup
import Submission.RobustPartition

/-! # Labeling robust blocks and retaining eligible internal high-degree ports -/

namespace Erdos184Aux
open Finset SimpleGraph Erdos184Prep
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V]

private lemma sum_extdegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) :
    (∑ v, ((G.neighborFinset v).filter (fun w ↦ P.part v ≠ P.part w)).card) =
      (externalArcs G P).card := by
  classical
  let O := externalArcs G P
  rw [Finset.card_eq_sum_card_fiberwise (s := O) (t := univ) (f := Prod.fst) (fun _ _ ↦ mem_univ _)]
  apply Finset.sum_congr rfl
  intro v _
  let z := (G.neighborFinset v).filter (fun w ↦ P.part v ≠ P.part w)
  have h : z.image (Prod.mk v) = O.filter (fun p ↦ p.1 = v) := by
    ext ⟨a,b⟩
    simp [O, externalArcs, z, SimpleGraph.mem_interedges_iff, and_assoc, eq_comm]
    grind
  rw [← h, Finset.card_image_of_injective _ (Prod.mk_right_injective v)]

private lemma dense_hubs_of_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (q : ℕ) (hs : DenseScale (Fintype.card V) q)
    (hm : ∀ v, q^99 ≤ G.degree v) (hA : Fintype.card V ≤ 10*A.card)
    (P : Finpartition (univ : Finset V))
    (hp : ∀ B∈P.parts, q^96 ≤ B.card ∧ RobustBlock G (q^96) (2*(Fintype.card V)*q^75) B)
    (he : (externalArcs G P).card ≤ 2*(2*(Fintype.card V)*q^75)*P.parts.card) :
    ∃ k ≤ q^5, ∃ (f : V → Fin k) (H : Finset V), H ⊆ A ∧
      Fintype.card V ≤ 11*H.card ∧
      (∀v∈H, 2*q^96+q^75 ≤ ((G.neighborFinset v) ∩ (univ.filter (fun w ↦ f w = f v))).card) ∧
      (∀i : Fin k, RobustBlock G (q^96) (2*Fintype.card V*q^75) (univ.filter (fun w ↦ f w = i))) := by
  classical
  let n := Fintype.card V
  obtain ⟨hq,hlow,hupper⟩ := hs
  change q^100 ≤ n at hlow
  change n ≤ q^101 at hupper
  have qpos : 0 < q := by omega
  have h_big : 1000 ≤ q := by omega
  have hk₁ : P.parts.card * q^96 ≤ n := by
    calc
      _ = ∑ _ ∈ P.parts, q^96 := by simp
      _ ≤ ∑ B ∈ P.parts, B.card := Finset.sum_le_sum fun B hB ↦ (hp B hB).1
      _ = n := by simp [P.sum_card_parts, n]
  have hk : P.parts.card ≤ q^5 := by
    apply Nat.le_of_mul_le_mul_right (c:=q^96) _ (Nat.pow_pos qpos)
    simpa [←pow_add] using hk₁.trans hupper
  let d v := ((G.neighborFinset v).filter (fun w ↦ P.part v ≠ P.part w)).card
  let Z := A.filter (fun v ↦ q^98 ≤ d v)
  let H := A\Z
  have hZ : Z.card*q^98 ≤ 4*n*q^80 := by
    calc
      _ = ∑ _∈Z, q^98 := by simp
      _ ≤ ∑ v∈Z, d v := Finset.sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
      _ ≤ ∑ v, d v := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ = (externalArcs G P).card := sum_extdegree _ _
      _ ≤ 2*(2*n*q^75)*P.parts.card := he
      _ ≤ 2*(2*n*q^75)* q^5 := Nat.mul_le_mul_left _ hk
      _ = 4*n*q^80 := by ring
  have hsmall : 110*Z.card ≤ n := by
    have q18 : 440 ≤ q^18 := h_big.trans' (by decide) |>.trans <| by simpa using Nat.pow_le_pow_right qpos (show 1≤18 by decide)
    have h : 440 * Z.card * q ^ 80 ≤ 4 * n * q ^ 80 := by
      calc
        _ ≤ q^18*Z.card*q^80 := by gcongr
        _ = Z.card*q^98 := by ring
        _ ≤ _ := hZ
    have := Nat.le_of_mul_le_mul_right h (Nat.pow_pos qpos)
    omega
  have hH : n ≤ 11*H.card := by
    change n ≤ 10*A.card at hA
    have hc := card_sdiff_add_card_eq_card (filter_subset _ _ : Z ⊆ A)
    change H.card + Z.card = A.card at hc
    omega
  let label (v:V) : P.parts := ⟨P.part v, P.part_mem.mpr (mem_univ _)⟩
  let e := Fintype.equivFin P.parts
  let f := e ∘ label
  have hF (i : Fin (Fintype.card P.parts)) : univ.filter (fun w ↦ f w = i) = (e.symm i).1 := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    rw [← P.part_eq_iff_mem (e.symm i).2]
    change e (label w) = i ↔ _
    rw [← e.eq_symm_apply]
    exact Subtype.ext_iff
  refine ⟨Fintype.card P.parts, (Fintype.card_coe _).le.trans hk, f,H, sdiff_subset, hH, ?_,?_⟩
  · intro v hv
    rw [hF]
    change _ ≤ ((G.neighborFinset v) ∩ (e.symm (e (label v))).1).card
    rw [Equiv.symm_apply_apply]
    have hx := mem_sdiff.mp hv
    have hd : d v < q^98 := by simpa [Z,hx.1] using hx.2
    have hsum : ((G.neighborFinset v) ∩ P.part v).card + d v = G.degree v := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_filter_add_card_filter_not
        (s := G.neighborFinset v) (fun w ↦ w ∈ P.part v), Finset.filter_mem_eq_inter]
      congr 1
      suffices ∀w, P.part v ≠ P.part w ↔ w ∉ P.part v by simp [d, this]
      intro w
      rw [P.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _), eq_comm]
    change _ ≤ ((G.neighborFinset v) ∩ P.part v).card
    have h96 : q ^ 96 ≤ q ^ 98 := Nat.pow_le_pow_right qpos (by decide)
    have h75 : q ^ 75 ≤ q ^ 98 := Nat.pow_le_pow_right qpos (by decide)
    have h99 : 4 * q ^ 98 ≤ q ^ 99 := by rw [pow_succ]; nlinarith
    have hm' := hm v
    omega
  · intro i
    rw [hF]
    exact (hp _ (e.symm i).2).2

/-- Large-cut partition at the dense scale, with many high internal-degree vertices retained. -/
theorem dense_hubs (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (q : ℕ) (hs : DenseScale (Fintype.card V) q)
    (hm : ∀ v, q^99 ≤ G.degree v) (hA : Fintype.card V ≤ 10*A.card) :
    ∃ k ≤ q^5, ∃ (f : V → Fin k) (H : Finset V), H ⊆ A ∧
      Fintype.card V ≤ 11*H.card ∧
      (∀v∈H, 2*q^96+q^75 ≤ ((G.neighborFinset v) ∩ (univ.filter (fun w ↦ f w = f v))).card) ∧
      (∀i : Fin k, RobustBlock G (q^96) (2*Fintype.card V*q^75) (univ.filter (fun w ↦ f w = i))) := by
  classical
  have hq : 0 < q := lt_of_lt_of_le (by decide) hs.1
  have ha : q^96 ≤ Fintype.card V := (Nat.pow_le_pow_right hq (show 96≤100 by decide)).trans hs.2.1
  obtain ⟨P,hP,he⟩ := exists_robust_partition G univ (q^96) (2*Fintype.card V*q^75) (Nat.pow_pos hq) (by simpa using ha)
  exact dense_hubs_of_partition G A q hs hm hA P hP ((Nat.le_add_right _ _).trans he)

end Erdos184Aux
