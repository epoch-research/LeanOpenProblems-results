import Submission.CFSTypes
import Submission.CFSClPacking

/-! # Robust path closing for the CFS density reduction

Apply `Mixed` only to the induced guest **outside** the reservoir. Trim and
close its paths using `ClosureProof.pack_paths`. The omitted edges are covered
by the reservoir together with the saturated outside terminals. The former
are paid for by the reservoir size, the latter by the total endpoint load.
-/

namespace EG.CFS

namespace ClosureProof

private theorem degree_room {r : ℕ} (hr : 4 ≤ r) : r^60 + 2 ≤ r^70 := by
  have hrpos : 0 < r := by omega
  calc
    r^60 + 2 ≤ 3 * r^60 := by have := Nat.pow_pos (n := 60) hrpos; omega
    _ ≤ r * r^60 := Nat.mul_le_mul_right _ (by omega)
    _ = r^61 := (pow_succ' r 60).symm
    _ ≤ _ := Nat.pow_le_pow_right hrpos (by decide)

private theorem forbidden_room {r k n m : ℕ} (hr : 4*k + 4 ≤ r) (hn : n ≤ r^100)
    (hm : m ≤ k*n) : m * (r^6 + 1) * 2 ≤ r^70 * r^60 := by
  have hrpos : 0 < r := by omega
  have hlen : r^6 + 1 ≤ 2 * r^6 := by have := Nat.pow_pos (n := 6) hrpos; omega
  calc
    m * (r^6 + 1) * 2 ≤ (k*n) * (2*r^6) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hm hlen)
    _ = (4*k) * (n*r^6) := by ring
    _ ≤ r * (r^100 * r^6) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hn)
    _ = r^107 := by rw [← pow_add, ← pow_succ']
    _ ≤ r^130 := Nat.pow_le_pow_right hrpos (by decide)
    _ = r^70 * r^60 := pow_add r 70 60

end ClosureProof

open ClosureProof in
/-- Explicit constants for robust reduction from a mixed guest decomposition. -/
theorem closure_of_mixed_at {V : Type*} [DecidableEq V] (K₀ : ℕ) (h : Mixed V K₀)
    {r : ℕ} (hr : 4*K₀ + 4 ≤ r) (routing : RoutingInput V r) :
    RobustReduction V r (2*K₀ + 1) := by
  classical
  intro E X hsimple hverts htwo hn hrob
  have hrpos : 0 < r := by omega
  obtain ⟨B, _hBX, hb, router⟩ := routing E X hsimple hverts htwo hn hrob
  let J := ind E (X \ B)
  have hJE : J ⊆ E := ind_subset E _
  have hjs : simple J := fun x hx ↦ hsimple x (hJE hx)
  obtain ⟨G,hG,hcheap,P,hpaths,hlines,hdisj,hguests⟩ := h J (X \ B) hjs (verts_ind_subset E _)
  have hscale : K₀*(X \ B).card ≤ K₀*X.card := Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset)
  have hp := hpaths.trans hscale
  have hPJ : P.biUnion pathEdges ⊆ J := hguests ▸ Finset.sdiff_subset
  obtain ⟨W,F,p⟩ := pack_paths hrpos (degree_room (by omega)) router P (forbidden_room hr hn hp)
    hlines hdisj hPJ
  have hW : W ⊆ J \ G := hguests ▸ p.guest
  have hWF : Disjoint G (W ∪ F) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_sdiff.mono_right hW, disjoint_ind_cover hG p.hits⟩
  let A := G ∪ (W ∪ F)
  refine ⟨A, Finset.union_subset (hG.trans hJE) (Finset.union_subset
    (p.guest.trans (hPJ.trans hJE)) p.reservoir), ?_, ?_⟩
  · calc
      cost A ≤ cost G + cost (W ∪ F) := cost_union_le hWF
      _ ≤ K₀ * X.card + K₀ * X.card := Nat.add_le_add (hcheap.trans hscale) (p.cheap.trans hp)
      _ ≤ (2*K₀+1)*X.card := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
  · let S := heavy (X \ B) F (r^60)
    have hc : cover (E \ A) (B ∪ S) := by
      intro e he
      obtain ⟨heE,heA⟩ := Finset.mem_sdiff.mp he
      by_cases heJ : e ∈ J
      · have heP : e ∈ P.biUnion pathEdges := hguests ▸ Finset.mem_sdiff.mpr
          ⟨heJ, fun heG ↦ heA (Finset.mem_union_left _ heG)⟩
        rcases p.accounts e heP with heW | ⟨z,hz,hze⟩
        · exact (heA (Finset.mem_union_right _ (Finset.mem_union_left _ heW))).elim
        · exact ⟨z,Finset.mem_union_right _ hz,hze⟩
      · obtain ⟨z,hz,hze⟩ := cover_outside_ind hverts B e (Finset.mem_sdiff.mpr ⟨heE,heJ⟩)
        exact ⟨z,Finset.mem_union_left _ hz,hze⟩
    have hB : B.card ≤ r^99 := Nat.le_of_mul_le_mul_left (hb.trans (hn.trans_eq (pow_succ' r 99))) hrpos
    have hpaid : S.card * r^60 ≤ 2 * K₀ * X.card := calc
      _ ≤ ∑ z ∈ X \ B, deg F z := heavy_le_sum _ _ _
      _ ≤ 2 * P.card := p.requests
      _ ≤ 2 * (K₀ * X.card) := Nat.mul_le_mul_left _ hp
      _ = _ := (Nat.mul_assoc ..).symm
    have htrim : S.card * X.card ≤ (2*K₀*X.card) * r^40 := calc
      _ ≤ S.card * (r^60 * r^40) := Nat.mul_le_mul_left _ (hn.trans_eq (pow_add r 60 40))
      _ = (S.card*r^60) * r^40 := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hpaid
    calc
      (E \ A).card ≤ (B ∪ S).card * X.card := card_le_cover_mul Finset.sdiff_subset hverts hc
      _ ≤ (B.card + S.card) * X.card := Nat.mul_le_mul_right _ (Finset.card_union_le B S)
      _ = B.card * X.card + S.card * X.card := Nat.add_mul ..
      _ ≤ r^99 * X.card + (2*K₀*X.card) * r^99 := Nat.add_le_add (Nat.mul_le_mul_right _ hB)
        (htrim.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hrpos (by decide))))
      _ = (2*K₀+1)*X.card*r^99 := by ring

/-- A mixed decomposition on arbitrary guest graphs suffices for robust density reduction. -/
theorem closure_of_mixed {V : Type*} [DecidableEq V] (K₀ : ℕ) (h : Mixed V K₀) :
    ∃ (K r₀ : ℕ), ∀ r ≥ r₀, RoutingInput V r → RobustReduction V r K :=
  ⟨2*K₀+1, 4*K₀+4, fun _ hr ↦ closure_of_mixed_at K₀ h hr⟩

end EG.CFS
