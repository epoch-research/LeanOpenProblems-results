import Submission.OddAcquire
import Submission.ActiveShore

/-!
# High-stem tables on a clean subsequence

The refinement keeps the original vertex labels at `P.σ i`. Its edges are selected by
`highKernel`, but the witnesses and their richness at amplitude `i` are in the original
host. Only the fixed shorter cutoffs enter the table constants.
-/

namespace Erdos571.OddAcquire
open Filter SimpleGraph

/-- A clean family starting on one shore supplies the even-length tables for either split.
The early indices of degree scale zero need no table and cost nothing in the density bound. -/
theorem tables_of_clean {S : HostSeq} {j : ℕ} {b : Bool} (P : SP.CleanSubseq S j)
    (side : P.StartsOn b) (hb : S.Bounded) (hD : Tendsto S.D atTop atTop)
    (hj : 2 ≤ j) (hje : Even j) (s : OddKernel.Split) (h : ℕ)
    (eq : j = s.extra + 1 + h) (hh : 0 < h) : Nonempty (Tables S b s h j) := by
  classical
  let Mi := max 1 (SP.M P.A (s.extra + 1))
  let Mh := SP.M P.A h
  let B := OddSPRows.hitCoeff s h 1
  have stage (i : ℕ) : ∃ H : SimpleGraph (Fin (S.n (P.σ i))), H ≤ S.G (P.σ i) ∧
      S.n (P.σ i) * S.D (P.σ i) ≤ OddKernel.edgeDen P.C 1 s h * H.edgeFinset.card ∧
      (0 < S.D (P.σ i) → Nonempty (Table s h j i P.C Mi Mh B (S.D (P.σ i))
        (S.G (P.σ i)) H (shore S (P.σ i) b))) := by
    by_cases h0 : S.D (P.σ i) = 0
    · exact ⟨⊥, bot_le, by simp [h0], fun hd ↦ (hd.ne' h0).elim⟩
    have ori : OddSPRows.Oriented (P.P i) (shore S (P.σ i) b) (by omega) := by
      intro p hp
      obtain ⟨ha, hw⟩ := side.first_edge (by omega) i p hp
      exact ⟨fun hs ↦ hw (mem_shore.mp hs), mem_shore.mpr ha⟩
    have cap : OddSPRows.ProperCap (P.P i) (SP.M P.A) :=
      OddSPRows.properCap_of_light (T := P.A)
        (fun _ hp o ℓ fit hℓ ↦ P.light_window i hp o ℓ fit hℓ)
        (fun ℓ _ x y ↦ SP.natCard_lightPaths_le P.A ℓ x y)
    obtain ⟨H, hsub, dense, high⟩ := OddSPRows.highKernel (K := 1) eq (P.P i)
      (shore S (P.σ i) b) ori (P.rich i) hh
      (fun v ↦ by simpa only [one_mul] using hb (P.σ i) v) cap P.C_pos (by decide)
      (Nat.pos_of_ne_zero h0) (by simpa only [Fintype.card_fin] using P.mass i)
    refine ⟨H, hsub, by simpa only [Fintype.card_fin] using dense, fun _ ↦ ⟨{
      len := eq, paths := P.P i, oriented := ori, phase := ?_, red := P.rich i,
      high := high, degree := ?_ }⟩⟩
    · intro p hp
      apply mem_shore.mpr
      simpa only [SP.Path.finish, Fin.val_last, if_pos hje, side i p hp] using
        p.color_at (S.color (P.σ i)) (S.proper (P.σ i)) (Fin.last j)
    · intro v
      simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hb (P.σ i) v
  choose H hsub dense ht using stage
  let F : S.Step := { index := P.σ, strict := P.strict, G := H, le := hsub }
  have hdense : F.out.Dense := ⟨OddKernel.edgeDen P.C 1 s h, Eventually.of_forall dense⟩
  refine ⟨⟨⟨F, hdense⟩, P.C, Mi, Mh, B, P.C_pos, ?_⟩⟩
  exact ((hD.comp P.strict.tendsto_atTop).eventually_gt_atTop 0).mono fun i hi ↦ ht i hi

end Erdos571.OddAcquire
