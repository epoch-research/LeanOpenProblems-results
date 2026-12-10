import Submission.PatchLift
import Submission.RichSmallAnchors
import Submission.RichSmallPairs

namespace Apex571
open Finset SimpleGraph
open scoped Classical

namespace RichSmall

/-- The two errors (discarded paths and retained paths) are measured against the same
`M = nD^j`; the discard budget is half the original tolerance. -/
private theorem after_discard {α : Type} [DecidableEq α] (P R U : Finset α) (hRP : R ⊆ P) (A M : ℕ)
    (hmany : M < A * R.card) (hbad : (2*A) * (P \ U).card ≤ M) :
    M < (2*A) * (R ∩ U).card := by
  classical
  have hb : (R \ U).card ≤ (P \ U).card := card_le_card (sdiff_subset_sdiff_left U hRP)
  have hr : R.card ≤ (R ∩ U).card + (P \ U).card := by
    have he := card_sdiff_add_card_inter R U
    omega
  have htotal : 2 * (A * R.card) ≤ (2*A) * (R ∩ U).card + (2*A) * (P \ U).card := calc
    _ = (2*A) * R.card := (Nat.mul_assoc ..).symm
    _ ≤ (2*A) * ((R ∩ U).card + (P \ U).card) := Nat.mul_le_mul_left _ hr
    _ = _ := Nat.mul_add ..
  omega

/-- Turn the surviving paths into a patch, uniformly in the richness cutoff `L`. -/
private theorem patch_of_many {I W : Type} [Fintype I] [Fintype W] (G : SimpleGraph W)
    (j L D K F : ℕ) (ell : ℕ → ℕ) (hj : 2 ≤ j) (hdeg : ∀ v, deg G v ≤ D)
    (hfiber : ∀ q w : W, ((goodPaths G (j-1) (j-1) ell).filter
      (fun p => p 0 = q ∧ p (Fin.last (j-1)) = w)).card ≤ F)
    (hD : (4*(K*F)) * Fintype.card I ≤ D)
    (hmany : Fintype.card W * D^j < K * ((richPaths G j L) ∩ (goodPaths G j (j-1) ell)).card) :
    Nonempty (Patch I W G j L D ((2*(K*F)) * (4*(K*F))^(Fintype.card I))) := by
  classical
  cases j with
  | zero => omega
  | succ r =>
    obtain ⟨q, Y, hY, hdense⟩ := pivot_pairs G r L D K F ell hdeg hfiber hmany
    have hX : (G.neighborFinset q).card ≤ D := by simpa [deg] using hdeg q
    obtain ⟨S, hSX, hsize, T, _, hlarge, hR⟩ := common_anchors (G.neighborFinset q) Y
      (Rich G (r+1) L) D (D^r) (K*F) (Fintype.card I) hX hY hD hdense
    let e : I ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hsize])
    exact ⟨{ pivot := q
             near := ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
             adj := fun i => (G.mem_neighborFinset _ _).mp (hSX (e i).property)
             far := T
             large := hlarge.le
             rich := fun w hw i => hR _ (e i).property w hw }⟩

private def Estimate {V E : Type} (B : Bi V E) (m j A L D₀ : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool), Proper G c →
    ∀ D : ℕ, D₀ ≤ D → (∀ v, deg G v ≤ D) → ¬Nonempty (Lift B m G) →
      A * (richPaths G j L).card ≤ Fintype.card W * D^j

end RichSmall
open RichSmall

theorem rich_small {V E : Type} [Fintype V] [Fintype E] (B : Bi V E) (m j A : ℕ)
    (hj : 2 ≤ j) (hk : j ≤ m+1) : ∃ L D₀ : ℕ, ∀ (W : Type) [Fintype W] (G : SimpleGraph W)
    (c : W → Bool), Proper G c → ∀ D : ℕ, D₀ ≤ D → (∀ v, deg G v ≤ D) →
    ¬Nonempty (Lift B m G) → A * (richPaths G j L).card ≤ Fintype.card W * D^j := by
  classical
  change ∃ L D₀, Estimate B m j A L D₀
  induction j using Nat.strong_induction_on generalizing A with
  | h j ih =>
    by_cases ha : A = 0
    · refine ⟨0, 0, ?_⟩
      intro W _ G c hc D hd hdeg hf
      simp [ha]
    -- At the stronger tolerance the entire shorter-segment discard costs only 1/(2A).
    let A' := (j+1)^2 * (2*A)
    have lower (i : ℕ) : ∃ l d, (2 ≤ i ∧ i < j) → Estimate B m i A' l d := by
      by_cases hi : 2 ≤ i ∧ i < j
      · obtain ⟨l, d, he⟩ := ih i hi.2 A' hi.1 (by omega)
        exact ⟨l, d, fun _ => he⟩
      · exact ⟨0, 0, fun h => (hi h).elim⟩
    choose ell cut hcut using lower
    obtain ⟨F, _, hF⟩ := goodFiber_bound (j-1) ell
    let h := Fintype.card (Option V)
    let K := (2*A) * F
    let C := (2*K) * (4*K)^h
    let dmax := (range j).sup cut
    let D₀ := dmax + (4*K)*h + 1
    -- Neither the common-pool denominator nor the degree threshold depends on `L`.
    obtain ⟨L, hlift⟩ := patch_lifts B m j C hj hk
    refine ⟨L, D₀, ?_⟩
    intro W _ G c hc D hd hdeg hfree
    have hmax : dmax ≤ D := by dsimp [D₀] at hd; omega
    have hshort (i : ℕ) (hi : 2 ≤ i) (hir : i ≤ j-1) :
        A' * (richPaths G i (ell i)).card ≤ Fintype.card W * D^i := by
      have hij : i < j := by omega
      have hdi : cut i ≤ dmax := le_sup (f := cut) (mem_range.mpr hij)
      exact hcut i ⟨hi, hij⟩ W G c hc D (hdi.trans hmax) hdeg hfree
    have hbad : (2*A) * ((paths G j) \ (goodPaths G j (j-1) ell)).card ≤ Fintype.card W * D^j := by
      apply Nat.le_of_mul_le_mul_left (c := (j+1)^2) ?_ (by positivity)
      simpa only [A', Nat.mul_assoc] using nbad_bound G j (j-1) D A' ell hdeg hshort
    -- A strict counterexample supplies a pivot, even though we assume no inhabitant of W.
    by_contra hn
    have htoo : Fintype.card W * D^j < A * (richPaths G j L).card := lt_of_not_ge hn
    have hsub : richPaths G j L ⊆ paths G j := by
      unfold richPaths
      exact filter_subset _ _
    have hkeep := after_discard (paths G j) (richPaths G j L) (goodPaths G j (j-1) ell)
      hsub A (Fintype.card W * D^j) htoo hbad
    have hanchors : (4*K)*h ≤ D := by dsimp [D₀] at hd; omega
    obtain ⟨P⟩ := patch_of_many (I := Option V) G j L D (2*A) F ell hj hdeg
      (hF W G (j-1) (by omega) le_rfl) hanchors hkeep
    exact hfree (hlift W G c hc D (by dsimp [D₀] at hd; omega) hdeg P)

end Apex571
