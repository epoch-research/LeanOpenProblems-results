import Submission.PatternStep
import Submission.ThinColor

namespace Apex571
open SimpleGraph
open scoped Sym2

private lemma ec_eq_card {W : Type} [Fintype W] (G : SimpleGraph W) [Fintype G.edgeSet] :
    ec G = G.edgeFinset.card := by
  unfold ec
  exact congrArg (fun I : Fintype G.edgeSet => (@SimpleGraph.edgeFinset _ G I).card)
    (Subsingleton.elim _ _)

/-- Some two-color cut retains at least a quarter of the edges of any finite graph. -/
private theorem exists_cut {W : Type} [Fintype W] (G : SimpleGraph W) :
    ∃ (c : W → Bool) (H : SimpleGraph W), H ≤ G ∧ Proper H c ∧ ec G ≤ 4 * ec H := by
  classical
  -- Fix one ordering of each unordered pair, independently of the coloring.
  have exists_label (e : Sym2 W) : ∃ f : Bool → W, s(f false, f true) = e := by
    induction e with | _ x y
    exact ⟨fun i => if i then y else x, rfl⟩
  choose f hf using exists_label
  have adj {e : Sym2 W} (he : e ∈ G.edgeFinset) : G.Adj (f e false) (f e true) := by
    rwa [← mem_edgeSet, hf e, ← mem_edgeFinset]
  obtain ⟨c, hcode⟩ := Thinning.color_code G.edgeFinset f
    (fun _ he => Bool.injective_iff.mpr (adj he).ne) id
  let H : SimpleGraph W := {
    Adj x y := G.Adj x y ∧ c x ≠ c y
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩ }
  refine ⟨c, H, fun ⦃_ _⦄ h => h.1, fun ⦃_ _⦄ h => h.2, ?_⟩
  let keep := G.edgeFinset.filter (fun e => ∀ i, c (f e i) = i)
  have hsub : keep ⊆ H.edgeFinset := by
    intro e he
    obtain ⟨hG, hc⟩ := Finset.mem_filter.mp he
    rw [mem_edgeFinset, ← hf e, mem_edgeSet]
    exact ⟨adj hG, by rw [hc false, hc true]; decide⟩
  calc
    ec G ≤ 4 * keep.card := by simpa [ec, keep] using hcode
    _ ≤ 4 * H.edgeFinset.card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ = 4 * ec H := by rw [ec_eq_card H]

/-- The colored upper estimate on a power gives the usual extremal-number estimate. -/
theorem Colored.upper_ex {r a b : ℕ} {P : Power571.Pattern r a b} (co : Colored P) (t : ℕ)
    (η : ℝ) (hu : Upper (co.bi t) η) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (extremalNumber n (P.power t) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + η)) := by
  classical
  obtain ⟨C, hC, bound⟩ := hu
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine Asymptotics.isBigO_iff.mpr ⟨4 * C, .of_forall fun n => ?_⟩
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg _ (by positivity)]
  intro G _ hfree
  obtain ⟨c, H, hHG, hc, hcount⟩ := exists_cut G
  have hcut : (ec H : ℝ) ≤ C * (Fintype.card (Fin n) : ℝ) ^ (1 + η) := by
    apply le_of_not_gt
    intro hdense
    exact hfree ((co.contained t (bound (Fin n) H c hc hdense)).mono_right hHG)
  calc
    (G.edgeFinset.card : ℝ) = ec G := by rw [ec_eq_card G]
    _ ≤ 4 * ec H := by exact_mod_cast hcount
    _ ≤ 4 * (C * (Fintype.card (Fin n) : ℝ) ^ (1 + η)) :=
      mul_le_mul_of_nonneg_left hcut (by norm_num)
    _ = _ := (mul_assoc ..).symm

end Apex571
