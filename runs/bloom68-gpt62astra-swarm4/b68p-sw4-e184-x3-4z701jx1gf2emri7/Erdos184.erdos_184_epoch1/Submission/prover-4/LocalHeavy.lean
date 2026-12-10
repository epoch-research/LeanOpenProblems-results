import Submission.LocalSurvivors

/-! The net charge at a heavy terminal family, uniformly over the partition
returned by recursion. Only quotient vertices are padded, never its edges. -/

namespace E184.Local

/-- Charge per terminal core vertex for both lifts together. -/
noncomputable def fee (porter : PorterSolver) (dense : DenseSolver) : ℕ :=
  porter.choose + dense.choose * (1 + 34^100)

set_option exponentiation.threshold 10000 in
/-- Solve the porter's residual on the augmented dense blocks, retaining a factor-four
order saving against the old core carrier even after padding the quotient. -/
theorem reduce_terminal (porter : PorterSolver) (dense : DenseSolver) {v : Nodes} {e : Edges}
    {cs cs₀ : List Nodes} {q : ℕ} (hg : IsGraph v e) (F : CoreFamily v e (v.card/q) cs)
    (hsub : inner e cs₀ ⊆ inner e cs) (hk : cs.length ≤ q) (hq : 1000 ≤ q)
    (hbig : (4*q^34)^10000 ≤ (carriers cs).card)
    (hsmall : (RichSet v e cs (v.card/q^30)).card ≤ 34^100 * (carriers cs).card) :
    ∃ w f, IsGraph w f ∧ v.card ≤ 4*w.card ∧ 4*w.card + (carriers cs).card ≤ 4*v.card ∧
      f.card ≤ (e \ inner e cs₀).card ∧
      ∀ p, HasParts f p → HasParts e (p + fee porter dense * (carriers cs).card) := by
  let S := carriers cs
  have hS : S.card ≤ v.card := Finset.card_le_card (Enrich.carriers_subset F)
  have hq0 : 0 < q := by omega
  have hq100 : q^100 ≤ v.card := calc
    q^100 ≤ q^10000 := Nat.pow_le_pow_right hq0 (by decide)
    _ ≤ (4*q^34)^10000 := Nat.pow_le_pow_left
      ((Nat.le_self_pow (by decide) q).trans (Nat.le_mul_of_pos_left _ (by decide))) _
    _ ≤ S.card := hbig
    _ ≤ _ := hS
  obtain ⟨w, f, hw, hsaved, hf, lift⟩ := compress porter hg F hsub hk hq hq100
  -- Add only isolated labels; this does not alter either side of the edge-lifting contract.
  let n := max w.card (v.card/2)
  obtain ⟨w', hin, hcard⟩ := Infinite.exists_superset_card_eq w n (le_max_left ..)
  have hN : 2 ≤ v.card := (show 2 ≤ q by omega).trans ((Nat.le_self_pow (by decide) q).trans hq100)
  have horder : v.card ≤ 4*w'.card ∧ 4*w'.card + S.card ≤ 4*v.card := by
    change 4*w.card + S.card ≤ 4*v.card at hsaved
    rw [hcard]; dsimp only [n]; omega
  refine ⟨w', f, fun {_ _} he => ⟨hin (hw he).1, hin (hw he).2.1, (hw he).2.2⟩,
    horder.1, horder.2, hf, ?_⟩
  intro p hp
  obtain ⟨used, hu, hdeg, hport⟩ := lift p hp
  have hdense := solve_remaining dense hg F hq hbig hu hdeg
  apply hasParts_mono (hasParts_of_sdiff (spent_subset hu) hport hdense)
  calc (p + porter.choose*S.card) + dense.choose*(S.card + (RichSet v e cs (v.card/q^30)).card)
        ≤ (p + porter.choose*S.card) + dense.choose*(S.card + 34^100*S.card) := by gcongr
       _ = p + fee porter dense*S.card := by unfold fee; ring

end E184.Local
