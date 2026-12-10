import Submission.TwinUnary

/-! # Plane partition: TwinMixedNames -/
noncomputable section
namespace Erdos104.TwinNames
open Polar MvPolynomial TwinBranch TwinPlane TwinPartitionVisits Filter Set Wall Wall.NamesData
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
variable {S T : Finset Plane} {K r : ℕ} {A : Polar.Wall S K r} {B : Polar.Wall T K r}
private theorem cap_per_sheet {J : ℕ} (hr : 0 < r) (hs : r^2 ≤ 4*J) (c c' : Plane) (k : Branch) :
    branchBound c c' k (tests A) (tests B) ≤ 10^25*J := by
  have h := (degreeSum_le_weight (master c c' k (tests A) (tests B))).trans (master_cost ..)
  have dA := cost A hr; have dB := cost B hr
  have he : 8*(∑ j, (master c c' k (tests A) (tests B) j).totalDegree)+9 ≤ 1000000000000*r := by
    dsimp only [masterFactor] at h; omega
  calc
    _ ≤ (1000000000000*r)^2 := Nat.pow_le_pow_left he _
    _ = (1000000000000:ℕ)^2 * r^2 := mul_pow ..
    _ ≤ _ := by norm_num; omega
private theorem four_bound {f : Branch → ℕ} {C : ℕ} (h : ∀ k, f k ≤ C) : ∑ k, f k ≤ 4*C := by
  calc
    _ ≤ ∑ _k : Branch, C := Finset.sum_le_sum (fun k _ => h k)
    _ = _ := by simp
private theorem card_image_inst {α β : Type*} {E : Finset α} {f : α → β} {i j : DecidableEq β} {C : ℕ}
    (h : (@Finset.image _ _ i f E).card ≤ C) : (@Finset.image _ _ j f E).card ≤ C := by
  rw [Subsingleton.elim j i]; exact h
variable {ι : Type*}
theorem product (M : NamesData A) (N : NamesData B) {J : ℕ} (hr : 0<r) (hs : r^2 ≤ 4*J)
    (hS : S.card/K ≤ J) (hT : T.card/K ≤ J)
    (E : Finset ι) (a b : ι → Plane) (c c' : Plane)
    (sa : ∀ e ∈ E, a e ∈ S) (sb : ∀ e ∈ E, b e ∈ T)
    (link : ProperEdges E a b c c') :
    (E.image fun e => (M.name (a e), N.name (b e))).card ≤ 300*(10^25*J) := by
  let X := 10^25*J
  have hB : cellBudget A ≤ 3000000*J := budget A hr hs
  have hG : cellBudget B ≤ 3000000*J := budget B hr hs
  have ca : M.M.cuts.card ≤ X := by dsimp [X]; have := M.cuts; omega
  have cb : N.M.cuts.card ≤ X := by dsimp [X]; have := N.cuts; omega
  have za : (singles A).card ≤ X := by dsimp [X]; have := singles_le A; omega
  have zb : (singles B).card ≤ X := by dsimp [X]; have := singles_le B; omega
  have fwd (k : Branch) := cap_per_sheet (A := A) (B := B) hr hs c c' k
  have rev (k : Branch) := cap_per_sheet (A := B) (B := A) hr hs c c' k
  change ∀ k, branchBound c c' k (tests A) (tests B) ≤ X at fwd
  change ∀ k, branchBound c c' k (tests B) (tests A) ≤ X at rev
  let nm := fun e => (M.name (a e),N.name (b e))
  have part (T' : Finset ι) (sub : T' ⊆ E) : ProperEdges T' a b c c' := fun e he => link e (sub he)
  have hh : (E.image nm).card ≤ 4*X + (4*X + ((44*X+44*X)+(44*X+44*X))) := by
    apply split_image _ _ (fun e => sg A (a e))
    · intro E1 hs hh
      exact card_image_inst <| (singular_source (singles A) E1 a b M.name N.name c c' (fun e he => (sing A).2 (hh e he))
        (part E1 hs)).trans (Nat.mul_le_mul_left _ za)
    intro E0 h0 hns
    apply split_image _ _ (fun e => sg B (b e))
    · intro E1 hs hh
      exact card_image_inst <| (singular_target (singles B) E1 a b M.name N.name c c' (fun e he => (sing B).2 (hh e he))
        (part E1 (hs.trans h0))).trans (Nat.mul_le_mul_left _ zb)
    intro E1 h1 hnt
    apply split_image _ _ (fun e => reg A (a e))
    · intro E2 h2 hra
      apply split_image _ _ (fun e => reg B (b e))
      · intro E3 h3 hrb
        have haa e he := hra e (h3 he)
        have hab := ((h3.trans h2).trans h1).trans h0
        refine (image_code (v := fun e => (M.l (a e),N.l (b e)))
          (Prod.map (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
          (fun e he => Prod.ext (M.regular (haa e he)) (N.regular (hrb e he)))).trans ?_
        refine (TwinPartitionVisits.visits E3 a b c c' (part E3 hab) _
          (fun k => branchBound c c' k (tests A) (tests B) + 2*(M.M.cuts.card + 4*N.M.cuts.card)) ?_).trans
          ((four_bound (C := 11*X) ?_).trans_eq (by ring))
        · intro k U hu hlink
          apply regular_regular M.M N.M U a b A.F c c' k _ _ hlink _
          · exact fun e he => (regs A).2 ⟨sa e (hab (hu he)),haa e (hu he)⟩
          · exact fun e he => (regs B).2 ⟨sb e (hab (hu he)),hrb e (hu he)⟩
          · exact fun e he => reg_cell A (haa e (hu he))
        · intro k; have := fwd k; omega
      · intro E3 h3 hnb
        have haa e he := hra e (h3 he)
        have hbb e he := strict_of_other (hnb e he) (hnt e (h2 (h3 he)))
        have hab := ((h3.trans h2).trans h1).trans h0
        refine (image_code (v := fun e => (M.l (a e),w B (b e))) (Prod.map (Sum.inr ∘ Sum.inl) Sum.inl)
          (fun e he => Prod.ext (M.regular (haa e he)) (N.strict (hbb e he)))).trans ?_
        refine (TwinPartitionVisits.visits E3 a b c c' (part E3 hab) _
          (fun k => branchBound c c' k (tests A) (tests B) + 2*M.M.cuts.card) ?_).trans
          ((four_bound (C := 11*X) ?_).trans_eq (by ring))
        · intro k U hu hlink
          exact regular_strict M.M (tests B) U a b A.F c c' k
            (fun e he => (regs A).2 ⟨sa e (hab (hu he)),haa e (hu he)⟩) hlink
            (fun e he => reg_cell A (haa e (hu he)))
        · intro k; have := fwd k; omega
    · intro E2 h2 hna
      apply split_image _ _ (fun e => reg B (b e))
      · intro E3 h3 hrb
        have haa e he := strict_of_other (hna e (h3 he)) (hns e (h1 (h2 (h3 he))))
        have hab := ((h3.trans h2).trans h1).trans h0
        refine (image_code (v := fun e => (w A (a e),N.l (b e))) (Prod.map Sum.inl (Sum.inr ∘ Sum.inl))
          (fun e he => Prod.ext (M.strict (haa e he)) (N.regular (hrb e he)))).trans ?_
        refine (strict_regular N.M (tests A) E3 a b B.F c c'
          (fun e he => (regs B).2 ⟨sb e (hab he),hrb e he⟩) (part E3 hab)
          (fun e he => reg_cell B (hrb e he))).trans ((four_bound (C := 11*X) ?_).trans_eq (by ring))
        intro k; have := rev k; omega
      · intro E3 h3 hnb
        have haa e he := strict_of_other (hna e (h3 he)) (hns e (h1 (h2 (h3 he))))
        have hbb e he := strict_of_other (hnb e he) (hnt e (h2 (h3 he)))
        have hab := ((h3.trans h2).trans h1).trans h0
        refine (image_code (v := fun e => (w A (a e),w B (b e))) (Prod.map Sum.inl Sum.inl)
          (fun e he => Prod.ext (M.strict (haa e he)) (N.strict (hbb e he)))).trans ?_
        refine (TwinPartitionVisits.visits E3 a b c c' (part E3 hab) _
          (fun k => branchBound c c' k (tests A) (tests B)) ?_).trans
          ((four_bound (C := 11*X) ?_).trans_eq (by ring))
        · intro k U _ hlink
          exact strict_strict (tests A) (tests B) U a b c c' k hlink
        · intro k; have := fwd k; omega
  change _ ≤ 300*X
  exact hh.trans (by omega)
end Erdos104.TwinNames
