import Submission.Proof.Work.MarkerLists10
import Submission.Proof.Work.MixedWitt10

/-! # Assembly across the fixed finite Witt charts of the null marker -/

namespace Erdos1083.MixedCharts10

open Finset MarkerLists10
open scoped Classical
noncomputable section

universe u
variable {G Y E : Type*} [Fintype G] {a b v : ℕ}


abbrev Dict (G : Type*) (a b v : ℕ) := G × Fin v → MixedWitt10.Form a b


abbrev values (D : Dict G a b v) (q : MixedWitt10.W a b) (i : G) (j : Fin v) : ℝ := D (i,j) q

private theorem chart_fiber {α : Type u} (D : Dict G a b v) (c : MixedWitt10.Chart a b)
    (q : α → MixedWitt10.W a b) (E : Finset α) (hE : ∀e∈E, (MixedWitt10.markerPatch D (q e) c).Nonempty)
    {C d b0 n U L : ℕ} (hH : 1 ≤ a+b) (hn : 1 ≤ n)
    (cut : MarkerCut10.CutFamily.{u} (a+b) C d) (hk : L * (2*U*v*C) ≤ 2^b0)
    (A : G → Finset Y) (hA : (∑ i, (A i).card) ≤ n)
    (hl : ∀e∈E, 2*U*(rowList A (values D (q e))).card ≤ n) :
    ∃F : Finset (Finset Y), F.card ≤ C*(2^b0)^(a+b) ∧ (∀ l ∈ F, U*l.card ≤ n) ∧
      L*(uncovered E (fun e => rowList A (values D (q e))) F).card ≤
        E.card + L*MarkerWallBudget10 (a+b) (d*2^b0) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨e,he⟩
  · exact ⟨∅,by simp,by simp,by simp [uncovered]⟩
  apply lists_at hH hn cut hk E A hA (fun i j => MixedWitt10.testPoly c (D (i,j)))
    (fun i j => ⟨MixedWitt10.testPoly_ne_zero_of_marker (hE e he) (i,j),
      MixedWitt10.degree_testPoly ..⟩) _ hl (fun e => MixedWitt10.markerPatch D (q e) c)
    (fun e _ => MixedWitt10.isOpen_markerPatch ..) hE
  intro e he w hw i j
  exact MixedWitt10.mem_markerPatch_iff_tests.mp hw (i,j)



theorem merge {α J : Type*} [Fintype J] (E : Finset α) (tag : α → J) (rows : α → Finset Y)
    (N U n L Z : ℕ) (h : ∀ j, ∃ F : Finset (Finset Y), F.card ≤ N ∧ (∀ t ∈ F, U*t.card ≤ n) ∧
      L*(uncovered (E.filter fun e => tag e = j) rows F).card ≤ (E.filter fun e => tag e = j).card + Z) :
    ∃ F : Finset (Finset Y), F.card ≤ Fintype.card J*N ∧ (∀ t ∈ F, U*t.card ≤ n) ∧
      L*(uncovered E rows F).card ≤ E.card + Fintype.card J*Z := by
  classical
  choose F hcard hcap hcost using h
  let all := univ.biUnion F
  refine ⟨all,?_,?_,?_⟩
  · simpa only [card_univ] using card_biUnion_le_card_mul (s := univ) F N (fun j _ => hcard j)
  · intro t ht
    obtain ⟨j,-,hj⟩ := mem_biUnion.mp ht
    exact hcap j t hj
  · let bad := fun j => uncovered (E.filter (fun e => tag e = j)) rows (F j)
    have hs : uncovered E rows all ⊆ univ.biUnion bad := by
      intro e he
      obtain ⟨he,hz⟩ := mem_filter.mp he
      refine mem_biUnion.mpr ⟨tag e,mem_univ _,mem_filter.mpr ⟨mem_filter.mpr ⟨he,rfl⟩,?_⟩⟩
      rintro ⟨t,ht,hr⟩
      exact hz ⟨t,mem_biUnion.mpr ⟨tag e,mem_univ _,ht⟩,hr⟩
    have ht : (∑ j:J, (E.filter (fun e => tag e = j)).card) = E.card := by
      simpa using (sum_fiberwise_of_maps_to (s := E) (t := (univ : Finset J)) (g := tag)
        (fun _ _ => mem_univ _) (fun _ => (1:ℕ)))
    calc
      _ ≤ L*(∑ j, (bad j).card) := Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
      _ = _ := mul_sum ..
      _ ≤ ∑ j, ((E.filter fun e => tag e = j).card + Z) := sum_le_sum (fun j _ => hcost j)
      _ = _ := by simp [sum_add_distrib,ht]





theorem charts (a b v L : ℕ) (hH : 1 ≤ a+b) (hv : 1 ≤ v) (hL : 1 ≤ L) :
    ∃ C : ℕ, ∀ U : ℕ, 1 ≤ U → ∃ S : ℕ, ∀ {α : Type u} (E : Finset α) (q : α → MixedWitt10.W a b)
      {G Y : Type*} [Fintype G] (D : Dict G a b v) (A : G → Finset Y) (n : ℕ),
      1 ≤ n → (∑ i, (A i).card) ≤ n → (∀e∈E, 2*U*(rowList A (values D (q e))).card ≤ n) →
      (∀e∈E, ∃ c : MixedWitt10.Chart a b, (MixedWitt10.markerPatch D (q e) c).Nonempty) →
      ∃ F : Finset (Finset Y), F.card ≤ C*U^(a+b) ∧ (∀ l ∈ F, U*l.card ≤ n) ∧
        L*(uncovered E (fun e => rowList A (values D (q e))) F).card ≤ E.card + S := by
  classical
  obtain ⟨C,d,hC,-,hcut⟩ := MarkerCut10.exists_cut.{u} (a+b) hH
  let J := MixedWitt10.Chart a b
  let : DecidableEq J := Classical.decEq J
  refine ⟨Fintype.card J * C * (4*L*v*C)^(a+b), fun U hU => ?_⟩
  let target := L*(2*U*v*C)
  let b0 := Nat.log 2 target + 1
  have ht : 0 < target := Nat.mul_pos hL (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hU) hv) hC)
  have hlo : target ≤ 2^b0 := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hup : 2^b0 ≤ (4*L*v*C)*U := by
    calc
      _ = 2^(Nat.log 2 target) * 2 := pow_succ ..
      _ ≤ target * 2 := Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega))
      _ = _ := by dsimp [target]; ring
  refine ⟨Fintype.card J*(L*MarkerWallBudget10 (a+b) (d*2^b0)), fun E q G Y _ D A n hn hA hl hm => ?_⟩
  let tag (i : _) : J := if h : i ∈ E then (hm i h).choose else ⟨0,0,false,false⟩
  obtain ⟨F,hF,hCap,hLoss⟩ := merge E tag (fun e => rowList A (values D (q e)))
    (C*(2^b0)^(a+b)) U n L (L*MarkerWallBudget10 (a+b) (d*2^b0)) (fun j => chart_fiber D j q _
      (fun e he => by
        rw [Finset.mem_filter] at he
        obtain ⟨he,hj⟩ := he
        dsimp [tag] at hj
        rw [dif_pos he] at hj
        exact hj ▸ (hm e he).choose_spec) hH hn hcut hlo A hA (fun e he => by rw [Finset.mem_filter] at he; exact hl e he.1))
  refine ⟨F,hF.trans ?_,hCap,hLoss⟩
  calc
    _ ≤ Fintype.card J * (C * (((4*L*v*C)*U)^(a+b))) := by gcongr
    _ = _ := by rw [mul_pow]; ac_rfl

end
end Erdos1083.MixedCharts10
