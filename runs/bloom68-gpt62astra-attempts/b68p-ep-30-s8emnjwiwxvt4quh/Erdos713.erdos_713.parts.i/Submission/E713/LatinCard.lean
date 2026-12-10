import Submission.E713.LatinClasses
import Submission.E713.LatinBounds

/-! Counting near-translation classes from below by good rows and from above
by disjoint sets of ordered input-output matches. -/
namespace E713.LatinRound.Rows
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X] (R : Rows X)

def rounded (H : R.Accurate) : RoundSet X where
  carrier := {g | R.Word g}
  unit_mem := R.word_one
  gap _ ha _ hb := R.word_gap H ha hb
  closed _ ha _ hb := R.word_closed H ha hb
  square _ ha := R.word_square H ha

private lemma filter_large (p : X → Prop) [DecidablePred p] (h : (avg fun i => bit (¬p i)) ≤ 1/1000) :
    999 * Fintype.card X ≤ 1000 * (univ.filter p).card := by
  have hx : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [avg_bit, div_le_iff₀ hx] at h
  have hb : 1000 * (univ.filter (fun i => ¬p i)).card ≤ Fintype.card X := by
    exact_mod_cast (show (1000:ℝ) * ((univ.filter (fun i => ¬p i)).card : ℝ) ≤ Fintype.card X by linarith)
  have hp := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at hp
  omega

lemma card_lower (H : R.Accurate) : 100 * Fintype.card X ≤ 101 * Fintype.card (R.rounded H).K := by
  classical
  let S := R.rounded H
  let A := univ.filter R.Good
  have hi (i : A) : R.Good i := (mem_filter.mp i.property).2
  let rowClass (i : A) := S.cls ⟨R.u i, R.word_good (hi i)⟩
  have hinj : Function.Injective rowClass := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hd : d (R.u i) (R.u j) < 1/2 := S.cls_eq.mp hij
    linarith [R.good_dist (hi i) (hi j) hne]
  have hcard := Fintype.card_le_of_injective rowClass hinj
  rw [Fintype.card_coe] at hcard
  have hA : 999 * Fintype.card X ≤ 1000 * A.card := filter_large R.Good (by linarith [R.bad_mass H])
  change 100 * Fintype.card X ≤ 101 * Fintype.card S.K
  omega

lemma card_upper (H : R.Accurate) : 99 * Fintype.card (R.rounded H).K ≤ 100 * Fintype.card X := by
  classical
  let S := R.rounded H
  have near (q : S.K) := R.small_matching H (g := S.rep q) (by
    have hq : R.Word (S.rep q) := S.rep_mem q
    linarith [R.word_central hq])
  choose σ hσ using near
  let ok (q : S.K) (i : X) := d (S.rep q * R.u i) (R.u (σ q i)) ≤ 1/100
  have many (q : S.K) : 99 * Fintype.card X ≤ 100 * (univ.filter (ok q)).card := by
    have hm := markov (fun i => d_nonneg (S.rep q * R.u i) (R.u (σ q i))) (by norm_num : (0:ℝ) < 1/100)
    change 1/100 * (avg fun i => bit (¬ok q i)) ≤ _ at hm
    have h := filter_large (ok q) (by linarith [hσ q])
    omega
  have atInput (i : X) : (univ.filter (fun q => ok q i)).card ≤ Fintype.card X := by
    rw [← card_univ (α := X)]
    apply card_le_card_of_injOn (fun q => σ q i) (fun _ _ => mem_univ _)
    intro q hq r hr hqr
    have hq' : d (S.rep q * R.u i) (R.u (σ q i)) ≤ 1/100 := (mem_filter.mp hq).2
    have hr' : d (S.rep r * R.u i) (R.u (σ r i)) ≤ 1/100 := (mem_filter.mp hr).2
    change σ q i = σ r i at hqr
    rw [hqr] at hq'
    apply S.eq_of_close
    have ht := d_tri (S.rep q * R.u i) (R.u (σ r i)) (S.rep r * R.u i)
    rw [d_right, d_symm (R.u (σ r i))] at ht
    linarith
  have double : (∑ q : S.K, (univ.filter (ok q)).card) = ∑ i : X, (univ.filter (fun q => ok q i)).card := by
    simp only [Finset.card_filter]
    exact sum_comm
  change 99 * Fintype.card S.K ≤ 100 * Fintype.card X
  apply Nat.le_of_mul_le_mul_right (c := Fintype.card X) _ Fintype.card_pos
  calc
    _ = ∑ _q : S.K, 99 * Fintype.card X := by simp; ring
    _ ≤ ∑ q : S.K, 100 * (univ.filter (ok q)).card := sum_le_sum fun q _ => many q
    _ = 100 * ∑ i : X, (univ.filter (fun q => ok q i)).card := by rw [← mul_sum, double]
    _ ≤ 100 * ∑ _i : X, Fintype.card X := Nat.mul_le_mul_left _ (sum_le_sum fun i _ => atInput i)
    _ = _ := by simp; ring

end
end E713.LatinRound.Rows
