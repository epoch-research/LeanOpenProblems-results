import Submission.Book713.EnergyWedges

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Finite energy control for the nine-page book

The dartwise AM–GM remainder is used at the supplied scale `d`, with a
separate square term at isolates. No division by the number of vertices,
by the number of darts, or by an unguarded positive degree is needed.
-/
namespace Book713
open SimpleGraph Finset
open scoped Classical
namespace EnergyAux

private noncomputable def cost (x d : ℝ) (b : ℕ) : ℝ :=
  x / b + (d/25) * b + d^2 / (5*x) - 3*d/5

/-- A square completion for `(d/5) * (r/a + a + 1/r - 3)`, where
`r=x/d` and `a=b/5`. It also measures the integral displacement of `b` from 5. -/
private lemma cost_bounds {x d : ℝ} {b : ℕ} (hx : 0 < x) (hb : 1 ≤ b) (hb' : b ≤ 9) :
    (x-d)^2/x ≤ 10 * cost x d b ∧ x * bit (b ≠ 5) ≤ 500 * cost x d b := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb9 : (b : ℝ) ≤ 9 := by exact_mod_cast hb'
  let t := x*((b : ℝ)-5)/10
  have hid : 5*x*cost x d b = (d-x+t)^2 + t^2 + 2*(10-b)/b*t^2 := by
    dsimp [cost, t]
    field_simp
    ring
  have hz : 0 ≤ 2*(10-(b:ℝ))/b*t^2 := by positivity [(show (0:ℝ) ≤ 10-b by linarith)]
  have hv : (x-d)^2/x ≤ 10 * cost x d b := by
    apply (div_le_iff₀ hx).2
    nlinarith only [hid, hz, sq_nonneg (d-x+2*t)]
  refine ⟨hv, ?_⟩
  by_cases h : b = 5
  · simp only [bit, h, ne_eq, not_true_eq_false, if_false, mul_zero] at *
    linarith only [hv, (div_nonneg (sq_nonneg (x-d)) hx.le)]
  · rw [bit, if_pos h, mul_one]
    have hsq : 1 ≤ ((b : ℝ)-5)^2 := by
      rcases lt_or_gt_of_ne h with hl | hl
      · have h4 : (b : ℝ) ≤ 4 := by exact_mod_cast (show b ≤ 4 by omega)
        nlinarith [sq_nonneg ((b:ℝ)-4)]
      · have h6 : (6 : ℝ) ≤ b := by exact_mod_cast (show 6 ≤ b by omega)
        nlinarith [sq_nonneg ((b:ℝ)-6)]
    have ht : x^2 ≤ 100*t^2 := by
      dsimp [t]; nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg x)]
    apply (le_of_mul_le_mul_right (a := x) (by nlinarith only [ht, hid, hz, sq_nonneg (d-x+t)]) hx)

private noncomputable def iso (d : ℝ) (n : ℕ) : ℝ := if n = 0 then d^2/5 else 0

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def energy (J : ℕ) (d : ℝ) : ℝ :=
  ds G (fun y p => cost (G.degree y) d (group G J y p).card) + ∑ y, iso d (G.degree y)

omit [DecidableEq V] in
private lemma ds_mul (k : ℝ) (f : V → V → ℝ) :
    ds G (fun y p => k * f y p) = k * ds G f := by simp [ds, mul_sum]
omit [DecidableEq V] in
private lemma ds_const (k : ℝ) : ds G (fun _ _ => k) = (dartCount G : ℝ) * k := by
  simp [ds, dartCount, sum_mul, nsmul_eq_mul]
omit [DecidableEq V] in
private lemma ds_le {f g : V → V → ℝ} (h : ∀ y p, p ∈ G.neighborFinset y → f y p ≤ g y p) :
    ds G f ≤ ds G g := sum_le_sum fun y _ => sum_le_sum (h y)

/-- Exactly one copy of `d²/5` per vertex, including the isolates. -/
private lemma energy_expand (J : ℕ) (d : ℝ) :
    energy G J d = ds G (fun y p => (G.degree y : ℝ) / (group G J y p).card) +
      (d/25) * ds G (fun y p => ((group G J y p).card : ℝ)) +
      (Fintype.card V : ℝ) * (d^2/5) - (dartCount G : ℝ) * (3*d/5) := by
  have hi : ds G (fun y _ => d^2/(5*(G.degree y : ℝ))) + ∑ y, iso d (G.degree y) =
      (Fintype.card V : ℝ) * (d^2/5) := by
    unfold ds
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y : V, d^2/5 := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
        by_cases hy : G.degree y = 0
        · simp [iso, hy]
        · have hx : (G.degree y : ℝ) ≠ 0 := by exact_mod_cast hy
          simp only [iso, if_neg hy, add_zero]
          field_simp
      _ = _ := by simp [nsmul_eq_mul]
  have hsum (f g : V → V → ℝ) : ds G (fun y p => f y p + g y p) = ds G f + ds G g := by
    simp [ds, sum_add_distrib]
  have hsub (f g : V → V → ℝ) : ds G (fun y p => f y p - g y p) = ds G f - ds G g := by
    simp [ds, sum_sub_distrib]
  simp only [energy, cost, hsub, hsum, ds_mul, ds_const]
  linarith only [hi]

/-- Nonzero degrees replicate the scalar variance term exactly `degree` times. -/
private lemma stability_bounds {J : ℕ} (d : ℝ) (hG : BookFree G 9) (hJ : 90 ≤ J) :
    (∑ y, ((G.degree y : ℝ)-d)^2) ≤ 10 * energy G J d ∧
    ds G (fun y p => (G.degree y : ℝ) * bit ((group G J y p).card ≠ 5)) ≤ 500 * energy G J d := by
  let e y p := cost (G.degree y) d (group G J y p).card
  have he y p (hp : p ∈ G.neighborFinset y) :
      ((G.degree y : ℝ)-d)^2/(G.degree y : ℝ) ≤ 10 * e y p ∧
      (G.degree y : ℝ) * bit ((group G J y p).card ≠ 5) ≤ 500 * e y p := by
    apply cost_bounds
    · exact_mod_cast (show 0 < G.degree y by simpa using card_pos.mpr ⟨p,hp⟩)
    · simp
    · rw [card_group]; exact Nat.add_le_add_right (card_friends_le (k := 8) hG hJ ((G.mem_neighborFinset ..).mp hp)) 1
  have hv (y : V) : ((G.degree y : ℝ)-d)^2 ≤ 10 * ((∑ p ∈ G.neighborFinset y, e y p) + iso d (G.degree y)) := by
    by_cases hy : G.degree y = 0
    · have hn : G.neighborFinset y = ∅ := card_eq_zero.mp (by simpa using hy)
      simp [iso, hn, hy]; nlinarith only [sq_nonneg d]
    · have hx : (G.degree y : ℝ) ≠ 0 := by exact_mod_cast hy
      have h := sum_le_sum fun p hp => (he y p hp).1
      rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, mul_div_cancel₀ _ hx, ← mul_sum] at h
      simpa [iso, hy] using h
  have hvar := sum_le_sum (s := univ) fun y _ => hv y
  simp only [← mul_sum, sum_add_distrib] at hvar
  have hw := ds_le G fun y p hp => (he y p hp).2
  rw [ds_mul] at hw
  have hI : 0 ≤ ∑ y, iso d (G.degree y) := sum_nonneg fun y _ => by unfold iso; split <;> positivity
  exact ⟨hvar, by unfold energy; change _ ≤ 500*(ds G e + _); linarith only [hw,hI]⟩

end EnergyAux
open EnergyAux
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Finite coverage and stability at an arbitrary positive reference degree. -/
theorem finiteControl {J : ℕ} {d : ℝ} (hG : BookFree G 9) (hJ : 90 ≤ J) (hd : 0 < d) :
    FiniteControl G J d := by
  have ⟨hV,hW⟩ := stability_bounds G d hG hJ
  have hwalk := walk_balance G J
  have hE := energy_expand G J d
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hU : ((unfit G J).card : ℝ) ≤ 16*((J : ℝ)+1)*(dartCount G : ℝ) := by
    exact_mod_cast card_unfit_le G (k := 8) (J := J) hG
  let H := ds G (fun y p => ((group G J y p).card : ℝ))
  have hH : (J : ℝ)*H ≤ (5*(J : ℝ)+32)*(dartCount G : ℝ) := by
    dsimp [H, ds]
    exact_mod_cast sum_group_le_nine G hG hJ
  have hH' : H ≤ 5*(dartCount G : ℝ)+32*(dartCount G : ℝ)/J := by
    apply (mul_le_mul_iff_right₀ hJ0).mp
    calc
      _ ≤ (5*(J : ℝ)+32)*(dartCount G : ℝ) := hH
      _ = _ := by field_simp
  have hterm := mul_le_mul_of_nonneg_left hH' (show 0 ≤ d/25 by positivity)
  change energy G J d = _ + (d/25)*H + _ - _ at hE
  have hmaster : 1000 * energy G J d + ((disagree G J).card : ℝ) ≤ 2000 * defect G J d := by
    unfold defect
    have h1 : 0 ≤ ((J : ℝ)+1)*(dartCount G : ℝ) := by positivity
    have h2 : 0 ≤ d*(dartCount G : ℝ)/(J : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ dartCount G := by positivity
    linear_combination 2000*hE + hwalk + 2*hW + 4000*hU + 2000*hterm + 16000*h1 + 1440*h2 + 16000*h3
  have hvar0 : 0 ≤ ∑ y, ((G.degree y : ℝ)-d)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hE0 : 0 ≤ energy G J d := by linarith only [hvar0,hV]
  have hD0 : (0 : ℝ) ≤ (disagree G J).card := by positivity
  have hdef : 0 ≤ defect G J d := by linarith only [hmaster,hE0,hD0]
  exact ⟨hdef, by linarith only [hmaster,hV,hD0,hdef], by linarith only [hmaster,hE0,hdef]⟩

end Book713
