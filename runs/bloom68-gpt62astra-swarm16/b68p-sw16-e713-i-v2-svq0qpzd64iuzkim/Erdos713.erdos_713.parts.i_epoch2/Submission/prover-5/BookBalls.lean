import Submission.BookBallsLocal

/-!
# Two-radius twin balls at nice centers

`exists_twinBall_centers` is the finite extraction step. The inner ball is
restricted to **the original set** `T`; the outer bound even holds in all of
`V`. No book or thin-edge hypothesis is needed again once `NiceCenters`
and the absolute dart-capacity bound in `Input` are available.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace MarkStab
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

namespace BallProof

/-- A symmetric threshold relation, broad enough to contain every strong
partner of a regular center. Used to charge partners outside `T` backwards. -/
private def largeCo (D : ℝ) (U : Finset V) (x : V) : Finset V :=
  U.filter fun u ↦ D/2 ≤ co G x u

private theorem largeCo_swap (D : ℝ) (T U : Finset V) :
    (∑ x ∈ T, ((largeCo G D U x).card : ℝ)) = ∑ u ∈ U, ((largeCo G D T u).card : ℝ) := calc
  _ = ∑ x ∈ T, ∑ _u ∈ largeCo G D U x, (1:ℝ) := by simp
  _ = ∑ u ∈ U, ∑ _x ∈ largeCo G D T u, (1:ℝ) := by
    apply sum_comm'
    intro x u
    simp only [largeCo, mem_filter, co_comm G x u]
    tauto
  _ = _ := by simp

private theorem largeCo_card {L : ℕ} {d D e : ℝ} (I : Input G L d D e) (hL : (L:ℝ) ≤ D/2)
    (U : Finset V) (x : V) : ((largeCo G D U x).card : ℝ) ≤ 6*d*(degR G x/D) := by
  have hth := threshold_card_le_caps G (x := x) (U := largeCo G D U x) hL
    fun _ hu ↦ (mem_filter.mp hu).2
  have hc : (∑ y ∈ G.neighborFinset x, cap G L x y) ≤ degR G x*(3*d) := calc
    _ ≤ ∑ _y ∈ G.neighborFinset x, 3*d := sum_le_sum fun y hy ↦ I.capHi x y ((G.mem_neighborFinset x y).mp hy)
    _ = _ := by simp [degR]
  calc
    _ ≤ (6*d*degR G x)/D := (le_div_iff₀ I.Dpos).mpr (by linarith only [hth.trans hc])
    _ = _ := by ring

/-- Weighted Markov cut on the number of partners in the complement. -/
private theorem cut_largeCo {L : ℕ} {d D e t : ℝ} {T : Finset V} (I : Input G L d D e)
    (ht : 0 < t) (ht1 : t ≤ 1) (hL : (L:ℝ) ≤ D/2) (hM : mass G D Tᶜ ≤ t^3*nR V)
    (hreg : ∀ x ∈ T, degR G x / D ≤ 2) :
    ∃ T1 ⊆ T, mass G D T1ᶜ ≤ 19*t^2*nR V ∧
      ∀ x ∈ T1, ((largeCo G D Tᶜ x).card : ℝ) ≤ t*d := by
  let P (x : V) := ((largeCo G D Tᶜ x).card : ℝ) ≤ t*d
  let T1 := T.filter P
  let B := T.filter fun x ↦ ¬ P x
  have hB : B ⊆ T := filter_subset ..
  have h6 : 0 ≤ 6*d := by linarith only [I.dpos]
  have hsum : (∑ x ∈ T, ((largeCo G D Tᶜ x).card : ℝ)) ≤ (6*d)*mass G D Tᶜ := calc
    _ = ∑ u ∈ Tᶜ, ((largeCo G D T u).card : ℝ) := largeCo_swap G D T Tᶜ
    _ ≤ ∑ u ∈ Tᶜ, (6*d)*(1+degR G u/D) := sum_le_sum fun u _ ↦
      (largeCo_card G I hL T u).trans (mul_le_mul_of_nonneg_left (by linarith) h6)
    _ = _ := by simp only [mass, mul_sum]
  have hcard : (B.card : ℝ) ≤ 6*t^2*nR V := by
    apply le_of_mul_le_mul_right _ (mul_pos ht I.dpos)
    calc
      _ = ∑ _x ∈ B, t*d := by simp
      _ ≤ ∑ x ∈ B, ((largeCo G D Tᶜ x).card : ℝ) := sum_le_sum fun x hx ↦
        (lt_of_not_ge (mem_filter.mp hx).2).le
      _ ≤ ∑ x ∈ T, ((largeCo G D Tᶜ x).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hB fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ (6*d)*mass G D Tᶜ := hsum
      _ ≤ (6*d)*(t^3*nR V) := mul_le_mul_of_nonneg_left hM h6
      _ = _ := by ring
  have hMB : mass G D B ≤ B.card*3 := calc
    _ ≤ ∑ _x ∈ B, (3:ℝ) := sum_le_sum fun x hx ↦ by linarith only [hreg x (hB hx)]
    _ = _ := by simp
  have hset : T1ᶜ = Tᶜ ∪ B := by ext x; by_cases hx : x ∈ T <;> simp [T1, B, hx]
  have hdisj : Disjoint Tᶜ B := disjoint_left.mpr fun _ hx hbx ↦ (mem_compl.mp hx) (hB hbx)
  refine ⟨T1, filter_subset .., ?_, fun x hx ↦ (mem_filter.mp hx).2⟩
  calc
    mass G D T1ᶜ = mass G D Tᶜ + mass G D B := by simp only [hset, mass, sum_union hdisj]
    _ ≤ t^3*nR V + B.card*3 := add_le_add hM hMB
    _ ≤ 19*t^2*nR V := by
      have ht3 : t^3 ≤ t^2 := by nlinarith only [mul_le_mul_of_nonneg_right ht1 (sq_nonneg t)]
      linarith only [hcard, mul_le_mul_of_nonneg_right ht3 I.Npos.le]

private theorem degree_window {D a t : ℝ} (hD : 0 < D) (hat : a ≤ t) {x : V}
    (hreg : |degR G x/D-1| ≤ a) : (1-t)*D ≤ degR G x ∧ degR G x ≤ (1+t)*D := by
  obtain ⟨hl, hu⟩ := abs_le.mp hreg
  exact ⟨(le_div_iff₀ hD).mp (by linarith only [hl, hat]),
    (div_le_iff₀ hD).mp (by linarith only [hu, hat])⟩

/-- All partners in a doubled ball consume almost one full degree of the
center in the capacity identity. No regularity of these partners is needed. -/
private theorem outer_ball {L : ℕ} {d D e a b t : ℝ} {x : V} (I : Input G L d D e)
    (ht : 0 < t) (ht0 : t ≤ 1/1000) (hL : 10*(L:ℝ) ≤ D) (ha : 0 ≤ a) (ha2 : a ≤ t^2)
    (hb2 : b ≤ t^2) (hk : D/2 ≤ degR G x) (hsmall : nPairs G L d a x ≤ b*(degR G x)^2) :
    ((twinBall G univ x (2*(8*t)*D)).card : ℝ) ≤ (1+40*t)*d := by
  let k := degR G x
  let U := twinBall G univ x (2*(8*t)*D)
  have hk0 : 0 < k := (half_pos I.Dpos).trans_le hk
  have hp : (1:ℝ)/2 ≤ 1-32*t := by linarith only [ht0]
  have hp0 : 0 < 1-32*t := (by norm_num : (0:ℝ) < 1/2).trans_le hp
  have hpL : (L:ℝ) ≤ (1-32*t)*k := by
    linarith only [hL, I.Dpos, mul_le_mul hp hk (half_pos I.Dpos).le hp0.le]
  have hU (u : V) (hu : u ∈ U) : (1-32*t)*k ≤ co G x u := by
    have hd : distN G x u ≤ 2*(8*t)*D := (mem_filter.mp hu).2
    have hco : co G x u ≤ degR G u := (co_comm G x u).le.trans (co_le_degree G u x)
    linarith only [distN_eq G x u, hd, hco, mul_le_mul_of_nonneg_left hk ht.le]
  have hsum := (threshold_card_le_caps G hpL hU).trans (center_caps G I ha hk0 hsmall)
  have hfac : 1+a+3*b ≤ (1+40*t)*(1-32*t) := by
    nlinarith only [ha2, hb2, mul_le_mul_of_nonneg_right ht0 ht.le, ht.le]
  apply le_of_mul_le_mul_right _ (mul_pos hp0 hk0)
  calc
    _ ≤ (1+a+3*b)*d*k := hsum
    _ ≤ ((1+40*t)*d)*((1-32*t)*k) := by
      nlinarith only [mul_le_mul_of_nonneg_right hfac (mul_nonneg I.dpos.le hk0.le)]

private theorem inner_ball {d D t : ℝ} {T : Finset V} {x : V} (hx : x ∈ T) (ht : 0 < t) (hD : 0 < D)
    (hwin : ∀ u ∈ T, (1-t)*D ≤ degR G u ∧ degR G u ≤ (1+t)*D)
    (hk : degR G x ≤ 2*D) (hhalf : D/2 ≤ (1-t)*degR G x)
    (hcrt : (1-5*t)*d ≤ ((strong G t x).card : ℝ))
    (hbad : ((largeCo G D Tᶜ x).card : ℝ) ≤ t*d) :
    (1-6*t)*d ≤ ((twinBall G T x (8*t*D)).card : ℝ) := by
  let Q := strong G t x
  have hco {u : V} (hu : u ∈ Q) : (1-t)*degR G x ≤ co G x u := (mem_filter.mp hu).2
  have hsubB : Q \ T ⊆ largeCo G D Tᶜ x := fun u hu ↦
    mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp hu).2, hhalf.trans (hco (mem_sdiff.mp hu).1)⟩
  have hsubA : Q ∩ T ⊆ twinBall G T x (8*t*D) := by
    intro u hu
    obtain ⟨huQ, huT⟩ := mem_inter.mp hu
    refine mem_filter.mpr ⟨huT, ?_⟩
    linarith only [distN_eq G x u, hco huQ, (hwin x hx).1, (hwin u huT).2,
      mul_le_mul_of_nonneg_left hk ht.le, mul_nonneg ht.le hD.le]
  have hA : ((Q ∩ T).card : ℝ) ≤ (twinBall G T x (8*t*D)).card := Nat.cast_le.mpr (card_le_card hsubA)
  have hB : ((Q \ T).card : ℝ) ≤ t*d := (Nat.cast_le.mpr (card_le_card hsubB)).trans hbad
  have hsplit : ((Q \ T).card : ℝ) + (Q ∩ T).card = Q.card := by exact_mod_cast card_sdiff_add_card_inter Q T
  linarith only [hA, hB, hsplit, hcrt]

end BallProof
open BallProof

/-- **Finite Step 2: twin-ball extraction.** Radius `r=8*t0` and absolute constants:
exceptional mass at most `19*t0²*N`, inner loss at most `6*t0*d`, and outer
excess at most `40*t0*d`. Only the outer ball is taken in the whole vertex set.
The assumptions allow arbitrarily smaller input tolerances than `t0²,t0²,t0³`. -/
theorem exists_twinBall_centers {L : ℕ} {d D e a b c t0 : ℝ} {T : Finset V}
    (I : Input G L d D e) (hT : NiceCenters G L d D a b c T)
    (ht : 0 < t0) (ht0 : t0 ≤ 1/1000) (ha : a ≤ t0^2) (hb : b ≤ t0^2) (hc : c ≤ t0^3)
    (hL : 10*(L:ℝ) ≤ D) :
    ∃ T1 ⊆ T, mass G D T1ᶜ ≤ 19*t0^2*nR V ∧ ∀ x ∈ T1,
      (1-6*t0)*d ≤ ((twinBall G T x (8*t0*D)).card : ℝ) ∧
      ((twinBall G univ x (2*(8*t0)*D)).card : ℝ) ≤ (1+40*t0)*d := by
  have ht1 : t0 < 1 := by linarith only [ht0]
  have hat : a ≤ t0 := ha.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht1.le ht.le])
  have hwin (x : V) (hx : x ∈ T) := degree_window G I.Dpos hat (hT.regD x hx)
  have hreg (x : V) (hx : x ∈ T) : degR G x ≤ 2*D := (hwin x hx).2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [ht1]) I.Dpos.le)
  have hM := hT.massBad.trans (mul_le_mul_of_nonneg_right hc I.Npos.le)
  have hL' : (L:ℝ) ≤ D/2 := by linarith only [hL, I.Dpos]
  obtain ⟨T1, hsub, hmass, hcut⟩ := cut_largeCo G I ht ht1.le hL' hM
    (fun x hx ↦ (div_le_iff₀ I.Dpos).mpr (hreg x hx))
  refine ⟨T1, hsub, hmass, ?_⟩
  intro x hx
  have hxT := hsub hx
  have hk : D/2 ≤ degR G x := le_trans (by linarith only [mul_le_mul_of_nonneg_right ht0 I.Dpos.le, I.Dpos])
    (hwin x hxT).1
  have hk0 := (half_pos I.Dpos).trans_le hk
  have hhalf : D/2 ≤ (1-t0)*degR G x := by
    linarith only [(hwin x hxT).1, mul_le_mul_of_nonneg_left (hreg x hxT) ht.le,
      mul_le_mul_of_nonneg_right ht0 I.Dpos.le, I.Dpos]
  have hstrong := many_strong G I.dpos.le ht ht1 ha hb hk0 (hT.almost x hxT)
  exact ⟨inner_ball G hxT ht I.Dpos hwin (hreg x hxT) hhalf hstrong (hcut x hx),
    outer_ball G I ht ht0 hL ((abs_nonneg _).trans (hT.regD x hxT)) ha hb hk (hT.almost x hxT)⟩

end MarkStab
