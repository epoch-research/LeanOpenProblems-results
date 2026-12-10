import Submission.E101.Weld.TileEmit
import Submission.E101.Weld.TileTrim

/-! # The mixed-pair bill producing the dyadic product test

Use only `+` wires of port 0 and `−` wires of port 1. On a bad tile pay the
actual number of ordered cross-port pairs in the half-open tile. On a good
tile just one endpoint of each ordered pair is exceptional. No count of
*different points* could substitute for this bill. -/
namespace E101.Weld
open Finset
open scoped Classical
noncomputable section
namespace Patch
variable {W P : Type*} (D : Patch W P)

def ports (a : Fin 4) := D.bank.filter fun i => D.role i = a

def contacts (s : ℕ) (u : Tile) := ((D.ports 0) ×ˢ (D.ports 1)).filter fun ij => addr s (D.cross ij) = u

def weight (s : ℕ) (G : Tile → Bool) (u : Tile) : ℝ :=
  if G u then 0 else 1 + (D.contacts s u).card / (s:ℝ)^2

theorem weight_nn (s : ℕ) (G : Tile → Bool) (u : Tile) : 0 ≤ D.weight s G u := by
  unfold weight; split <;> positivity

variable {D} {s N e r d : ℕ} {A η : ℝ} {G : Tile → Bool}
variable (Q : D.Quality A s G r N e) (T : D.Test A s G e)

def Test.mixed (s : ℕ) (u : Tile) := (D.contacts s u).filter fun ij => T.E ij.1 = true ∧ T.E ij.2 = false

include Q in
theorem mixed_good (gap : D.PortGap d) {u} (h : G u = true) : (T.mixed s u).card ≤ N*e := by
  let B := D.wires A s u
  let X := B.filter fun i => T.E i ≠ T.sign u
  have hx (ij) (hp : ij ∈ T.mixed s u) : ij.1 ∈ B ∧ ij.2 ∈ B ∧ T.E ij.1 = true ∧ T.E ij.2 = false := by
    obtain ⟨hc,he⟩ := mem_filter.mp hp; obtain ⟨hab,ha⟩ := mem_filter.mp hc
    obtain ⟨i,j⟩ := mem_product.mp hab
    obtain ⟨hi,ri⟩ := mem_filter.mp i; obtain ⟨hj,rj⟩ := mem_filter.mp j
    have ne : D.vel ij.1 ≠ D.vel ij.2 := by
      intro eqn; have impossible := gap _ hi ri _ hj rj; norm_num [eqn] at impossible
    obtain ⟨h1,h2⟩ := Stationary.crossPoint_solves ne (D.off ij.1) (D.off ij.2)
    dsimp only [B]; rw [← ha]
    exact ⟨D.listed Q.width Q.size (q := D.cross ij) hi h1, D.listed Q.width Q.size (q := D.cross ij) hj h2,he⟩
  cases eqn : T.sign u with
  | true =>
    have sub : T.mixed s u ⊆ B ×ˢ X := fun ij hp =>
      mem_product.mpr ⟨(hx ij hp).1,mem_filter.mpr ⟨(hx ij hp).2.1,by simp [eqn,(hx ij hp).2.2.2]⟩⟩
    exact (card_le_card sub).trans ((card_product ..) ▸ Nat.mul_le_mul (Q.wires_le u h) (T.few u h))
  | false =>
    have sub : T.mixed s u ⊆ X ×ˢ B := fun ij hp =>
      mem_product.mpr ⟨mem_filter.mpr ⟨(hx ij hp).1,by simp [eqn,(hx ij hp).2.2.1]⟩,(hx ij hp).2.1⟩
    rw [Nat.mul_comm N]; exact (card_le_card sub).trans ((card_product ..) ▸ Nat.mul_le_mul (T.few u h) (Q.wires_le u h))

/-- Each product pair is charged to its actual physical contact tile. Even
if many pairs concur their ordered names survive the injection unchanged. -/
theorem pair_bill (gap : D.PortGap d) (hs : 0 < s) (z : Tile) (n : ℕ) :
    (T.emit z n true 0).card * (T.emit z n false 1).card ≤ ∑ u ∈ square z (radius d n), (T.mixed s u).card := by
  let F := T.emit z n true 0 ×ˢ T.emit z n false 1
  have sub : F ⊆ (square z (radius d n)).biUnion (T.mixed s) := by
    intro ij h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    obtain ⟨hi,ri,ei,p,hp,hit⟩ := T.emit_spec h1
    obtain ⟨hj,rj,ej,q,hq,hit'⟩ := T.emit_spec h2
    have he := D.cross_addr gap hs hp hq hi ri hj rj hit hit'
    exact mem_biUnion.mpr ⟨addr s (D.cross ij),he,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hi,ri⟩,mem_filter.mpr ⟨hj,rj⟩⟩,rfl⟩,ei,ej⟩⟩
  rw [← card_product]; exact (card_le_card sub).trans card_biUnion_le

include Q in
theorem mixed_budget (gap : D.PortGap d) {z : Tile} {n K : ℕ} (seed : BudgetSeed (D.weight s G) z K η)
    (hn : radius d n ≤ K) :
    ((T.emit z n true 0).card : ℝ) * (T.emit z n false 1).card ≤
      (N*e + (s:ℝ)^2*η) * (square z (radius d n)).card := by
  let C := square z (radius d n)
  have local' (u : Tile) : ((T.mixed s u).card : ℝ) ≤ N*e + (s:ℝ)^2*(D.weight s G u) := by
    cases h : G u with
    | true => simpa only [weight,h,if_true,mul_zero,add_zero] using
                (show ((T.mixed s u).card : ℝ) ≤ N*e by exact_mod_cast mixed_good Q T gap h)
    | false =>
      have le : ((T.mixed s u).card : ℝ) ≤ (D.contacts s u).card := by exact_mod_cast card_le_card (filter_subset ..)
      have hs : (0:ℝ) < s := by exact_mod_cast Q.size
      simp only [weight,h,Bool.false_eq_true,if_false,mul_add,mul_one,mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')]
      linarith [sq_nonneg (s:ℝ),mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) e)]
  have avg : (∑ u ∈ C, D.weight s G u) ≤ η*C.card := (div_le_iff₀ (Nat.cast_pos.mpr (card_square_pos ..))).mp (seed _ hn)
  calc _ ≤ ∑ u ∈ C, ((T.mixed s u).card:ℝ) := by exact_mod_cast pair_bill T gap Q.size z n
       _ ≤ ∑ u ∈ C, ((N:ℝ)*e + (s:ℝ)^2 * D.weight s G u) := sum_le_sum fun u _ => local' u
       _ ≤ _ := by
         rw [sum_add_distrib,← mul_sum C (fun u => D.weight s G u), sum_const,nsmul_eq_mul]; change _ ≤ _ * (C.card:ℝ)
         linarith only [mul_le_mul_of_nonneg_left avg (sq_nonneg (s:ℝ))]

def halo (d R : ℕ) := 9*(d+2)*R

def areaFactor (d : ℕ) := (2*(d+2)+1)^2

theorem radius_le_halo {R n : ℕ} (hR : 0 < R) (hn : n ≤ 4*R) : radius d n ≤ halo d R := by
  dsimp [radius,halo]; calc _ ≤ (d+2)*(9*R) := Nat.mul_le_mul_left _ (by omega)
                            _ = _ := by ring

theorem area_le (z : Tile) (n : ℕ) : (square z (radius d n)).card ≤ areaFactor d * (square z n).card := by
  simp only [card_square,areaFactor,← mul_pow]; apply Nat.pow_le_pow_left; dsimp [radius]; nlinarith

/-- Comparison of the two physical bills in row-count units. The remaining
strict inequality on constants is independent of the crop radius. -/
def Slack (s r N e d : ℕ) (η : ℝ) : Prop :=
  (s:ℝ)^2 * (areaFactor d) * ((N:ℝ)*e+(s:ℝ)^2*η) < (r:ℝ)^2*((1-η)/64)

include Q in
theorem physical_test (gap : D.PortGap d) {z : Tile} {R n : ℕ} (hR : 0 < R) (hn : n ≤ 4*R)
    (hη : 0 ≤ η) (slack : Slack s r N e d η) (seed : BudgetSeed (D.weight s G) z (halo d R) η) :
    ScaleTest T.color z n η (1/32) := by
  have hk := radius_le_halo (d := d) hR hn
  have hn' : n ≤ radius d n := by dsimp [radius]; nlinarith
  constructor
  · apply seed.bad_le (hn'.trans hk); intro u _; cases h : G u <;> simp [weight,Test.color,h]; positivity
  · let C : ℝ := (square z n).card
    let U : ℝ := (T.emit z n true 0).card; let V : ℝ := (T.emit z n false 1).card
    let p := fraction T.color z n (some true); let q := fraction T.color z n (some false)
    have l (b : Bool) (a : Fin 4) : (r:ℝ)*(fraction T.color z n (some b)*C) ≤ (side s n:ℝ)*(T.emit z n b a).card := by
      dsimp only [C]; rw [fraction_mul_card]; exact_mod_cast emission Q T z n b a
    have prod := mul_le_mul (l true 0) (l false 1) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (fraction_nonneg ..) (Nat.cast_nonneg _))) (by positivity)
    have iden : (side s n:ℝ)^2 = (s:ℝ)^2*C := by simp [C,side]; ring
    have area : ((square z (radius d n)).card : ℝ) ≤ areaFactor d * C := by dsimp only [C]; exact_mod_cast area_le (d := d) z n
    have nn : 0 ≤ (N:ℝ)*e + (s:ℝ)^2*η := by positivity
    have mixed : U*V ≤ ((N:ℝ)*e + (s:ℝ)^2*η)*(areaFactor d*C) :=
      (mixed_budget Q T gap seed hk).trans (mul_le_mul_of_nonneg_left area nn)
    have Cpos : 0 < C := Nat.cast_pos.mpr (card_square_pos ..)
    have main : (r:ℝ)^2*(p*q) ≤ (s:ℝ)^2*(areaFactor d)*((N:ℝ)*e+(s:ℝ)^2*η) := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos Cpos)
      calc _ ≤ (side s n:ℝ)^2*(U*V) := by dsimp only [p,q,U,V]; linarith only [prod]
           _ ≤ _ := by rw [iden]; linarith only [mul_le_mul_of_nonneg_left mixed (mul_nonneg (sq_nonneg (s:ℝ)) Cpos.le)]
    have strict := main.trans_lt slack
    have := lt_of_mul_lt_mul_left strict (sq_nonneg (r:ℝ))
    change p*q < _; linarith

end Patch
end
end E101.Weld
