import Submission.BlockAverage
import Submission.QuadMixed
import Submission.QuadCube
import Submission.PureCube

/-!
# Four-uniform families

Charge each missing width to links of that width and the preceding width.
The coefficients on widths two and three are affine interpolants between the
respective endpoints of `QuadMixed`; the leading row is the transversal cube
bound. All equalities of coefficients are written with positive denominators
cleared. The three transfer identities account for every link, including when
there are only two or three packets in total.
-/
namespace Erdos1020.Quads
open Finset Shift Blocks

/-- A nonnegative linear combination of certified rows (with a cancellable scale `k`). -/
private lemma mix {r j a b d a' b' d' A B D u v k : ℕ} (h : Row r j a b d)
    (h' : Row r j a' b' d') (hk : 0 < k)
    (ha : k*A = u*a+v*a') (hb : k*B = u*b+v*b') (hd : k*D = u*d+v*d') : Row r j A B D := by
  intro l c bs w hl hp
  have t := h l c bs w hl hp
  have t' := h' l c bs w hl hp
  apply Nat.le_of_mul_le_mul_left (c := k) _ hk
  calc
    _ = (k*A)*count l bs j + (k*B)*count l bs (j-1) := by ring
    _ = u*(a*count l bs j + b*count l bs (j-1)) + v*(a'*count l bs j + b'*count l bs (j-1)) := by rw [ha,hb]; ring
    _ ≤ u*(d*count (gaps r c) bs j) + v*(d'*count (gaps r c) bs j) :=
      Nat.add_le_add (Nat.mul_le_mul_left u t) (Nat.mul_le_mul_left v t')
    _ = (u*d+v*d')*count (gaps r c) bs j := by ring
    _ = _ := by rw [← hd, Nat.mul_assoc]

private def poly (s : ℕ) := 37*s^2+42*s+11
private def den (s : ℕ) := 2516*poly s
private def rate (s : ℕ) := 629*9*(s+1)*(3*s+1)*(3*s+2)

private def a (s : ℕ) : ℕ → ℕ
  | 1 => den s
  | 2 => 74*(1963*s^2+2213*s+574)
  | 3 => 153*(1287*s^2+1442*s+371)
  | _ => 0
private def b (s : ℕ) : ℕ → ℕ
  | 2 => 629*(81*s^2+95*s+26)
  | 3 => 37*(1377*s^2+1582*s+421)
  | 4 => 1377*poly s
  | _ => 0

private lemma rows {s : ℕ} (hs : 2 ≤ s) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 4) :
    Row 4 j (a s j) (b s j) (den s) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hs
  interval_cases j
  · apply mix (row_one (by decide : 2 ≤ 4)) (row_one (by decide)) (u := den (2+x)) (v := 0) (k := 1) (by decide) <;> simp [a,b]
  · apply mix row4_2_81 row4_2_5 (k := 561) (u := 629*x*(11*x+29)) (v := 128316*(113*x+297)) (by decide) <;>
      dsimp [a,b,den,poly] <;> ring_nf <;> ring
  · apply mix row4_3_27 row4_3_28 (k := 68450) (u := 2738*(799*x^2+3630*x+4011))
      (v := 2738*(459*x^2+2830*x+4251)) (by decide) <;> dsimp [a,b,den,poly] <;> ring_nf <;> ring
  · apply mix (row_four cube_bound) (row_four cube_bound) (k := 1) (u := 17*poly (2+x))
      (v := 0) (by decide) <;> dsimp [a,b,den,poly] <;> ring_nf

private lemma choose3Q (v : ℕ) (hv : 2 ≤ v) : (v.choose 3 : ℚ) = v*(v-1)*(v-2)/6 := by
  have h : (v.choose 3 : ℚ)*3 = v.choose 2*(v-2 : ℚ) := by exact_mod_cast Nat.choose_succ_right_eq v 2
  rw [Nat.cast_choose_two] at h
  linarith

private lemma choose4Q (v : ℕ) (hv : 3 ≤ v) : (v.choose 4 : ℚ) = v*(v-1)*(v-2)*(v-3)/24 := by
  have h : (v.choose 4 : ℚ)*4 = v.choose 3*(v-3 : ℚ) := by exact_mod_cast Nat.choose_succ_right_eq v 3
  rw [choose3Q v (by omega)] at h
  linarith

/-- Cleared-denominator certificate, valid for every number of packets `s ≥ 2`. -/
def certificate {s : ℕ} (hs : 2 ≤ s) : RowCertificate 4 s where
  den := den s
  rate := rate s
  a := a s
  b := b s
  positive := by unfold den poly; positivity
  scaled := by
    change (4*s+3-s).choose 4 * den s ≤ ( (4*s+3).choose 3 - (4*s+3-s).choose 3 ) * rate s
    rw [show 4*s+3-s = 3*s+3 by omega]
    have hh := Nat.choose_le_choose 3 (show 3*s+3 ≤ 4*s+3 by omega)
    qify [hh]
    rw [choose4Q _ (by omega), choose3Q _ (by omega), choose3Q _ (by omega)]
    dsimp only [den,poly,rate]; push_cast; exact le_of_eq (by ring)
  rows := fun _ h1 h2 => rows hs h1 h2
  transfer := by
    intro l hlo hhi hls
    interval_cases l <;> obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hls <;>
      dsimp only [a,b,den,rate,poly] <;> simp only [Nat.add_sub_cancel_left] <;> exact le_of_eq (by ring)

theorem slope {k : ℕ} (hk : 3 ≤ k) : Trace.LastLinkSlope 4 k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact slope_of_rows (by decide) (by omega) (certificate (by omega))

end Erdos1020.Quads
