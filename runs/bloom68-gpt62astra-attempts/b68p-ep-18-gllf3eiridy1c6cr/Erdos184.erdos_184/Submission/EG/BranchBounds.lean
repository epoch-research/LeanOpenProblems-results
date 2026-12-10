import Submission.EG.Toolbox

/-! # Choice of integer parameters for branches

Round the group routing width *first*. This makes the selector quota an exact
multiple of the number of colors, and the forbidden-set degree charge exactly
the robust denominator times the routing width. -/
namespace EG.Branch

/-- Palette size: the square of the screened degree bound. -/
def colors (scale : ℕ) := (scale^2)^2

def width (n scale : ℕ) := colors scale / (100*(lg n)^2)

def size (n scale : ℕ) := width n scale * (lg n)^2

def cap (n : ℕ) := 1 + 3*betaDen n

def routeDen (n : ℕ) := 16*cap n*(lg n)^2

theorem routeDen_pos (n : ℕ) : 0 < routeDen n := by
  have hL : 0 < lg n := Nat.succ_pos _
  unfold routeDen cap
  positivity

set_option exponentiation.threshold 2100

private theorem absorb {n scale c i : ℕ} (hk : 40000 ≤ lg n) (hc : c ≤ 40000^2)
    (hi : 2+i ≤ 2000) (hw : initialWidth n ≤ scale) : c*(lg n)^i ≤ scale := calc
  _ ≤ (lg n)^2*(lg n)^i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hk _))
  _ = (lg n)^(2+i) := (pow_add ..).symm
  _ ≤ initialWidth n := Nat.pow_le_pow_right (by omega) hi
  _ ≤ _ := hw

/-- Width after coloring and splitting still pays for all robust routing lanes. -/
theorem routing_rate {n scale : ℕ} (hk : 40000 ≤ lg n) (hw : initialWidth n ≤ scale) :
    1024*(scale^2+1)*routeDen n*(lg n)^2 ≤ width n scale := by
  let L := lg n
  have hL : 0 < L := by dsimp [L]; omega
  have hs : 0 < scale := (pow_pos hL 2000).trans_le hw
  have hb : 0 < L^12 := pow_pos hL _
  have hd : 0 < scale^2 := pow_pos hs _
  apply (Nat.le_div_iff_mul_le (show 0 < 100*L^2 by positivity)).mpr
  change 1024*(scale^2+1)*(16*(1+3*L^12)*L^2)*L^2*(100*L^2) ≤ (scale^2)^2
  calc
    _ ≤ 1024*(2*scale^2)*(16*(4*L^12)*L^2)*L^2*(100*L^2) := by gcongr <;> omega
    _ = (13107200*L^18)*scale^2 := by ring
    _ ≤ scale^2*scale^2 := Nat.mul_le_mul_right _
      ((absorb hk (by decide) (by decide) hw).trans (Nat.le_self_pow (by decide) _))
    _ = _ := (pow_two _).symm

theorem width_pos {n scale : ℕ} (hk : 40000 ≤ lg n) (hw : initialWidth n ≤ scale) : 0 < width n scale := by
  have hL : 0 < lg n := by omega
  apply lt_of_lt_of_le _ (routing_rate hk hw)
  unfold routeDen cap betaDen
  positivity

/-- The selector theorem allows any quota up to a third of the original width. -/
theorem selector_rate (n scale : ℕ) : 3*(2*(4*size n scale*colors scale)) ≤ scale^8/3 := by
  have hfit : 100*size n scale ≤ colors scale := calc
    _ = colors scale/(100*(lg n)^2) * (100*(lg n)^2) := by unfold size width; ring
    _ ≤ _ := Nat.div_mul_le_self ..
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  calc
    _ = (72*size n scale)*colors scale := by ring
    _ ≤ colors scale * colors scale := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold colors; ring

theorem tail_rate {n scale : ℕ} (hk : 40000 ≤ lg n) (hw : initialWidth n ≤ scale) : 4*lg n ≤ size n scale := by
  have h := width_pos hk hw
  calc
    _ ≤ (lg n)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ h

/-- Ordered collisions have expectation at most one quarter of a patch order. -/
theorem collision_rate {n scale H q : ℕ} (hk : 40000 ≤ lg n) (hw : initialWidth n ≤ scale)
    (hh : H ≤ q*scale*(lg n)^8) : 4*(scale^2*H) ≤ q*colors scale := by
  have h := absorb (c := 4) (i := 8) hk (by decide) (by decide) hw
  unfold colors
  nlinarith only [Nat.mul_le_mul_left (4*scale^2) hh, Nat.mul_le_mul_left (q*scale^3) h]

end EG.Branch
