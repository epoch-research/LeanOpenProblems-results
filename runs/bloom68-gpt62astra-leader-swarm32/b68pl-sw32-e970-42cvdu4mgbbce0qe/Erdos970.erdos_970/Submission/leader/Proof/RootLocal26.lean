import Submission.Proof.RootScale26

/-! # Applying a uniform local square-root BT profile on the actual signed root rows -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace Erdos970.RootScale26
open Finset Real Filter Asymptotics
open scoped BigOperators Classical Topology

/-- Same underlying finite set as `Actual25.intRough`. -/
def survivors (z H:ℕ) (a:ℤ) : Finset ℤ := (Ico a (a+H)).filter fun x =>∀ p∈z.primesLE, ¬(p:ℤ)∣x

/-- At most one slot appended to a floor-length deflated interval, for every origin. -/
lemma deflate {u H p z s:ℕ} {a:ℤ} (hp:0<p) (hs : s≤z) (hu : u=H/p) :
    #((survivors z H a).filter fun x => (p:ℤ)∣x) ≤
    #(survivors s u ((a-1)/(p:ℤ)+1)) + 1 := by
  let l := (a-1)/(p:ℤ)+1
  have hp0 : 0 < (p:ℤ) := by exact_mod_cast hp
  have ha : a ≤ l*p := by dsimp [l]; have := Int.lt_ediv_add_one_mul_self (a-1) hp0; omega
  have hHp : H < (u+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have hHp' : (H:ℤ) < ((u:ℤ)+1)*p := by exact_mod_cast hHp
  let T := insert (l+u) (survivors s u l)
  apply (card_le_card (t:=T.image fun y : ℤ => (p:ℤ)*y) ?_).trans (card_image_le.trans (card_insert_le ..))
  intro x hx
  obtain ⟨hx,y,rfl⟩ := mem_filter.mp hx
  obtain ⟨hx0,hq⟩ := mem_filter.mp hx
  obtain ⟨h0,h1⟩ := mem_Ico.mp hx0
  have hy0 : l≤y := by
    have := (Int.ediv_lt_iff_lt_mul hp0).mpr (show a-1 < y*p by rw [mul_comm]; omega)
    dsimp only [l]; omega
  have hy1 : y≤l+u := by
    have : y*p < (l+u+1)*p := by nlinarith only [h1,ha,hHp']
    have := (mul_lt_mul_iff_left₀ hp0).mp this
    omega
  refine mem_image.mpr ⟨y,?_,rfl⟩
  rcases eq_or_lt_of_le hy1 with h|h
  · exact mem_insert.mpr (.inl h)
  · apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hy0,h⟩,fun q hq' hd =>hq q (Nat.primesLE_mono hs hq') (dvd_mul_of_dvd_right hd _)⟩

lemma sqrt_div_le {H p:ℕ} (hp:0<p) (hcut : ⌊(H:ℝ)^(1/3:ℝ)⌋₊ <p) :
    (H/p).sqrt ≤ ⌊(H:ℝ)^(1/3:ℝ)⌋₊ := by
  let t:ℝ := (H:ℝ)^(1/3:ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htp : t<p := Nat.lt_of_floor_lt hcut
  have htc : t^3=(H:ℝ) := by
    dsimp [t]; rw [←rpow_mul_natCast (by positivity) _ 3,show (1/3:ℝ)*((3:ℕ):ℝ) = 1 by norm_num,rpow_one]
  apply (Nat.le_floor_iff ht).mpr
  by_contra! he
  have hm : (H/p:ℕ)*p ≤ H := Nat.div_mul_le_self _ _
  have hm' : ((H/p:ℕ):ℝ)*p ≤ H := by exact_mod_cast hm
  have hr' : (↑(H/p).sqrt:ℝ)^2 ≤ ↑(H/p:ℕ) := by exact_mod_cast Nat.sqrt_le' (H/p)
  have hs : t^2 < (↑(H/p).sqrt:ℝ)^2 := by nlinarith
  have : t^3 < ((H/p:ℕ):ℝ)*p := calc t^3 = t^2*t := by ring
                                        _ < (↑(H/p:ℕ):ℝ)*p := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
                                            (hs.trans_le hr') htp.le (sq_nonneg _) (by exact_mod_cast hp)
  linarith

def localBound (b:ℝ) := ∀ᶠ Y:ℕ in atTop, ∀ a:ℤ,
    (↑(survivors Y.sqrt Y a).card:ℝ) ≤ 2*Y/(log Y + b*log (log Y))

lemma single_rows {β b : ℝ} (hb : 0 < b) (hβ : β < b) (good : localBound b) :
    ∀ᶠ H:ℕ in atTop, ∀ p:ℕ, 0<p → ⌊(H:ℝ)^(1/3:ℝ)⌋₊ < p →
    (p:ℝ) ≤ exp (log H/2)*log H → ∀a:ℤ,
    (#((survivors ⌊(H:ℝ)^(1/3:ℝ)⌋₊ H a).filter fun x => (p:ℤ)∣x):ℝ) ≤
    2*(H:ℝ)/((p:ℝ)*(log H-log p+β*log (log H)))+1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp good
  filter_upwards [scale hb hβ N,eventually_gt_atTop 0] with H hS hH p hp hcut hup a
  rw [exp_half, exp_log (by exact_mod_cast hH)] at hup
  obtain ⟨hu,hpos,hden⟩ := hS p hp hup
  have h := deflate (a:=a) (H:=H) hp (sqrt_div_le hp hcut) rfl
  have h' := hN (H/p) hu ((a-1)/(p:ℤ)+1)
  have hx : 0<(p:ℝ) := by exact_mod_cast hp
  calc
    _ ≤ (↑(survivors (H/p).sqrt (H/p) ((a-1)/(p:ℤ)+1)).card:ℝ)+1 := by exact_mod_cast h
    _ ≤ 2*(↑(H/p:ℕ):ℝ)/(log (↑(H/p:ℕ):ℝ)+b*log (log (↑(H/p:ℕ):ℝ)))+1 := by linarith
    _ ≤ 2*((H:ℝ)/p)/(log H-log p+β*log (log H))+1 := by gcongr; exact Nat.cast_div_le
    _ = _ := by rw [←mul_div_assoc, div_div]

end Erdos970.RootScale26
