import Submission.Graph.Sample

/-! # Absolute scales for the expander construction

With reserve expansion `n^.993`, the witnesses have size at least `n^.986/2`
and the return paths have length at most `ceil(4*n^.014)+2`. We bound all
rounding errors, including the natural division in the saturation budget.
-/

namespace CyclePartition.Expander

open Real Filter

noncomputable def reserveScale (n : ℕ) : ℝ := (n:ℝ)^(0.993:ℝ)
noncomputable def routeLength (n : ℕ) : ℕ := ⌈4*(n:ℝ)^2 / (reserveScale n)^2⌉₊ + 2
noncomputable def terminalCut (n : ℕ) : ℕ := ⌈3*(n:ℝ)^(0.5:ℝ)⌉₊
noncomputable def visitCap (n : ℕ) : ℕ := ⌈(n:ℝ)^(0.7:ℝ)⌉₊

structure Scales (n : ℕ) : Prop where
  pos : 0 < (n : ℝ)
  witness : (n:ℝ)^(0.97:ℝ) ≤ (reserveScale n)^2/(2*n)
  cut_pos : 0 < terminalCut n
  enough : 6*n ≤ terminalCut n * terminalCut n
  cap_pos : 0 < visitCap n
  room : 2*((2*visitCap n + 4*terminalCut n : ℕ):ℝ) +
    ((6*n*routeLength n/visitCap n : ℕ):ℝ) < (n:ℝ)^(0.96:ℝ)

theorem eventually_scales : ∀ᶠ n : ℕ in atTop, Scales n := by
  filter_upwards [eventually_ge_atTop 1,
    Sample.eventually_const_le_rpow 2 (by norm_num : (0:ℝ) < 0.016),
    Sample.eventually_const_le_rpow 100 (by norm_num : (0:ℝ) < 0.26)] with n hn hg hroom
  let x : ℝ := n
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hn
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hs : (reserveScale n)^2 = x^(1.986:ℝ) := by
    change (x^(0.993:ℝ))^2 = _
    rw [← rpow_mul_natCast hx.le]; norm_num
  have hw : x^(0.97:ℝ) ≤ (reserveScale n)^2 / (2*x) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [hs]
    calc x^(0.97:ℝ) * (2*x) ≤ x^(0.97:ℝ) * (x^(0.016:ℝ)*x) := by gcongr
         _ = x^(0.97:ℝ) * (x^(0.016:ℝ)*x^(1:ℝ)) := by rw [rpow_one]
         _ = _ := by rw [← rpow_add hx, ← rpow_add hx]; norm_num
  have hratio : 4*x^2 / (reserveScale n)^2 = 4*x^(0.014:ℝ) := by
    rw [hs,mul_div_assoc,← rpow_two,← rpow_sub hx]; norm_num
  have hL : (routeLength n : ℝ) ≤ 7*x^(0.014:ℝ) := by
    change (↑(⌈4*x^2/(reserveScale n)^2⌉₊ + 2) : ℝ) ≤ _
    rw [hratio, Nat.cast_add, Nat.cast_ofNat]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*x^(0.014:ℝ)),
      one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 0.014)]
  have hk : 3*x^(0.5:ℝ) ≤ (terminalCut n : ℝ) := Nat.le_ceil _
  have hksq : 6*n ≤ terminalCut n * terminalCut n := by
    have hsqrt : x^(0.5:ℝ) * x^(0.5:ℝ) = x := by rw [← rpow_add hx]; norm_num
    have hh : 6*x ≤ (terminalCut n : ℝ) * terminalCut n := calc
      6*x ≤ 9*x := by linarith only [hx]
      _ = (3*x^(0.5:ℝ))*(3*x^(0.5:ℝ)) := by linarith only [hsqrt]
      _ ≤ _ := mul_le_mul hk hk (by positivity) (Nat.cast_nonneg _)
    dsimp only [x] at hh
    exact_mod_cast hh
  have hkhi : (terminalCut n : ℝ) ≤ 4*x^(0.7:ℝ) := by
    have hh : (terminalCut n : ℝ) < 3*x^(0.5:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hh, one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 0.5),
      rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.5:ℝ) ≤ 0.7)]
  have ht : x^(0.7:ℝ) ≤ (visitCap n : ℝ) := Nat.le_ceil _
  have hthi : (visitCap n : ℝ) ≤ 2*x^(0.7:ℝ) := by
    have hh : (visitCap n : ℝ) < x^(0.7:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hh, one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 0.7)]
  have hnum : (↑(6*n*routeLength n) : ℝ) ≤ 42*x^(1.014:ℝ) := calc
    (↑(6*n*routeLength n) : ℝ) = 6*x*(routeLength n : ℝ) := by push_cast; rfl
    _ ≤ 6*x*(7*x^(0.014:ℝ)) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = 42*(x^(1:ℝ)*x^(0.014:ℝ)) := by rw [rpow_one]; ring
    _ = _ := by rw [← rpow_add hx]; norm_num
  have hquot : ((6*n*routeLength n/visitCap n : ℕ):ℝ) ≤ 42*x^(0.7:ℝ) := calc
    _ ≤ (↑(6*n*routeLength n) : ℝ) / (visitCap n : ℝ) := Nat.cast_div_le
    _ ≤ (42*x^(1.014:ℝ)) / (x^(0.7:ℝ)) := by gcongr
    _ = 42*x^(0.314:ℝ) := by rw [mul_div_assoc, ← rpow_sub hx]; norm_num
    _ ≤ _ := by gcongr; norm_num
  have hbig : 100*x^(0.7:ℝ) ≤ x^(0.96:ℝ) := calc
    _ ≤ x^(0.26:ℝ)*x^(0.7:ℝ) := by gcongr
    _ = _ := by rw [← rpow_add hx]; norm_num
  refine ⟨hx,hw,Nat.ceil_pos.mpr (by positivity),hksq,Nat.ceil_pos.mpr (by positivity),?_⟩
  push_cast
  change 2*(2*(visitCap n:ℝ) + 4*(terminalCut n:ℝ)) + _ < x^(0.96:ℝ)
  linarith only [hbig,hquot,hthi,hkhi,rpow_pos_of_pos hx (0.7:ℝ)]

end CyclePartition.Expander
