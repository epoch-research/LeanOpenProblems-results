import Submission.RSMajor
import Submission.Weyl

/-! # Two-dimensional Weyl inversion along three short directions -/
noncomputable section
namespace E773.GM
open Filter Finset

/-- Absorb the progression step into the denominator and rescale the error
from the line length `L` to `N = L * R^B`. -/
private theorem line_major [Scale] {B k : ℕ} {L m q : ℕ → ℕ} {z : ℕ → ℤ} {K x : H}
    (hL : nH = vn L * rH^B) (hm : Mild (vn m)) (hm0 : vn m ≠ 0)
    (hq : Mild (vn q)) (hq0 : vn q ≠ 0) (hK : Mild K)
    (h : |vn q * (vn m^k * x) - vz z| * vn L^k ≤ K) : Major (k*B) k x := by
  let p (i : ℕ) : ℤ := ((m i ^ k : ℕ) : ℤ)
  have hp : vz p = vn m ^ k := by unfold p; rw [vz_nat, vn_pow]
  refine Major.of_mul (p := p) ?_ (by rw [hp]; exact hm.pow _)
    (by rw [hp]; exact pow_ne_zero _ hm0)
  refine ⟨fun i => q i, z, by rwa [vz_nat], by rwa [vz_nat], K, hK, ?_⟩
  rw [vz_nat, hp, abs_mul, abs_of_pos (pow_pos nH_pos _), abs_of_pos (pow_pos rH_pos _),
    hL, mul_pow, Nat.mul_comm k B, pow_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg (pow_nonneg rH_pos.le _) _)

private theorem coord_sle [Scale] {p : ℕ → ℤ} (hp : ∀ᶠ i in U, p i ∈ bs (20*N i)) :
    vz p ≪ₛ nH := by
  refine ⟨20, mild_num 20, ?_⟩
  rw [abs_of_pos nH_pos]
  to_ev
  filter_upwards [hp] with i hi
  exact_mod_cast mem_bs_abs.mp hi

/-- The shifted line starts at parameter zero, so the linear frequency of
its phase is the derivative at the base point, multiplied by the step. -/
private theorem direction_major [Scale] (hs : ShiftTest) {B : ℕ} (hB : 10 ≤ B) (hB' : B ≤ 5000)
    {P : ℕ → Quad} (hP : Strong (B-10) P) (v : ZZ) (hv : v ∈ box 1) :
    Major (2*B) 2 (val fun i => (P i).lead v) ∧ ∃ a : ℕ → ZZ,
      vz (fun i => (a i).1) ≪ₛ nH ∧ vz (fun i => (a i).2) ≪ₛ nH ∧
      Major (2*B) 1 (val fun i => (P i).deriv (a i) v) := by
  obtain ⟨a, m, L, hm, he, c, hc, hlarge⟩ := hs B hB hB' P hP v hv
  obtain ⟨f, rfl⟩ : ∃ f, val f = c := Quot.exists_rep _
  rw [abs_of_nonneg (vn_nonneg _), abs_of_nonneg (vc_nonneg _)] at hlarge
  let K (i : ℕ) := max (f i) 2
  have hK : Mild (val K ^ 32) := (hc.max (mild_const 2)).pow _
  have hinv : ∀ᶠ i in U, ∃ (q : ℕ) (z w : ℤ), 0 < q ∧ (q:ℝ) ≤ K i ^ 32 ∧
      |(q:ℝ) * ((m i:ℝ)^2 * (P i).lead v) - z| * (L i:ℝ)^2 ≤ K i ^ 32 ∧
      |(q:ℝ) * ((m i:ℝ) * (P i).deriv (a i) v) - w| * L i ≤ K i ^ 32 := by
    filter_upwards [he, N_pos, vle.mp hlarge] with i hi hn hb
    have hL : 0 < L i := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [← hi.2.1, h0, mul_zero] at hn
      exact lt_irrefl _ hn
    have hbig : (L i:ℝ) ≤ K i * ‖lineSum (L i) (m i) (P i) (a i) v‖ :=
      hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    obtain ⟨q, hq, hu, z, w, hz, hw⟩ := Weyl.quadratic_inverse
      (α := (m i:ℝ)^2 * (P i).lead v) (β := (m i:ℝ) * (P i).deriv (a i) v)
      (γ := 0) (h := 0) (show 2 ≤ K i from le_max_right _ _) hL
      (by simpa only [lineSum, Quad.line, zero_add, add_zero] using hbig)
    exact ⟨q, z, w, hq, hu, hz, by simpa only [Int.cast_zero, mul_zero, add_zero] using hw⟩
  obtain ⟨q, hq⟩ := ev_ex.mp hinv
  obtain ⟨z, hz⟩ := ev_ex.mp hq
  obtain ⟨w, hw⟩ := ev_ex.mp hz
  have hqM : Mild (vn q) := hK.mono (vn_nonneg _) (vle.mpr <| hw.mono fun _ h => h.2.1)
  have hq0 : 0 < vn q := vlt.mpr <| hw.mono fun _ h => Nat.cast_pos.mpr h.1
  have hm0 : 0 < vn m := vlt.mpr <| he.mono fun _ h => Nat.cast_pos.mpr h.1
  have hN : nH = vn L * rH^B := by
    to_ev
    filter_upwards [he] with i hi
    rw [← hi.2.1, Nat.cast_mul, Nat.cast_pow, mul_comm]
  refine ⟨?_, a, coord_sle (he.mono fun _ hi => (mem_box.mp hi.2.2).1),
    coord_sle (he.mono fun _ hi => (mem_box.mp hi.2.2).2), ?_⟩
  · exact line_major (z := z) hN hm hm0.ne' hqM hq0.ne' hK (vle.mpr <| hw.mono fun _ h => h.2.2.1)
  · refine Major.mono (b := 1*B) ?_ (by omega)
    refine line_major (z := w) hN hm hm0.ne' hqM hq0.ne' hK ?_
    rw [pow_one, pow_one]
    exact vle.mpr <| hw.mono fun _ h => h.2.2.2

/-- Recover the mixed coefficient from the diagonal, then remove the two
(possibly different) base points from the axial derivatives. -/
theorem weyl2 [Scale] (hs : ShiftTest) : Weyl2 := by
  intro B hB hB' P hP
  obtain ⟨hA, a, ha₁, ha₂, hX⟩ := direction_major hs hB hB' hP (1,0) (by simp [mem_box, mem_bs_abs])
  obtain ⟨hD, b, hb₁, hb₂, hY⟩ := direction_major hs hB hB' hP (0,1) (by simp [mem_box, mem_bs_abs])
  obtain ⟨hSum, _⟩ := direction_major hs hB hB' hP (1,1) (by simp [mem_box, mem_bs_abs])
  simp [Quad.lead] at hA hD hSum
  have hC : Major (2*B) 2 (val fun i => (P i).C) := by
    convert hSum.sub (hA.add hD) using 1
    to_ev
    filter_upwards with i
    ring
  refine ⟨hA, hD, hC, ?_, ?_⟩
  · convert hX.sub ((hA.two_mul.coord ha₁).add (hC.coord ha₂)) using 1
    to_ev
    filter_upwards with i
    simp [Quad.deriv]
    ring
  · convert hY.sub ((hD.two_mul.coord hb₂).add (hC.coord hb₁)) using 1
    to_ev
    filter_upwards with i
    simp [Quad.deriv]
    ring

end E773.GM
