import FormalConjecturesUtil

/-!
# Homogeneity of rectangular Weyl approximations

`d` counts lattice factors (including the last, undifferentiated side); `j` is
physical homogeneity in the height `N`. They need not agree. `V` is the product
of the selected side widths *on the mesh*, not the volume of the full box.
All approximations are in turns with unrestricted integer numerators.
-/

namespace Erdos773.Weyl

open Finset Filter
open scoped BigOperators

/-- Unreduced physical major arc. In particular `x` need not be in `[0,1)`. -/
def Major (N : ℝ) (j : ℕ) (s x : ℝ) : Prop :=
  ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ N^s ∧ |x - (p : ℝ)/q| ≤ N^(-(j : ℝ) + s)

/-- The multiplicative-error endpoint of the finite rectangular inverse. -/
def BoxApprox (Q V y : ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ ∃ p : ℤ, |(q : ℝ)*y - p| * V ≤ Q

theorem Major.mono {N s t x : ℝ} {j : ℕ} (h : Major N j s x) (hN : 1 ≤ N) (hst : s ≤ t) :
    Major N j t x := by
  obtain ⟨p, q, hq, hd, he⟩ := h
  exact ⟨p, q, hq, hd.trans (Real.rpow_le_rpow_of_exponent_le hN hst),
    he.trans (Real.rpow_le_rpow_of_exponent_le hN (add_le_add_right hst _))⟩

theorem BoxApprox.mono {Q Q' V y : ℝ} (h : BoxApprox Q V y) (hQ : Q ≤ Q') :
    BoxApprox Q' V y := by
  obtain ⟨q, hq, hd, p, he⟩ := h
  exact ⟨q, hq, hd.trans hQ, p, he.trans hQ⟩

/-- Change of orientation of a signed top jet. -/
theorem BoxApprox.neg {Q V y : ℝ} (h : BoxApprox Q V y) : BoxApprox Q V (-y) := by
  obtain ⟨q, hq, hd, p, he⟩ := h
  refine ⟨q, hq, hd, -p, ?_⟩
  rwa [Int.cast_neg, mul_neg, neg_sub_neg, abs_sub_comm]

/-- Adapter for an inverse whose denominator comparison is in `ℕ`. -/
theorem BoxApprox.of_nat {Q : ℕ} {V y : ℝ}
    (h : ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ p : ℤ, |(q : ℝ)*y - p| * V ≤ Q) :
    BoxApprox Q V y := by
  obtain ⟨q, hq, hd, p, he⟩ := h
  exact ⟨q, hq, by exact_mod_cast hd, p, he⟩

/-- Exact sign and denominator accounting before any inequalities.
The numerator is `p` or `-p`, the denominator is `q * c.natAbs * m^d`. -/
theorem signed_mesh_residual (x : ℝ) (p c : ℤ) {q m : ℕ} (d : ℕ)
    (hc : c ≠ 0) (hq : 0 < q) (hm : 0 < m) :
    let b := q * c.natAbs * m^d
    ∃ a : ℤ, |x - (a : ℝ)/b| * (b : ℝ) = |(q : ℝ)*((c : ℝ)*x*(m : ℝ)^d) - p| := by
  let b := q * c.natAbs * m^d
  have habs : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hb : 0 < (b : ℝ) := by dsimp [b]; positivity
  have he (a : ℤ) : |x - (a : ℝ)/b| * (b : ℝ) = |(b : ℝ)*x - a| := by
    rw [← abs_of_pos hb, ← abs_mul, abs_of_pos hb, sub_mul, div_mul_cancel₀ _ hb.ne', mul_comm]
  have hb' : (b : ℝ) = (q : ℝ) * |(c : ℝ)| * (m : ℝ)^d := by
    simp only [b, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs]
  change ∃ a : ℤ, |x - (a : ℝ)/b| * (b : ℝ) = _
  by_cases hc' : (0 : ℝ) ≤ c
  · refine ⟨p, ?_⟩
    rw [he, hb', abs_of_nonneg hc']; congr 1; ring
  · refine ⟨-p, ?_⟩
    rw [he, hb', abs_of_nonpos (le_of_not_ge hc'), Int.cast_neg, ← abs_neg (_ - (p : ℝ))]
    congr 1; ring

/-- Lift a finite mesh approximation to a physical approximation. A lower bound
`H ≤ F*m^d*V` suffices: there is no `m^d` in the physical error budget `F*Q`. -/
theorem lift_boxApprox {H F V Q x : ℝ} {c : ℤ} {m d : ℕ}
    (hc : c ≠ 0) (hm : 0 < m) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hscale : H ≤ F*(m : ℝ)^d*V) (h : BoxApprox Q V ((c : ℝ)*x*(m : ℝ)^d)) :
    ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ Q*|(c : ℝ)| * (m : ℝ)^d ∧
      |x - (a : ℝ)/b| * H ≤ F*Q := by
  obtain ⟨q, hq, hqQ, p, hp⟩ := h
  let b := q * c.natAbs * m^d
  have habs : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hqabs : 1 ≤ q * c.natAbs := Nat.mul_pos hq habs
  have hb : 0 < b := Nat.mul_pos hqabs (pow_pos hm _)
  have hb' : (b : ℝ) = (q : ℝ) * |(c : ℝ)| * (m : ℝ)^d := by
    simp only [b, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs]
  have hmb : (m : ℝ)^d ≤ (b : ℝ) := by
    change (m : ℝ)^d ≤ ((q * c.natAbs * m^d : ℕ) : ℝ)
    exact_mod_cast Nat.le_mul_of_pos_left (m^d) hqabs
  obtain ⟨a, ha⟩ := signed_mesh_residual x p c d hc hq hm
  refine ⟨a, b, hb, ?_, ?_⟩
  · rw [hb']; gcongr
  · calc
      _ ≤ |x - (a : ℝ)/b| * (F*(m : ℝ)^d*V) :=
        mul_le_mul_of_nonneg_left hscale (abs_nonneg _)
      _ = F * (|x - (a : ℝ)/b| * (m : ℝ)^d * V) := by ring
      _ ≤ F * (|x - (a : ℝ)/b| * (b : ℝ) * V) := by gcongr
      _ = F * (|(q : ℝ)*((c : ℝ)*x*(m : ℝ)^d) - p| * V) := by rw [show
        |x - (a : ℝ)/b| * (b : ℝ) = _ from ha]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hF

/-- The finite interface: independent denominator and error budgets. -/
theorem major_of_boxApprox {N F V Q s x : ℝ} {j d m : ℕ} {c : ℤ}
    (hN : 0 < N) (hc : c ≠ 0) (hm : 0 < m) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hscale : N^j ≤ F*(m : ℝ)^d*V) (hden : Q*|(c : ℝ)| * (m : ℝ)^d ≤ N^s)
    (herr : F*Q ≤ N^s) (h : BoxApprox Q V ((c : ℝ)*x*(m : ℝ)^d)) : Major N j s x := by
  obtain ⟨a, b, hb, hd, he⟩ := lift_boxApprox hc hm hF hV hscale h
  refine ⟨a, b, hb, hd.trans hden, ?_⟩
  rw [show -(j : ℝ) + s = s - j by ring, Real.rpow_sub hN, Real.rpow_natCast]
  exact (le_div_iff₀ (pow_pos hN _)).2 (he.trans herr)

/-- A negatively oriented *integer* mesh is also allowed. All width and denominator
budget bounds use its magnitude; only the numerator might change sign. -/
theorem major_of_boxApprox_intMesh {N F V Q s x : ℝ} {j d : ℕ} {m c : ℤ}
    (hN : 0 < N) (hc : c ≠ 0) (hm : m ≠ 0) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hscale : N^j ≤ F*|(m : ℝ)|^d*V) (hden : Q*|(c : ℝ)| * |(m : ℝ)|^d ≤ N^s)
    (herr : F*Q ≤ N^s) (h : BoxApprox Q V ((c : ℝ)*x*(m : ℝ)^d)) : Major N j s x := by
  apply major_of_boxApprox (m := m.natAbs) hN hc (Int.natAbs_pos.mpr hm) hF hV
    (by simpa only [Nat.cast_natAbs, Int.cast_abs] using hscale)
    (by simpa only [Nat.cast_natAbs, Int.cast_abs] using hden) herr
  rw [Nat.cast_natAbs, Int.cast_abs, ← abs_pow]
  rcases le_total 0 ((m : ℝ)^d) with hn | hn
  · rwa [abs_of_nonneg hn]
  · rw [abs_of_nonpos hn, mul_neg]; exact h.neg

/-- With no mention of any large-sum test: every admissible denominator and every
integer numerator violate the scaled residual cap for a minor coefficient. -/
theorem lt_residual_of_not_major {N F V Q s x : ℝ} {j d m q : ℕ} {c : ℤ}
    (hN : 0 < N) (hc : c ≠ 0) (hm : 0 < m) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hscale : N^j ≤ F*(m : ℝ)^d*V) (hden : Q*|(c : ℝ)| * (m : ℝ)^d ≤ N^s)
    (herr : F*Q ≤ N^s) (hminor : ¬Major N j s x) (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q) (p : ℤ) :
    Q < |(q : ℝ)*((c : ℝ)*x*(m : ℝ)^d) - p| * V :=
  lt_of_not_ge fun h ↦ hminor (major_of_boxApprox hN hc hm hF hV hscale hden herr ⟨q,hq,hqQ,p,h⟩)

/-- Product form for mesh cell widths: the axes may repeat, and all factors may
have different losses. No lower bound involving unselected axes is used. -/
theorem mesh_volume {d : ℕ} {m H : ℝ} {S C W : Fin d → ℝ}
    (hH : H ≤ ∏ i, S i) (hS : ∀ i, 0 ≤ S i) (hside : ∀ i, S i ≤ C i*m*W i) :
    H ≤ (∏ i, C i) * m^d * ∏ i, W i := by
  refine hH.trans ((prod_le_prod (fun i _ => hS i) (fun i _ => hside i)).trans_eq ?_)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- Integer exponent accounting, e.g. `a=1000`, `e=![1,1,999,999]`, `j=2`.
Use the *enclosing* selected widths in `W`, after reindexing the residue cell. -/
theorem mesh_volume_pow {M m : ℝ} {d a j : ℕ} (e : Fin d → ℕ) {C W : Fin d → ℝ}
    (hM : 1 ≤ M) (he : a*j ≤ ∑ i, e i) (hside : ∀ i, M^(e i) ≤ C i*m*W i) :
    (M^a)^j ≤ (∏ i, C i) * m^d * ∏ i, W i := by
  apply mesh_volume (S := fun i ↦ M^(e i)) _ (fun i ↦ pow_nonneg (zero_le_one.trans hM) _) hside
  rw [← pow_mul, prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hM he

/-- Terminal side times the shift-side product, in the usual inverse output order. -/
theorem mesh_volume_tail_pow {M m T D : ℝ} {k a j b : ℕ} (e : Fin k → ℕ) {C W : Fin k → ℝ}
    (hM : 1 ≤ M) (he : a*j ≤ b + ∑ i, e i) (hT : M^b ≤ D*m*T)
    (hside : ∀ i, M^(e i) ≤ C i*m*W i) :
    (M^a)^j ≤ (D * ∏ i, C i) * m^(k+1) * (T * ∏ i, W i) := by
  have h := mesh_volume_pow (m := m) (a := a) (j := j) (Fin.cons b e)
    (C := Fin.cons D C) (W := Fin.cons T W) hM (by simpa [Fin.sum_univ_succ] using he)
    (by intro i; exact Fin.cases hT (fun r ↦ hside r) i)
  simpa [Fin.prod_univ_succ] using h

/-- Same product accounting directly in real powers of a variable physical height. -/
theorem mesh_volume_rpow {N m : ℝ} {d j : ℕ} (e : Fin d → ℝ) {C W : Fin d → ℝ}
    (hN : 1 ≤ N) (he : (j : ℝ) ≤ ∑ i, e i) (hside : ∀ i, N^(e i) ≤ C i*m*W i) :
    N^j ≤ (∏ i, C i) * m^d * ∏ i, W i := by
  apply mesh_volume (S := fun i ↦ N^(e i)) _ (fun _ ↦ Real.rpow_nonneg (zero_le_one.trans hN) _) hside
  rw [← Real.rpow_sum_of_pos (zero_lt_one.trans_le hN), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hN he

/-- Finite contrapositive for an arbitrary large-sum threshold `T`. -/
theorem minor_lt_of_boxInverse {N F V Q s x γ T : ℝ} {j d m : ℕ} {c : ℤ}
    (hN : 0 < N) (hc : c ≠ 0) (hm : 0 < m) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hscale : N^j ≤ F*(m : ℝ)^d*V) (hden : Q*|(c : ℝ)| * (m : ℝ)^d ≤ N^s)
    (herr : F*Q ≤ N^s) (hinv : T ≤ γ → BoxApprox Q V ((c : ℝ)*x*(m : ℝ)^d))
    (hminor : ¬Major N j s x) : γ < T :=
  lt_of_not_ge fun h ↦ hminor (major_of_boxApprox hN hc hm hF hV hscale hden herr (hinv h))

/-- `(K^a)^b` with a natural denominator cap feeds the power-budget API at exponent `a*b`. -/
theorem BoxApprox.of_pow_pow {K a b : ℕ} {V y : ℝ}
    (h : ∃ q : ℕ, 1 ≤ q ∧ q ≤ (K^a)^b ∧ ∃ p : ℤ, |(q : ℝ)*y - p| * V ≤ ((K : ℝ)^a)^b) :
    BoxApprox ((K : ℝ)^(a*b)) V y := by
  obtain ⟨q, hq, hd, p, he⟩ := h
  refine ⟨q, hq, ?_, p, ?_⟩
  · rw [pow_mul]; exact_mod_cast hd
  · rwa [pow_mul]

/- Uniform cutoff budgets. -/

/-- A natural cutoff above the reciprocal of the desired large-sum threshold.
It will only be used once `N` is large. -/
noncomputable def weylCutoff (N ν : ℝ) : ℕ := ⌈N^ν⌉₊

/-- Scalar certificate uniform in the box, phase, mesh, and signed test coefficient.
`A` is the inverse's width exponent, `B` its approximation exponent, `ρ` the mesh
exponent, `w` the smallest physical side exponent, `t` an exponent covering both
`m^d` and any loss in the physical monomial scale. -/
structure WeylFit (N ν : ℝ) (K A B : ℕ) (ρ w t s C : ℝ) : Prop where
  one_le : 1 ≤ N
  const_pos : 0 < C
  large : 512 ≤ K
  detect : 1/(K : ℝ) ≤ N^(-ν)
  width_cap : C*(K : ℝ)^A*N^ρ ≤ N^w
  major_cap : C*(K : ℝ)^B*N^t ≤ N^s

/-- Absorb both rounding and a fixed multiplicative loss in the strict exponent gap.
This holds along an arbitrary filter; no monotonicity of the varying height is needed. -/
theorem eventually_weylCutoff_budget {α : Type*} {l : Filter α} {N : α → ℝ}
    (hN : Tendsto N l atTop) (p : ℕ) {C ν u s : ℝ} (hC : 0 ≤ C) (hν : 0 < ν)
    (hgap : ν*(p : ℝ) + u < s) :
    ∀ᶠ k in l, C*(weylCutoff (N k) ν : ℝ)^p*(N k)^u ≤ (N k)^s := by
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr hgap)).comp hN).eventually_ge_atTop (C*(2 : ℝ)^p)
  filter_upwards [hN.eventually_ge_atTop 1, ht] with k hk hsize
  have hn : 0 < N k := zero_lt_one.trans_le hk
  have h1 := Real.one_le_rpow hk hν.le
  have hceil : (weylCutoff (N k) ν : ℝ) ≤ 2*(N k)^ν :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hn.le ν)).le.trans (by linarith only [h1])
  calc
    _ ≤ C*(2*(N k)^ν)^p*(N k)^u := by gcongr
    _ = (C*2^p)*(N k)^(ν*(p : ℝ) + u) := by
      rw [mul_pow, Real.rpow_add hn, Real.rpow_mul_natCast hn.le]; ring
    _ ≤ (N k)^(s-(ν*(p : ℝ)+u)) * (N k)^(ν*(p : ℝ)+u) :=
      mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [← Real.rpow_add hn, sub_add_cancel]

theorem eventually_weylFit_real {α : Type*} {l : Filter α} {N : α → ℝ}
    (hN : Tendsto N l atTop) {A B : ℕ} {ν ρ w t s C : ℝ} (hC : 0 < C) (hν : 0 < ν)
    (hwidth : ν*(A : ℝ)+ρ < w) (hmajor : ν*(B : ℝ)+t < s) :
    ∀ᶠ k in l, WeylFit (N k) ν (weylCutoff (N k) ν) A B ρ w t s C := by
  have hbig := ((tendsto_rpow_atTop hν).comp hN).eventually_ge_atTop (512 : ℝ)
  filter_upwards [hN.eventually_ge_atTop 1, hbig,
    eventually_weylCutoff_budget hN A hC.le hν hwidth,
    eventually_weylCutoff_budget hN B hC.le hν hmajor] with k hn hsize hW hQ
  have hpos : 0 < N k := zero_lt_one.trans_le hn
  have hceil : (N k)^ν ≤ (weylCutoff (N k) ν : ℝ) := Nat.le_ceil _
  refine ⟨hn, hC, ?_, ?_, hW, hQ⟩
  · exact_mod_cast (show (512 : ℝ) ≤ _ from hsize.trans hceil)
  · rw [Real.rpow_neg hpos.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos _) hceil

/-- Directly usable with a variable natural height `N k → ∞`. -/
theorem eventually_weylFit {α : Type*} {l : Filter α} {N : α → ℕ}
    (hN : Tendsto N l atTop) {A B : ℕ} {ν ρ w t s C : ℝ} (hC : 0 < C) (hν : 0 < ν)
    (hwidth : ν*(A : ℝ)+ρ < w) (hmajor : ν*(B : ℝ)+t < s) :
    ∀ᶠ k in l, WeylFit (N k) ν (weylCutoff (N k) ν) A B ρ w t s C :=
  eventually_weylFit_real (tendsto_natCast_atTop_atTop.comp hN) hC hν hwidth hmajor

/-- Switch from `M` to the physical height `M^a`, *keeping the same natural `K`*.
Thus a cutoff at `M^ν` detects normalized density `(M^a)^(-ν/a)`. -/
theorem WeylFit.powHeight {M ν ρ w t s C : ℝ} {a K A B : ℕ}
    (h : WeylFit M ν K A B ((a : ℝ)*ρ) ((a : ℝ)*w) ((a : ℝ)*t) ((a : ℝ)*s) C)
    (ha : 0 < a) : WeylFit (M^a) (ν/(a : ℝ)) K A B ρ w t s C := by
  have hm := zero_le_one.trans h.one_le
  have ha' : (a : ℝ) ≠ 0 := by positivity
  refine ⟨one_le_pow₀ h.one_le, h.const_pos, h.large, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast_mul hm, show (a : ℝ)* -(ν/(a : ℝ)) = -ν by field_simp]
    exact h.detect
  · simpa only [Real.rpow_natCast_mul hm] using h.width_cap
  · simpa only [Real.rpow_natCast_mul hm] using h.major_cap

/-- A uniform explicit gain whenever both inverse exponents are ≤ 10000. -/
noncomputable def weylGain (ρ w t s : ℝ) : ℝ := min (w-ρ) (s-t) / 20000

theorem weylGain_pos {ρ w t s : ℝ} (hw : ρ < w) (hs : t < s) : 0 < weylGain ρ w t s :=
  div_pos (lt_min (sub_pos.mpr hw) (sub_pos.mpr hs)) (by norm_num)

theorem weylGain_room {ρ w t s : ℝ} (hw : ρ < w) (hs : t < s) {p : ℕ} (hp : p ≤ 10000) :
    weylGain ρ w t s * (p : ℝ) + ρ < w ∧ weylGain ρ w t s * (p : ℝ) + t < s := by
  have hmin : 0 < min (w-ρ) (s-t) := lt_min (sub_pos.mpr hw) (sub_pos.mpr hs)
  have hle : weylGain ρ w t s * (p : ℝ) ≤ min (w-ρ) (s-t)/2 := calc
    _ ≤ weylGain ρ w t s * 10000 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (weylGain_pos hw hs).le
    _ = _ := by unfold weylGain; ring
  have hlt := hle.trans_lt (half_lt_self hmin)
  constructor
  · linarith only [hlt.trans_le (min_le_left _ _)]
  · linarith only [hlt.trans_le (min_le_right _ _)]

/-- For widths and inverse loss any powers up to `K^10000`; specialize `B=2560`
for `(K^10)^256` via `BoxApprox.of_pow_pow`. All following phase data may vary with `k`. -/
theorem eventually_weylFit_small {α : Type*} {l : Filter α} {N : α → ℕ}
    (hN : Tendsto N l atTop) {A B : ℕ} {ρ w t s C : ℝ} (hC : 0 < C)
    (hw : ρ < w) (hs : t < s) (hA : A ≤ 10000) (hB : B ≤ 10000) :
    let ν := weylGain ρ w t s
    ∀ᶠ k in l, WeylFit (N k) ν (weylCutoff (N k) ν) A B ρ w t s C :=
  eventually_weylFit hN hC (weylGain_pos hw hs) (weylGain_room hw hs hA).1
    (weylGain_room hw hs hB).2

/-- For the canonical height `N=M^1000`, choose the cutoff directly at `M^ν`,
where `ν = min 1 (1000*s) / 20000`. The output is expressed in physical `N`.
Only the finite short-side lower bound (at scale `M`) and monomial volume remain. -/
theorem eventually_topFit {α : Type*} {l : Filter α} {M : α → ℕ} (hM : Tendsto M l atTop)
    {s C : ℝ} (hC : 0 < C) (hs : 0 < s) :
    let ν := min 1 (1000*s) / 20000
    ∀ᶠ k in l, WeylFit ((M k : ℝ)^1000) (ν/1000) (weylCutoff (M k) ν)
      10000 2560 0 (1/1000) 0 s C := by
  have h := eventually_weylFit_small hM (ρ := 0) (w := 1) (t := 0) (s := 1000*s) hC
    zero_lt_one (by positivity) (le_refl 10000) (by decide : 2560 ≤ 10000)
  filter_upwards [h] with k hk
  apply WeylFit.powHeight (a := 1000) _ (by decide)
  simpa only [weylGain, sub_zero, Nat.cast_ofNat, mul_zero, show (1000 : ℝ)*(1/1000) = 1 by norm_num] using hk

section Apply

variable {N ν ρ w t s C : ℝ} {K A B : ℕ}

/-- Convert a polynomial lower bound on a selected mesh side to the precise width
needed by a finite inverse. Works for real widths as well as cast integer widths. -/
theorem WeylFit.wide (fit : WeylFit N ν K A B ρ w t s C) {m : ℕ} {W : ℝ}
    (hm : 0 < m) (hmesh : (m : ℝ) ≤ N^ρ) (hside : N^w ≤ C*(m : ℝ)*W) :
    (K : ℝ)^A ≤ W := by
  apply le_of_mul_le_mul_left _ (mul_pos fit.const_pos (Nat.cast_pos.mpr hm))
  calc C*(m : ℝ)*(K : ℝ)^A = C*(K : ℝ)^A*m := by ring
       _ ≤ C*(K : ℝ)^A*N^ρ :=
         mul_le_mul_of_nonneg_left hmesh (mul_nonneg fit.const_pos.le (by positivity))
       _ ≤ _ := fit.width_cap.trans hside

/-- The entire arithmetic part at one scale, with *variable* (possibly growing)
volume loss `F` and either sign of the bounded integer coefficient. -/
theorem WeylFit.major (fit : WeylFit N ν K A B ρ w t s C) {x F V : ℝ} {c : ℤ} {m d j : ℕ}
    (hc : c ≠ 0) (hfactor : |(c : ℝ)| ≤ C) (hm : 0 < m) (hmesh : (m : ℝ) ≤ N^ρ)
    (hdeg : ρ*(d : ℝ) ≤ t) (hF : 0 ≤ F) (hFC : F ≤ C*N^t) (hV : 0 ≤ V)
    (hscale : N^j ≤ F*(m : ℝ)^d*V) (h : BoxApprox ((K : ℝ)^B) V ((c : ℝ)*x*(m : ℝ)^d)) :
    Major N j s x := by
  have hN := zero_lt_one.trans_le fit.one_le
  have hmd : (m : ℝ)^d ≤ N^t := calc
    _ ≤ (N^ρ)^d := pow_le_pow_left₀ (Nat.cast_nonneg _) hmesh _
    _ = N^(ρ*(d : ℝ)) := (Real.rpow_mul_natCast hN.le ..).symm
    _ ≤ N^t := Real.rpow_le_rpow_of_exponent_le fit.one_le hdeg
  apply major_of_boxApprox hN hc hm hF hV hscale _ _ h
  · calc _ ≤ (K : ℝ)^B*C*N^t := mul_le_mul
               (mul_le_mul_of_nonneg_left hfactor (by positivity)) hmd
               (by positivity) (mul_nonneg (by positivity) fit.const_pos.le)
         _ = C*(K : ℝ)^B*N^t := by ring
         _ ≤ _ := fit.major_cap
  · exact (mul_le_mul_of_nonneg_right hFC (pow_nonneg (Nat.cast_nonneg K) _)).trans
      ((le_of_eq (by ring : C*N^t*(K : ℝ)^B = C*(K : ℝ)^B*N^t)).trans fit.major_cap)

variable {ι : Type*} {W : ι → ℝ} {γ x F V : ℝ} {c : ℤ} {m d j : ℕ}

/-- Plug in the arbitrary-phase rectangular inverse, for the *one chosen* `K`.
This interface separates its wide-side list `W` from its scaled monomial `V`. -/
theorem WeylFit.major_of_large (fit : WeylFit N ν K A B ρ w t s C)
    (hc : c ≠ 0) (hfactor : |(c : ℝ)| ≤ C) (hm : 0 < m) (hmesh : (m : ℝ) ≤ N^ρ)
    (hdeg : ρ*(d : ℝ) ≤ t) (hF : 0 ≤ F) (hFC : F ≤ C*N^t) (hV : 0 ≤ V)
    (hscale : N^j ≤ F*(m : ℝ)^d*V) (hside : ∀ i, N^w ≤ C*(m : ℝ)*W i)
    (hinv : 512 ≤ K → (∀ i, (K : ℝ)^A ≤ W i) → 1/(K : ℝ) ≤ γ →
      BoxApprox ((K : ℝ)^B) V ((c : ℝ)*x*(m : ℝ)^d)) (hlarge : N^(-ν) ≤ γ) : Major N j s x :=
  fit.major hc hfactor hm hmesh hdeg hF hFC hV hscale
    (hinv fit.large (fun i ↦ fit.wide hm hmesh (hside i)) (fit.detect.trans hlarge))

/-- Eliminate a minor mesh coefficient, uniformly in all the remaining coefficients. -/
theorem WeylFit.minor_lt (fit : WeylFit N ν K A B ρ w t s C)
    (hc : c ≠ 0) (hfactor : |(c : ℝ)| ≤ C) (hm : 0 < m) (hmesh : (m : ℝ) ≤ N^ρ)
    (hdeg : ρ*(d : ℝ) ≤ t) (hF : 0 ≤ F) (hFC : F ≤ C*N^t) (hV : 0 ≤ V)
    (hscale : N^j ≤ F*(m : ℝ)^d*V) (hside : ∀ i, N^w ≤ C*(m : ℝ)*W i)
    (hinv : 512 ≤ K → (∀ i, (K : ℝ)^A ≤ W i) → 1/(K : ℝ) ≤ γ →
      BoxApprox ((K : ℝ)^B) V ((c : ℝ)*x*(m : ℝ)^d)) (hminor : ¬Major N j s x) : γ < N^(-ν) :=
  lt_of_not_ge fun h ↦ hminor (fit.major_of_large hc hfactor hm hmesh hdeg hF hFC hV hscale hside hinv h)

/-- Unmeshed top inverse: only short-side and monomial width bounds, a fixed bound
on the factorial, and the finite analytic inverse. No auxiliary scale hypotheses. -/
theorem WeylFit.top_inverse (fit : WeylFit N ν K A B 0 w 0 s C)
    (hc : c ≠ 0) (hfactor : |(c : ℝ)| ≤ C) (hV : 0 ≤ V) (hscale : N^j ≤ C*V)
    (hside : ∀ i, N^w ≤ C*W i) (hinv : 512 ≤ K → (∀ i, (K : ℝ)^A ≤ W i) → 1/(K : ℝ) ≤ γ →
      BoxApprox ((K : ℝ)^B) V ((c : ℝ)*x)) (hlarge : N^(-ν) ≤ γ) : Major N j s x := by
  apply fit.major_of_large (m := 1) (d := 0) hc hfactor (by decide) (by simp) (by simp)
    fit.const_pos.le (by simp) hV (by simpa using hscale) (by simpa using hside) _ hlarge
  simpa using hinv

end Apply

/-- Undo a polynomial loss in density, for instance the cubic loss when removing
a short weight. `γ` is the normalized rectangular density, `δ` the original one. -/
theorem minor_of_power_loss {N ν η σ γ δ : ℝ} {p : ℕ} (hN : 1 ≤ N)
    (hroom : η + σ*(p : ℝ) ≤ ν) (hloss : δ^p ≤ N^η*γ) (hminor : γ < N^(-ν)) :
    δ < N^(-σ) := by
  have hn := zero_lt_one.trans_le hN
  apply lt_of_not_ge; intro h
  have hlo : N^((-σ)*(p : ℝ)) ≤ δ^p := by
    rw [Real.rpow_mul_natCast hn.le]; exact pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) h _
  have hlt : N^η*γ < N^(η + -ν) := by
    rw [Real.rpow_add hn]; exact mul_lt_mul_of_pos_left hminor (Real.rpow_pos_of_pos hn _)
  exact (not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hroom] :
    η + -ν ≤ (-σ)*(p : ℝ)))) ((hlo.trans hloss).trans_lt hlt)

end Erdos773.Weyl
