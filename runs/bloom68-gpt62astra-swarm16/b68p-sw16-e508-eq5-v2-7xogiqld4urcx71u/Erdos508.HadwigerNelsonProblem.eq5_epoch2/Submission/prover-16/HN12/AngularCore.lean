import Mathlib
import Submission.HN11.TraceFinish

/-! # Finite unitary estimate for radial positive definite kernels

An elementary block-unitary bound: vanishing averaged coefficients of all increasing
odd alternating words of length at least three forces vanishing of the common singleton
average. No sequential compactness, spectral theorem, or operator-valued integration.
-/

noncomputable section
namespace HNAngular12
open scoped RealInnerProductSpace
open Polynomial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite rotation of a pair of Hilbert vectors with a unitary entry. -/
private def block (c s : ℝ) (U : E ≃ₗᵢ[ℝ] E) (v : E × E) : E × E :=
  (c • v.1 + s • U v.2, (-s) • U.symm v.1 + c • v.2)

private def energy (v : E × E) : ℝ := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

private lemma block_energy (c s : ℝ) (h : c^2 + s^2 = 1) (U : E ≃ₗᵢ[ℝ] E) (v : E × E) :
    energy (block c s U v) = energy v := by
  have hi : ⟪U.symm v.1, v.2⟫ = ⟪v.1, U v.2⟫ := by
    rw [← U.inner_map_map (U.symm v.1) v.2, U.apply_symm_apply]
  simp only [energy, block, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, U.norm_map, U.symm.norm_map, abs_neg, mul_pow, sq_abs, hi]
  nlinarith only [congrArg (· * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) h]

variable {I : Type*} (L : (I → ℝ) →ₗ[ℝ] ℝ) (U : ℂ → E ≃ₗᵢ[ℝ] E)
variable (hU : ∀ x y v, U (x+y) v = U x (U y v)) (h0 : ∀ v, U 0 v = v)
variable (v : E) (x : ℕ → I → ℂ)

/-- Alternating sum of phases on a list of indices, starting with a plus. -/
def alt (x : ℕ → I → ℂ) : List ℕ → I → ℂ
  | [], _ => 0
  | j :: l, t => x j t - alt x l t

private def vec (c s : ℝ) : ℕ → I → E × E
  | 0, _ => (0, v)
  | n+1, t => block c s (U (x n t)) (vec c s n t)

private def top (c s : ℝ) (n : ℕ) (l : List ℕ) : ℝ :=
  L (fun t => ⟪U (-alt x l t) (vec U v x c s n t).1, v⟫)
private def bot (c s : ℝ) (n : ℕ) (l : List ℕ) : ℝ :=
  L (fun t => ⟪U (alt x l t) (vec U v x c s n t).2, v⟫)
private def moment (l : List ℕ) : ℝ := L (fun t => ⟪U (alt x l t) v, v⟫)

include hU h0 in
private lemma symm_U (z : ℂ) (a : E) : (U z).symm a = U (-z) a := by
  apply (U z).injective
  rw [(U z).apply_symm_apply, ← hU, add_neg_cancel, h0]

include hU in
private lemma top_succ (c s : ℝ) (n : ℕ) (l : List ℕ) :
    top L U v x c s (n+1) l = c * top L U v x c s n l + s * bot L U v x c s n (n::l) := by
  let f := fun t => ⟪U (-alt x l t) (vec U v x c s n t).1, v⟫
  let g := fun t => ⟪U (alt x (n::l) t) (vec U v x c s n t).2, v⟫
  change L _ = c * L f + s * L g
  rw [← smul_eq_mul, ← smul_eq_mul, ← L.map_smul, ← L.map_smul, ← L.map_add]
  congr 1
  funext t
  simp only [vec, block, map_add, map_smul, inner_add_left, real_inner_smul_left, ← hU,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, g, alt, sub_eq_add_neg, add_comm (x n t)]

include hU h0 in
private lemma bot_succ (c s : ℝ) (n : ℕ) (l : List ℕ) :
    bot L U v x c s (n+1) l = -s * top L U v x c s n (n::l) + c * bot L U v x c s n l := by
  let f := fun t => ⟪U (-alt x (n::l) t) (vec U v x c s n t).1, v⟫
  let g := fun t => ⟪U (alt x l t) (vec U v x c s n t).2, v⟫
  change L _ = -s * L f + c * L g
  rw [← smul_eq_mul, ← smul_eq_mul, ← L.map_smul, ← L.map_smul, ← L.map_add]
  congr 1
  funext t
  simp only [vec, block, map_add, map_smul, inner_add_left, real_inner_smul_left,
    symm_U U hU h0, ← hU, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, g, alt, neg_sub]
  rw [sub_eq_add_neg]

private def Good (n : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· < ·) ∧ ∀ j ∈ l, n ≤ j

private lemma Good.down {l n} (h : Good (n+1) l) : Good n l :=
  ⟨h.1, fun j hj => (h.2 j hj).trans' (by omega)⟩
private lemma Good.cons {l n} (h : Good (n+1) l) : Good n (n::l) :=
  ⟨List.pairwise_cons.mpr ⟨fun j hj => h.2 j hj, h.1⟩, by
    intro j hj; rcases List.mem_cons.mp hj with rfl | hj
    · exact le_rfl
    · exact (h.2 j hj).trans' (by omega)⟩

variable (k : ℝ)
variable (hodd : ∀ l : List ℕ, l.Pairwise (· < ·) → l.length % 2 = 1 →
    moment L U v x l = if l.length = 1 then k else 0)

include hU h0 hodd in
private lemma transitions (c s : ℝ) (n : ℕ) : ∀ l : List ℕ, Good n l →
    (l.length % 2 = 0 → top L U v x c s n l =
      if l = [] then n * c^(n-1) * s * k else 0) ∧
    (l.length % 2 = 1 → bot L U v x c s n l =
      if l.length = 1 then c^n * k else 0) := by
  induction n with
  | zero =>
    intro l hl; constructor
    · intro _; simp [top, vec]; exact L.map_zero
    · intro h; simpa [bot, moment, vec] using hodd l hl.1 h
  | succ n ih =>
    intro l hl
    obtain ⟨tx,bx⟩ := ih l hl.down
    obtain ⟨ty,by'⟩ := ih (n::l) hl.cons
    constructor
    · intro e
      rw [top_succ L U hU, tx e, by' (by simp only [List.length_cons]; omega)]
      cases l with
      | nil => cases n <;> simp [pow_succ]; ring
      | cons j l => simp
    · intro e
      rw [bot_succ L U hU h0, ty (by simp only [List.length_cons]; omega), bx e]
      by_cases hl1 : l.length = 1 <;> simp [hl1, pow_succ]; ring

include h0 in
private lemma top_bound (c s : ℝ) (h : c^2 + s^2 = 1) (n : ℕ) (t : I) :
    |⟪U (-alt x [] t) (vec U v x c s n t).1, v⟫| ≤ ‖v‖^2 := by
  have e : energy (vec U v x c s n t) = ‖v‖^2 := by
    induction n with
    | zero => simp [vec, energy]
    | succ n ih => simpa only [vec, block_energy c s h] using ih
  have hle : ‖(vec U v x c s n t).1‖ ≤ ‖v‖ := by
    unfold energy at e
    nlinarith only [e, sq_nonneg ‖(vec U v x c s n t).2‖, norm_nonneg v,
      norm_nonneg (vec U v x c s n t).1]
  rw [alt, neg_zero, h0]
  exact (abs_real_inner_le_norm _ v).trans ((mul_le_mul_of_nonneg_right hle (norm_nonneg v)).trans
    (sq ‖v‖).symm.le)

/-- The coefficient of the linear (singleton) part of arbitrarily long block products is
unbounded on the circle of coefficients. The choice of parameters here is rational. -/
private lemma coeff_forces_zero (k C : ℝ)
    (hb : ∀ (n : ℕ) (c s : ℝ), c^2 + s^2 = 1 → |(n:ℝ) * c^(n-1) * s * k| ≤ C) : k = 0 := by
  by_contra hk
  have hkpos : 0 < |k| := abs_pos.mpr hk
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C / |k|)
  have hmC : 2 * C < (m:ℝ) * |k| := (div_lt_iff₀ hkpos).mp hm
  let D : ℝ := 4 * (m:ℝ)^2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let c := 1 - 2 / D
  let s := 4 * (m:ℝ) / D
  have hcircle : c^2 + s^2 = 1 := by
    dsimp [c, s]; field_simp; dsimp [D]; ring
  have hb' := hb (m^2+1) c s hcircle
  simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hb'
  have hz : -2 ≤ -(2/D) := by
    apply neg_le_neg; apply (div_le_iff₀ hD).mpr
    dsimp [D]; nlinarith only [sq_nonneg (m:ℝ)]
  have hpow := one_add_mul_le_pow hz (m^2)
  push_cast at hpow
  have hch : (1/2:ℝ) ≤ c^(m^2) := by
    apply le_trans _ hpow
    rw [mul_neg, ← mul_div_assoc, ← sub_eq_add_neg]
    suffices H : (m:ℝ)^2 * 2 / D ≤ 1/2 by linarith
    apply (div_le_iff₀ hD).mpr
    dsimp [D]; linarith
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hms : (m:ℝ) ≤ ((m:ℝ)^2+1) * s := by
    dsimp [s]; rw [← mul_div_assoc]; apply (le_div_iff₀ hD).mpr
    dsimp [D]; nlinarith only [m.cast_nonneg (α:=ℝ)]
  have hcs : (m:ℝ)/2 ≤ ((m:ℝ)^2+1) * c^(m^2) * s := by
    calc (m:ℝ)/2 ≤ ((m:ℝ)^2+1) * s / 2 := by linarith
         _ = ((m:ℝ)^2+1) * s * (1/2) := by ring
         _ ≤ ((m:ℝ)^2+1) * s * c^(m^2) := by gcongr
         _ = _ := by ring
  rw [abs_mul, abs_of_nonneg (le_trans (by positivity) hcs)] at hb'
  linarith only [hb', mul_le_mul_of_nonneg_right hcs hkpos.le, hmC]

/-- Vanishing of all odd alternating moments of order at least three forces the common
singleton moment to vanish. Only a bounded scalar functional and a real Hilbert-valued
translation representation of the additive group of the plane are needed. -/
theorem common_moment_eq_zero (L : (I → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ (f : I → ℝ) (C : ℝ), (∀ t, |f t| ≤ C) → |L f| ≤ C)
    (U : ℂ → E ≃ₗᵢ[ℝ] E) (hU : ∀ x y v, U (x+y) v = U x (U y v))
    (h0 : ∀ v, U 0 v = v) (v : E) (x : ℕ → I → ℂ) (k : ℝ)
    (hodd : ∀ l : List ℕ, l.Pairwise (· < ·) → l.length % 2 = 1 →
      L (fun t => ⟪U (alt x l t) v,v⟫) = if l.length = 1 then k else 0) : k = 0 := by
  apply coeff_forces_zero k (‖v‖^2)
  intro n c s hc
  have he := (transitions L U hU h0 v x k hodd c s n [] (by simp [Good])).1 rfl
  simp only [if_true] at he
  rw [← he]
  exact hL _ _ (top_bound U h0 v x c s hc n)

private lemma alt_eq_fin (l : List ℕ) (t : I) : alt x l t =
    ∑ j : Fin l.length, (-1:ℂ)^j.val * x (l.get j) t := by
  induction l with
  | nil => simp [alt]
  | cons j l ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, alt, ih]
    simp [pow_succ, Finset.sum_neg_distrib, sub_eq_add_neg]

private def circlePoint (t : ℝ) : ℂ := (t:ℂ) + Complex.I * (Real.sqrt (1-t^2) : ℂ)
private lemma norm_circlePoint (t : ℝ) (ht : |t| ≤ 1) : ‖circlePoint t‖ = 1 := by
  have ha := (abs_le.mp ht).1
  have hb := (abs_le.mp ht).2
  have h1 : 0 ≤ 1 - t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1 + t by linarith)]
  have h2 := Complex.sq_norm (circlePoint t)
  simp [Complex.normSq_apply, circlePoint] at h2
  change ‖circlePoint t‖^2 = _ at h2
  nlinarith only [Real.sq_sqrt h1, h2, norm_nonneg (circlePoint t)]

private lemma norm_alt {n : ℕ} {l : List ℕ} (hl : l.length = n) (z : ℂ) (t : ℝ) :
    ‖alt (fun j a => z * circlePoint a^(2*j)) l t‖ =
      ‖z‖ * ‖∑ i : Fin n, (-1:ℂ)^i.val * circlePoint t^(2*l[i.val]'(by omega))‖ := by
  subst n
  rw [alt_eq_fin, ← norm_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by simp only [List.get_eq_getElem]; ring)

/-- The strictly increasing odd-word norm identity. This is the literal signature of
`HNAltPolynomial.exists_altPolynomial`. -/
def WordFactorization : Prop := ∀ {d : ℕ}, 1 ≤ d → ∀ j : Fin (2*d+1) → ℕ,
  StrictMono j → ∃ P : ℂ[X], 0 < P.natDegree ∧ ∀ t : ℝ, |t| ≤ 1 →
    ‖P.eval (t:ℂ)‖ = ‖∑ i : Fin (2*d+1), (-1:ℂ)^i.val *
      ((t:ℂ) + Complex.I * (Real.sqrt (1 - t^2) : ℂ))^(2*j i)‖

/-- The off-origin conclusion, for an abstract normalized averaging functional supported
on the closed unit interval. Neither the representation nor its matrix coefficients
need be measurable in the group parameter. -/
theorem kernel_vanish (hw : WordFactorization)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ (f : ℝ → ℝ) (C : ℝ), (∀ t, |t| ≤ 1 → |f t| ≤ C) → |L f| ≤ C)
    (h1 : L (fun _ => 1) = 1)
    (U : ℂ → E ≃ₗᵢ[ℝ] E) (hU : ∀ x y v, U (x+y) v = U x (U y v))
    (h0 : ∀ v, U 0 v = v) (v : E)
    (hrad : ∀ {x y : ℂ}, ‖x‖ = ‖y‖ → ⟪U x v,v⟫ = ⟪U y v,v⟫)
    (hpoly : ∀ P : ℂ[X], 0 < P.natDegree → L (fun t => ⟪U (P.eval (t:ℂ)) v,v⟫) = 0)
    {z : ℂ} (hz : z ≠ 0) : ⟪U z v,v⟫ = 0 := by
  have hcongr (f g : ℝ → ℝ) (h : ∀ t, |t| ≤ 1 → f t = g t) : L f = L g := by
    have he := hL (f-g) 0 (by intro t ht; simp [h t ht])
    rw [map_sub, abs_nonpos_iff, sub_eq_zero] at he
    exact he
  have hconst (r : ℝ) : L (fun _ => r) = r := by
    have e : (fun _ : ℝ => r) = r • (fun _ => (1:ℝ)) := by ext; simp
    rw [e, L.map_smul, h1, smul_eq_mul, mul_one]
  let x := fun j (t : ℝ) => z * circlePoint t^(2*j)
  apply common_moment_eq_zero L (fun f C h => hL f C fun t _ => h t) U hU h0 v x
  intro l hp ho
  split_ifs with hlen
  · obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
    rw [← hconst ⟪U z v,v⟫]
    apply hcongr; intro t ht
    exact hrad (by simp [alt, x, norm_circlePoint t ht])
  · let d := l.length/2
    have hd : 1 ≤ d := by dsimp [d]; omega
    have he : l.length = 2*d+1 := by dsimp [d]; omega
    let j : Fin (2*d+1) → ℕ := fun i => l[i.val]'(by omega)
    have hm : StrictMono j := fun a b hab =>
      List.pairwise_iff_getElem.mp hp a.val b.val (by omega) (by omega) hab
    obtain ⟨P, hpdeg, hP⟩ := hw hd j hm
    rw [← hpoly (C z * P) (by simpa only [natDegree_C_mul hz] using hpdeg)]
    apply hcongr; intro t ht; apply hrad
    simpa only [x, eval_mul, eval_C, norm_mul, hP t ht, circlePoint, j] using norm_alt he z t

/-- Localized version using a positive integral defined only on a subspace of
scalar functions, in particular `HNLocalIntegral.B`. An algebraic extension to
all scalar functions is used solely to simplify linearity of finite expansions;
its values on the tests in question always agree with the given integral. -/
theorem kernel_vanish_local (hw : WordFactorization)
    {S : Submodule ℝ (ℝ → ℝ)} (B : S →ₗ[ℝ] ℝ) (w : S)
    (hnonneg : ∀ t, 0 ≤ w.val t) (hBw : 0 < B w)
    (hmono : ∀ {a b : S}, (∀ t, a.val t ≤ b.val t) → B a ≤ B b)
    (hsupp : ∀ t, w.val t ≠ 0 → |t| ≤ 1)
    (hprod : ∀ (f : ℝ → ℝ) (C : ℝ), (∀ t, |t| ≤ 1 → |f t| ≤ C) → w.val * f ∈ S)
    (U : ℂ → E ≃ₗᵢ[ℝ] E) (hU : ∀ x y v, U (x+y) v = U x (U y v))
    (h0 : ∀ v, U 0 v = v) (v : E)
    (hrad : ∀ {x y : ℂ}, ‖x‖ = ‖y‖ → ⟪U x v,v⟫ = ⟪U y v,v⟫)
    (hpoly : ∀ P : ℂ[X], 0 < P.natDegree → ∃ g : S,
        (∀ t : ℝ, g.val t = w.val t * ⟪U (P.eval (t : ℂ)) v,v⟫) ∧ B g = 0)
    {z : ℂ} (hz : z ≠ 0) : ⟪U z v,v⟫ = 0 := by
  obtain ⟨J, hJ⟩ := B.exists_extend
  have hExt (g : S) : J g.val = B g := LinearMap.congr_fun hJ g
  let L : (ℝ → ℝ) →ₗ[ℝ] ℝ := (B w)⁻¹ • J.comp (LinearMap.mulLeft ℝ w.val)
  have hval (f : ℝ → ℝ) {g : S} (h : g.val = w.val * f) : L f = B g / B w := by
    change (B w)⁻¹ * J (w.val * f) = _
    rw [← h, hExt, div_eq_inv_mul]
  apply kernel_vanish hw L _ _ U hU h0 v hrad _ hz
  · intro f C h
    let g : S := ⟨w.val * f, hprod f C h⟩
    rw [hval f (g := g) rfl, abs_div, abs_of_pos hBw]
    apply (div_le_iff₀ hBw).mpr
    have hpoint (t : ℝ) : |g.val t| ≤ C * w.val t := by
      change |w.val t * f t| ≤ _
      by_cases ht : w.val t = 0
      · simp [ht]
      · rw [abs_mul, abs_of_nonneg (hnonneg t), mul_comm C]
        exact mul_le_mul_of_nonneg_left (h t (hsupp t ht)) (hnonneg t)
    have hA : B ((-C) • w) ≤ B g := hmono fun t =>
      show -C * w.val t ≤ g.val t from by rw [neg_mul]; exact (abs_le.mp (hpoint t)).1
    have hB : B g ≤ B (C • w) := hmono fun t => (abs_le.mp (hpoint t)).2
    simp only [map_smul, smul_eq_mul, neg_mul] at hA hB
    exact abs_le.mpr ⟨hA,hB⟩
  · rw [hval _ (g := w) (by ext; simp), div_self hBw.ne']
  · intro P hP
    obtain ⟨g, hg, hb⟩ := hpoly P hP
    rw [hval _ (g := g) (funext hg), hb, zero_div]

/-- Helper for verifying the product hypothesis for bounded functions of compact support. -/
lemma weight_product_local (w : ℝ → ℝ) (hw : HasCompactSupport w)
    (hb : ∃ C : ℝ, ∀ t, |w t| ≤ C) (hs : ∀ t, w t ≠ 0 → |t| ≤ 1)
    (f : ℝ → ℝ) (C : ℝ) (h : ∀ t, |t| ≤ 1 → |f t| ≤ C) :
    (∃ M : ℝ, ∀ t, |(w*f) t| ≤ M) ∧ HasCompactSupport (w*f) := by
  obtain ⟨A,hA⟩ := hb
  have hc : 0 ≤ C := (abs_nonneg _).trans (h 0 (by norm_num))
  have ha : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  refine ⟨⟨A*C,fun t => ?_⟩, hw.mul_right⟩
  by_cases ht : w t = 0
  · simpa only [Pi.mul_apply, ht, zero_mul, abs_zero] using mul_nonneg ha hc
  · rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hA t) (h t (hs t ht)) (abs_nonneg _) ha

end HNAngular12
