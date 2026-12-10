import Submission.PrimitiveApproximation

/-! Analytic and denominator-clearing ingredients for the integer bridge. -/

noncomputable section
open scoped BigOperators Topology
open Matrix Module Filter

namespace Erdos1IntegerBridge

lemma clear_denominators {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ (d : ℕ) (a : ι → ℤ), 0 < d ∧ ∀ i, (a i : ℚ) = (d : ℚ) * f i := by
  classical
  let d := ∏ i, (f i).den
  have hd : 0 < d := Finset.prod_pos (fun i _ => (f i).den_pos)
  have hm : ∀ i, ∃ a : ℤ, (a : ℚ) = (d : ℚ) * f i := by
    intro i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ i)
    refine ⟨(c : ℤ) * (f i).num, ?_⟩
    push_cast
    rw [show d = (f i).den * c from hc, Nat.cast_mul]
    have hden : ((f i).den : ℚ) ≠ 0 := by exact_mod_cast (f i).den_pos.ne'
    have he := Rat.num_div_den (f i)
    have he' := (div_eq_iff hden).mp he
    nlinarith
  choose a ha using hm
  exact ⟨d, a, hd, ha⟩

/-- All signed maximal minors of a flat matrix agree.  The bottom row of
`S` is arbitrary because the indicated adjugate column does not use it. -/
lemma flat_adjugate_column {α : Type*} [CommRing α] {n : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) α)
    (hflat : ∀ i : Fin n, ∑ j, S i.castSucc j = 0) (j : Fin (n + 1)) :
    S.adjugate j (Fin.last n) =
      (-1 : α) ^ n * (S.submatrix Fin.castSucc Fin.succ).det := by
  rw [Matrix.adjugate_apply]
  let T := S.updateRow (Fin.last n) (Pi.single j 1)
  let B := T.updateCol 0 (fun i => ∑ k, T i k)
  have hdet : B.det = T.det := by
    simpa [B] using Matrix.det_updateCol_sum T 0 (fun _ => (1 : α))
  have hsum : ∀ i, ∑ k, T i k = if i = Fin.last n then 1 else 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [T, Matrix.updateRow_apply]
    · simpa [T, Matrix.updateRow_apply, Fin.castSucc_ne_last] using hflat i
  have hcol : ∀ i, B i 0 = if i = Fin.last n then 1 else 0 := by
    intro i
    simp [B, hsum]
  have hminor : B.submatrix Fin.castSucc Fin.succ =
      S.submatrix Fin.castSucc Fin.succ := by
    ext i k
    simp [B, T, Matrix.submatrix_apply, Matrix.updateRow_apply, Fin.castSucc_ne_last]
  change T.det = _
  rw [← hdet, Matrix.det_succ_column_zero]
  simp_rw [hcol, mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one,
    Fin.val_last, Fin.succAbove_last, hminor]

/-- A fixed perturbation costs only a fixed additive amount in the dilation
parameter, uniformly over every coefficient vector. -/
lemma affine_lower_bound {n m : ℕ}
    (f g : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hf : Function.Injective f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 ≤ t → ∀ z,
      (t - C) * ‖f z‖ ≤ ‖t • f z + g z‖ := by
  obtain ⟨K, _, hK⟩ := f.injective_iff_antilipschitz.mp hf
  let G := g.toContinuousLinearMap
  refine ⟨‖G‖ * (K : ℝ), by positivity, fun t ht z => ?_⟩
  have h1 : ‖z‖ ≤ (K : ℝ) * ‖f z‖ := ZeroHomClass.bound_of_antilipschitz f hK z
  have h2 : ‖g z‖ ≤ ‖G‖ * ‖z‖ := G.le_opNorm z
  have h3 : ‖g z‖ ≤ (‖G‖ * (K : ℝ)) * ‖f z‖ := by
    nlinarith [norm_nonneg G]
  have h4 := norm_sub_le (t • f z + g z) (g z)
  simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at h4
  nlinarith

/-- Normalized cofactors of a bounded affine perturbation converge to the
common flat cofactor. -/
lemma affine_adjugate_limit {n : ℕ}
    (R P : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (E : ℤ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (htop : ∀ t, (E t).submatrix Fin.castSucc id = t • R + P)
    (hlast : ∀ t, E t (Fin.last n) = E 0 (Fin.last n))
    (hflat : ∀ i, ∑ j, R i j = 0)
    (q : ℕ → ℝ) (t : ℕ → ℤ) (ρ : ℝ)
    (ht : Tendsto (fun k => (t k : ℝ) / q k) atTop (𝓝 ρ))
    (hq : Tendsto (fun k => (q k)⁻¹) atTop (𝓝 0)) (j : Fin (n + 1)) :
    Tendsto (fun k => ((E (t k)).adjugate j (Fin.last n) : ℝ) / (q k) ^ n)
      atTop (𝓝 (ρ ^ n * ((-1 : ℝ) ^ n *
        ((R.submatrix id Fin.succ).det : ℝ)))) := by
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Fin.lastCases (fun _ => 0) (fun i j => ρ * (R i j : ℝ))
  let F : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun k => (q k)⁻¹ • ((E (t k)).map (fun x => (x : ℝ)))
  have hF : Tendsto F atTop (𝓝 S) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro l
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have he : ∀ k, F k (Fin.last n) l = (q k)⁻¹ * (E 0 (Fin.last n) l : ℝ) := by
        intro k
        simp [F, hlast]
      simp_rw [he]
      simpa [S] using hq.mul_const (E 0 (Fin.last n) l : ℝ)
    · have he : ∀ k, F k i.castSucc l =
          ((t k : ℝ) / q k) * (R i l : ℝ) + (q k)⁻¹ * (P i l : ℝ) := by
        intro k
        have hh := congrFun (congrFun (htop (t k)) i) l
        change E (t k) i.castSucc l = t k * R i l + P i l at hh
        simp only [F, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, hh,
          Int.cast_add, Int.cast_mul, div_eq_mul_inv]
        ring
      simp_rw [he]
      simpa [S] using (ht.mul_const (R i l : ℝ)).add (hq.mul_const (P i l : ℝ))
  have ha := ((continuous_id.matrix_adjugate).continuousAt.tendsto.comp hF).apply_nhds j
  have ha' := ha.apply_nhds (Fin.last n)
  have he : ∀ k, (F k).adjugate j (Fin.last n) =
      ((E (t k)).adjugate j (Fin.last n) : ℝ) / (q k) ^ n := by
    intro k
    dsimp only [F]
    rw [Matrix.adjugate_smul]
    have hm := (Int.castRingHom ℝ).map_adjugate (E (t k))
    have hm' := congrFun (congrFun hm j) (Fin.last n)
    change ((E (t k)).adjugate j (Fin.last n) : ℝ) =
      ((E (t k)).map (fun x => (x : ℝ))).adjugate j (Fin.last n) at hm'
    simp only [Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, Nat.add_sub_cancel,
      inv_pow, ← hm', div_eq_mul_inv]
    ring
  have hSflat : ∀ i : Fin n, ∑ l, S i.castSucc l = 0 := by
    intro i
    simp only [S, Fin.lastCases_castSucc, ← Finset.mul_sum]
    have hh : (∑ l, (R i l : ℝ)) = 0 := by exact_mod_cast hflat i
    rw [hh, mul_zero]
  have hproj : S.submatrix Fin.castSucc Fin.succ =
      ρ • ((R.submatrix id Fin.succ).map (fun x => (x : ℝ))) := by
    ext i l
    change S i.castSucc l.succ = ρ * (R i l.succ : ℝ)
    dsimp only [S]
    rw [Fin.lastCases_castSucc]
  have hval : S.adjugate j (Fin.last n) =
      ρ ^ n * ((-1 : ℝ) ^ n * ((R.submatrix id Fin.succ).det : ℝ)) := by
    rw [flat_adjugate_column S hSflat, hproj, Matrix.det_smul]
    simp only [Fintype.card_fin, ← Int.cast_det]
    ring
  simpa only [Function.comp_apply, id_eq, he, hval] using ha'

/-- A primitive affine completion, together with the true minimum of its
leading lattice, supplies the integer approximation at binary radii. -/
theorem integer_approximation_of_primitive_perturbation {n : ℕ}
    (R P : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (E : ℤ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hE : ∀ t, IsUnit (E t).det ∧
      (E t).submatrix Fin.castSucc id = t • R + P ∧
      E t (Fin.last n) = E 0 (Fin.last n))
    (hflat : ∀ i, ∑ j, R i j = 0)
    (hdet : (R.submatrix id Fin.succ).det ≠ 0)
    (d : ℝ) (hd : 0 < d)
    (hmin : ∀ z : Fin n → ℤ, z ≠ 0 →
      d ≤ ‖Matrix.vecMul (fun i => (z i : ℝ)) (R.map (fun x => (x : ℝ)))‖)
    (ε : ℝ) (hε : |((R.submatrix id Fin.succ).det : ℝ)| / d ^ n < ε) :
    ∃ (k M : ℕ) (a : Fin (n + 1) → ℕ),
      0 < k ∧ 0 < M ∧ (∀ i, 0 < a i) ∧ (∀ i, a i ≤ M) ∧
      KernelAvoidsCube a (2 ^ k) ∧ (M : ℝ) < ε * (2 : ℝ) ^ (n * k) := by
  let Rr := R.map (fun x => (x : ℝ))
  let Pr := P.map (fun x => (x : ℝ))
  let f := Rr.vecMulLinear
  let g := Pr.vecMulLinear
  have hdetR : (Rr.submatrix id Fin.succ).det ≠ 0 := by
    have hh : ((R.submatrix id Fin.succ).det : ℝ) ≠ 0 := by exact_mod_cast hdet
    rw [Int.cast_det] at hh
    convert hh using 1
    congr 1
  have hf : Function.Injective f := by
    intro x y hxy
    apply Matrix.vecMul_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetR))
    ext i
    exact congrFun hxy i.succ
  obtain ⟨C, hC, hbound⟩ := affine_lower_bound f g hf
  let D : ℝ := |((R.submatrix id Fin.succ).det : ℝ)|
  have hD : 0 < D := abs_pos.mpr (by exact_mod_cast hdet)
  have hc : Tendsto (fun r : ℝ => r ^ n * D) (𝓝 (1 / d)) (𝓝 ((1 / d) ^ n * D)) :=
    ((continuous_id.pow n).mul continuous_const).tendsto _
  have hbase : (1 / d) ^ n * D < ε := by
    simpa [one_div, inv_pow, div_eq_mul_inv, mul_comm, D] using hε
  obtain ⟨ρ, hρ, hρε⟩ := (hc.eventually_lt_const hbase).exists_gt
  have hρpos : 0 < ρ := (one_div_pos.mpr hd).trans hρ
  have hρd : 1 < d * ρ := by
    have hh := (div_lt_iff₀ hd).mp hρ
    nlinarith
  let q : ℕ → ℝ := fun k => (2 : ℝ) ^ k
  let t : ℕ → ℤ := fun k => (Nat.ceil (ρ * q k) : ℤ)
  have hqpos : ∀ k, 0 < q k := fun k => by dsimp [q]; positivity
  have hqtop : Tendsto q atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hqi : Tendsto (fun k => (q k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hqtop
  have ht : Tendsto (fun k => (t k : ℝ) / q k) atTop (𝓝 ρ) := by
    convert (tendsto_nat_ceil_mul_div_atTop hρpos.le).comp hqtop using 1
    ext k
    simp [t]
  have hlarge : ∀ᶠ k in atTop, q k < d * ((t k : ℝ) - C) := by
    have hh := ((ht.sub (hqi.mul_const C)).const_mul d).eventually_const_lt
      (by simpa using hρd)
    filter_upwards [hh] with k hk
    have he : d * ((t k : ℝ) / q k - (q k)⁻¹ * C) =
        (d * ((t k : ℝ) - C)) / q k := by simp only [div_eq_mul_inv]; ring
    rw [he] at hk
    simpa using (lt_div_iff₀ (hqpos k)).mp hk
  let b : ℤ := (-1) ^ n * (R.submatrix id Fin.succ).det
  let s : ℤ := b.sign
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet
  have hs : s ≠ 0 := by simpa only [s, Ne, Int.sign_eq_zero_iff_zero] using hb
  have hsreal : (s : ℝ) * ((-1 : ℝ) ^ n * ((R.submatrix id Fin.succ).det : ℝ)) = D := by
    have hh : s * b = |b| := by simpa only [s, Int.natCast_natAbs] using Int.sign_mul_self b
    have hh' : (s : ℝ) * (b : ℝ) = |(b : ℝ)| := by exact_mod_cast hh
    simpa [b, D, abs_mul] using hh'
  let aZ : ℕ → Fin (n + 1) → ℤ := fun k j => s * (E (t k)).adjugate j (Fin.last n)
  have haLim : ∀ j, Tendsto (fun k => (aZ k j : ℝ) / q k ^ n)
      atTop (𝓝 (ρ ^ n * D)) := by
    intro j
    have hh := (affine_adjugate_limit R P E (fun t => (hE t).2.1)
      (fun t => (hE t).2.2) hflat q t ρ ht hqi j).const_mul (s : ℝ)
    have he : (s : ℝ) * (ρ ^ n * ((-1 : ℝ) ^ n *
        ((R.submatrix id Fin.succ).det : ℝ))) = ρ ^ n * D := by
      rw [← hsreal]
      ring
    rw [he] at hh
    convert hh using 1
    ext k
    simp only [aZ, Int.cast_mul]
    ring
  have haEventually : ∀ᶠ k in atTop, ∀ j,
      0 < (aZ k j : ℝ) / q k ^ n ∧ (aZ k j : ℝ) / q k ^ n < ε := by
    rw [Filter.eventually_all]
    intro j
    exact ((haLim j).eventually_const_lt (by positivity)).and
      ((haLim j).eventually_lt_const hρε)
  obtain ⟨k, hk, hklarge, hkall⟩ :=
    ((eventually_gt_atTop 0).and (hlarge.and haEventually)).exists
  have hapos : ∀ j, 0 < aZ k j := by
    intro j
    have hh := (div_pos_iff_of_pos_right (pow_pos (hqpos k) n)).mp (hkall j).1
    exact_mod_cast hh
  let a : Fin (n + 1) → ℕ := fun j => (aZ k j).toNat
  have hacast : ∀ j, (a j : ℤ) = aZ k j := fun j => Int.toNat_of_nonneg (hapos j).le
  have ha : ∀ j, 0 < a j := by
    intro j
    have hh := hapos j
    rw [← hacast j] at hh
    exact_mod_cast hh
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
  refine ⟨k, a i, a, hk, ha i, ha, (fun j => hi j (Finset.mem_univ _)), ?_, ?_⟩
  · intro x hx hxsum
    have hraw : ∑ j, x j * (E (t k)).adjugate j (Fin.last n) = 0 := by
      have hh : s * (∑ j, x j * (E (t k)).adjugate j (Fin.last n)) = 0 := by
        simpa only [hacast, aZ, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hxsum
      exact (mul_eq_zero.mp hh).resolve_left hs
    obtain ⟨z, hz⟩ := rows_of_adjugate_dot_eq_zero (E (t k)) (hE (t k)).1 x hraw
    let zr : Fin n → ℝ := fun i => (z i : ℝ)
    have hxr : (fun j => (x j : ℝ)) = (t k : ℝ) • f zr + g zr := by
      ext j
      have he : ∀ i, E (t k) i.castSucc j = t k * R i j + P i j := by
        intro i
        exact congrFun (congrFun (hE (t k)).2.1 i) j
      rw [hz]
      simp only [he, Int.cast_sum, Int.cast_mul, Int.cast_add,
        f, g, Matrix.coe_vecMulLinear, Matrix.vecMul, dotProduct, Rr, Pr,
        Matrix.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zr]
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hxn : ‖(fun j => (x j : ℝ))‖ < q k := by
      apply (pi_norm_lt_iff (hqpos k)).mpr
      intro j
      rw [Real.norm_eq_abs]
      have hh := hx j
      change |x j| < ((2 ^ k : ℕ) : ℤ) at hh
      dsimp only [q]
      exact_mod_cast hh
    have hz0 : z = 0 := by
      by_contra hzn
      have hm := hmin z hzn
      have ht0 : (0 : ℝ) ≤ (t k : ℝ) := by dsimp [t]; positivity
      have htC : 0 ≤ (t k : ℝ) - C := by nlinarith [hqpos k]
      have hh := hbound (t k : ℝ) ht0 zr
      rw [← hxr] at hh
      have hm' : d ≤ ‖f zr‖ := hm
      nlinarith
    intro j
    simpa [hz0] using hz j
  · have hh := (div_lt_iff₀ (pow_pos (hqpos k) n)).mp (hkall i).2
    have hcast : (a i : ℝ) = (aZ k i : ℝ) := by exact_mod_cast hacast i
    rw [← hcast] at hh
    simpa [q, ← pow_mul, Nat.mul_comm] using hh

end Erdos1IntegerBridge
