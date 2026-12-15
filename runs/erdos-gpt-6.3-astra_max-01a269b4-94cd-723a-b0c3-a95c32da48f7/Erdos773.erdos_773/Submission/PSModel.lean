import Submission.PSData

/-! # Modeling active packet pairs on a common residue lattice -/
noncomputable section
namespace E773.GM
open Filter

/-- Split a degree `k` phase into a small coefficient at spatial scale `n`
and a rational phase depending only on the coordinate modulo `q`. -/
private theorem split_arc {r n b k : ℕ} {K γ : ℝ} (hn : 0 < n) (h : Arc r n b k K γ) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K ∧ ∃ (a : ℝ) (u : ZMod q → ℝ),
      |a| ≤ K * (r:ℝ)^b ∧ ∀ t : ℤ, e (a * ((t:ℝ)/n)^k + u t) = e (γ * (t:ℝ)^k) := by
  obtain ⟨q,hq,hqK,z,hz⟩ := h
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨q,hq,hqK,(γ - (z:ℝ)/q) * (n:ℝ)^k,
    fun s => (z:ℝ)/q * ((s.val:ℤ)^k:ℤ), ?_, ?_⟩
  · rwa [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^k)]
  · intro t
    have he := e_rat_eq (m := q) (x := ((t:ZMod q).val:ℤ)^k) (y := t^k) z
      (by simp only [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val])
    rw [e_add, he, ← e_add, Int.cast_pow, div_pow, mul_assoc,
      mul_div_cancel₀ _ (by positivity), sub_mul, sub_add_cancel]

/-- The two envelopes have joint support in the unit square. -/
private theorem envelope_band {r b m : ℕ} {K L : ℝ} {X : Duo}
    (hf : X.1.Ok r b K) (hg : X.2.Ok r b L) :
    Band r b (2*K*L) (m := m) (fun x _ => X.1.env x.re * X.2.env x.im) := by
  have hK : 0 ≤ K := zero_le_one.trans hf.1
  have hL : 0 ≤ L := zero_le_one.trans hg.1
  have hKL : 1 ≤ K*L := one_le_mul_of_one_le_of_one_le hf.1 hg.1
  have h : K*L ≤ 2*K*L := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
  refine ⟨hKL.trans h, fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro x
    rw [norm_mul]
    exact (mul_le_mul (hf.2.1 _) (hg.2.1 _) (norm_nonneg _) hK).trans h
  · intro x y
    have hx : ‖X.1.env x.re - X.1.env y.re‖ ≤ K * (r:ℝ)^b * ‖x-y‖ :=
      (hf.2.2.1 _ _).trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (x-y)) (by positivity))
    have hy : ‖X.2.env x.im - X.2.env y.im‖ ≤ L * (r:ℝ)^b * ‖x-y‖ :=
      (hg.2.2.1 _ _).trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (x-y)) (by positivity))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (X.1.env y.re * X.2.env x.im) _).trans ?_
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul hx (hg.2.1 _) (norm_nonneg _) (by positivity))
      (mul_le_mul (hf.2.1 _) hy (norm_nonneg _) hK)).trans ?_
    exact le_of_eq (by ring)
  · intro x hx
    dsimp only
    rcases lt_or_ge 1 |x.re| with hr | hr
    · rw [hf.2.2.2 _ hr, zero_mul]
    · have hi : 1 < |x.im| := by linarith [Complex.norm_le_abs_re_add_abs_im x]
      rw [hg.2.2.2 _ hi, mul_zero]

private def pairPhase (a b c u v w : ℝ) (x : ℂ) : ℂ :=
  e (a * x.im^2 + u + (b * x.re + v) + (c * x.im + w))

/-- The residue terms cancel in spatial differences. On the disk the
remaining quadratic term costs at most six times its coefficient. -/
private theorem pairPhase_bound {a b c A B C T : ℝ}
    (ha : |a| ≤ A*T) (hb : |b| ≤ B*T) (hc : |c| ≤ C*T) (u v w : ℝ) (x y : ℂ)
    (hx : ‖x‖ ≤ 3) (hy : ‖y‖ ≤ 3) :
    ‖pairPhase a b c u v w x - pairPhase a b c u v w y‖ ≤
      2*Real.pi*(6*A+B+C)*T*‖x-y‖ := by
  have hr : |x.re - y.re| ≤ ‖x-y‖ := Complex.abs_re_le_norm (x-y)
  have hi : |x.im - y.im| ≤ ‖x-y‖ := Complex.abs_im_le_norm (x-y)
  have hs : |x.im^2 - y.im^2| ≤ 6*‖x-y‖ := by
    rw [sq_sub_sq, abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) hi (abs_nonneg _) (by norm_num)
    linarith [Complex.abs_im_le_norm x, Complex.abs_im_le_norm y]
  have hm {p q t d : ℝ} (hp : |p| ≤ q*T) (ht : |t| ≤ d) : |p*t| ≤ q*T*d := by
    rw [abs_mul]
    exact mul_le_mul hp ht (abs_nonneg _) ((abs_nonneg _).trans hp)
  refine (norm_e_sub_le _ _).trans ?_
  rw [add_sub_add_comm, add_sub_add_comm, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc (2*Real.pi) _ T, mul_assoc (2*Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (hm ha hs) (hm hb hr))) (hm hc hi)).trans ?_)
  exact le_of_eq (by ring)

private def modelCost (K L A B C : ℝ) :=
  max (A*B*C) (2*K*L + 2*Real.pi*(6*A+B+C)*(2*K*L))

/-- Use the product modulus for the two linear phases and the quadratic
coefficient difference, leaving only the common radial carrier outside. -/
private theorem finite_model {r n : ℕ} {K L A B C : ℝ} {X : Duo} (hr : 0 < r) (hn : 0 < n)
    (hf : X.1.Ok r 510 K) (hg : X.2.Ok r 510 L)
    (hA : Arc r n 1200 2 A (X.2.a - X.1.a)) (hB : Arc r n 1200 1 B X.1.b)
    (hC : Arc r n 1200 1 C X.2.b) : ∃ V, Model r n (modelCost K L A B C) X V := by
  obtain ⟨p,hp,hpA,a,u,ha,hu⟩ := split_arc hn hA
  obtain ⟨q,hq,hqB,b,v,hb,hv⟩ := split_arc hn hB
  obtain ⟨t,ht,htC,c,w,hc,hw⟩ := split_arc hn hC
  have hA0 := (Nat.cast_nonneg p).trans hpA
  have hB0 := (Nat.cast_nonneg q).trans hqB
  have hC0 := (Nat.cast_nonneg t).trans htC
  let m : ℕ+ := ⟨p*q*t, by positivity⟩
  have dp : p ∣ (m:ℕ) := (Nat.dvd_mul_right p q).trans (Nat.dvd_mul_right _ t)
  have dq : q ∣ (m:ℕ) := (Nat.dvd_mul_left q p).trans (Nat.dvd_mul_right _ t)
  have dt : t ∣ (m:ℕ) := Nat.dvd_mul_left _ _
  let F : Leaf m := fun x s => pairPhase a b c (u (GU.red dp s).2)
    (v (GU.red dq s).1) (w (GU.red dt s).2) x
  let P : Leaf m := fun x s => F x s * (X.1.env x.re * X.2.env x.im)
  have hP : Band r 1200 (2*K*L + 2*Real.pi*(6*A+B+C)*(2*K*L)) P :=
    ((envelope_band (m := m) hf hg).mono hr (by decide : 510 ≤ 1200)).twist F
      (by positivity) (fun _ _ => norm_e _) (fun x y s => pairPhase_bound ha hb hc _ _ _ x y)
  refine ⟨radial X.1.a (evalGrid n (proj (r^40000) P)), m, ?_, P,
    (hP.mono hr (by decide)).mono_K (le_max_right _ _), ?_, rfl⟩
  · apply le_trans _ (le_max_left _ _)
    change ((p*q*t:ℕ):ℝ) ≤ A*B*C
    rw [Nat.cast_mul, Nat.cast_mul]
    gcongr
  · funext z
    have hF : F (plane n z) (GU.ofInt m z) =
        e ((X.2.a-X.1.a) * (z.2:ℝ)^2 + X.1.b * z.1 + X.2.b * z.2) := by
      simp only [pow_one] at hv hw
      simp only [F, pairPhase, plane_re, plane_im, GU.red_ofInt]
      simp only [GU.ofInt]
      rw [e_add, e_add, hu, hv, hw, ← e_add, ← e_add]
    dsimp only [duo, tensor, Wave.fn, radial, evalGrid, P]
    rw [hF, plane_re, plane_im, mul_mul_mul_comm, ← e_add]
    conv_rhs => rw [← mul_assoc, ← e_add]
    rw [pyU, Int.cast_add, Int.cast_pow, Int.cast_pow]
    congr 2
    ring

/-- Every active smooth pair admits the projected representative. -/
theorem canModel [Scale] : CanModel := by
  intro X hX hx
  obtain ⟨⟨K,hK,hf⟩,⟨L,hL,hg⟩⟩ := hX
  have hd : Major 1200 2 (val fun i => (X i).2.a - (X i).1.a) := hx.1
  obtain ⟨A,hA,ha⟩ := hd.arc
  obtain ⟨B,hB,hb⟩ := hx.2.1.arc
  obtain ⟨C,hC,hc⟩ := hx.2.2.arc
  let M (i : ℕ) := modelCost (K i) (L i) (A i) (B i) (C i)
  have hM : Mild (val M) := by
    have he := ((mild_num 2).mul hK).mul hL
    have hs := (mild_const (2*Real.pi)).mul ((((mild_num 6).mul hA).add hB).add hC)
    exact ((hA.mul hB).mul hC).max (he.add (hs.mul he))
  have h : ∀ᶠ i in U, ∃ V, Model (R i) (N i) (M i) (X i) V := by
    filter_upwards [R_pos, N_pos, hf, hg, ha, hb, hc] with i hr hn hi hj ha' hb' hc'
    exact finite_model hr hn hi hj ha' hb' hc'
  obtain ⟨V,hV⟩ := ev_ex.mp h
  exact ⟨V,M,hM,hV⟩

end E773.GM
