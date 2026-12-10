import Submission.E773.Laws

/-!
# Greedy approximation by real quadratic phases

A step correlates the real residual with the real part of a unit multiple
of an ordinary chirp. Subtracting `τ` times this real atom drops normalized
squared energy by more than `τ²` while adding at most `τ` to the Fourier
cost. Thus the cost remains at most `1 / τ` for inputs of energy at most one.
-/

namespace E773
noncomputable section
open scoped BigOperators ComplexConjugate

namespace Greedy9

private lemma norm_chirp (α β : T) (n : ℤ) : ‖chirp α β n‖ = 1 :=
  Circle.norm_coe _

private lemma conj_chirp (α β : T) (n : ℤ) :
    conj (chirp α β n) = chirp (-α) (-β) n := by
  simp only [chirp, zsmul_neg, ← neg_add]
  unfold e
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private lemma pos_card (N : ℕ) : (pos N).card = N := by
  rw [pos, Int.card_Icc]
  simp

private lemma pos_subset (N : ℕ) : pos N ⊆ box N := by
  intro n hn
  simp only [pos, box, Finset.mem_Icc] at hn ⊢
  omega

private lemma energy_nonneg (N : ℕ) (r : RF) : 0 ≤ l2sq N r := by
  unfold l2sq mean
  positivity

private lemma energy_le_one {N : ℕ} (r : RF) (hr : supp (pos N) r)
    (hb : ∀ n, |r n| ≤ 1) : l2sq N r ≤ 1 := by
  have heq := Finset.sum_subset (f := fun n => r n ^ 2) (pos_subset N) (by
    intro n _ hn
    simp [hr n hn])
  unfold l2sq mean
  rw [← heq]
  calc
    (∑ n ∈ pos N, r n ^ 2) / (N:ℝ) ≤ (∑ _n ∈ pos N, (1:ℝ)) / (N:ℝ) := by
      gcongr with n hn
      have hh := abs_le.mp (hb n)
      simpa using sq_le_sq' hh.1 hh.2
    _ ≤ 1 := by simp [pos_card, div_self_le_one]

private def atom (N : ℕ) (u : ℂ) (α β : T) : RF := fun n =>
  if n ∈ pos N then (u * chirp α β n).re else 0

private lemma supp_atom (N : ℕ) (u : ℂ) (α β : T) : supp (pos N) (atom N u α β) := by
  intro n hn
  simp [atom, hn]

private lemma atom_abs (N : ℕ) {u : ℂ} (hu : ‖u‖ = 1) (α β : T) (n : ℤ) :
    |atom N u α β n| ≤ 1 := by
  by_cases hn : n ∈ pos N
  · simpa [atom, hn, norm_mul, norm_chirp, hu] using Complex.abs_re_le_norm (u * chirp α β n)
  · simp [atom, hn]

private lemma cheap_zero (N : ℕ) : Cheap N (fun _ => 0) 0 := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_⟩ <;> simp

private lemma cheap_step {N : ℕ} {g : RF} {B τ : ℝ} (hg : Cheap N g B)
    (hτ : 0 ≤ τ) {u : ℂ} (hu : ‖u‖ = 1) (α β : T) :
    Cheap N (fun n => g n + τ * atom N u α β n) (B + τ) := by
  rcases hg with ⟨k,c,a,b,hc,hg⟩
  let v : ℂ := (τ : ℂ) * u / 2
  have hv : ‖v‖ = τ / 2 := by simp [v, Complex.norm_real, hu, Real.norm_of_nonneg hτ]
  refine ⟨k+1+1, Fin.cons v (Fin.cons (conj v) c), Fin.cons α (Fin.cons (-α) a),
    Fin.cons β (Fin.cons (-β) b), ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Complex.norm_conj, hv]
    linarith
  · intro n hn
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hg n hn]
    simp only [atom, if_pos hn, Complex.ofReal_add, Complex.ofReal_mul, Complex.re_eq_add_conj,
      map_mul, ← conj_chirp, v, map_div₀, map_ofNat, Complex.conj_ofReal]
    ring

private lemma cheap_sup {N : ℕ} {g : RF} {B : ℝ} (hg : Cheap N g B)
    (hB : 0 ≤ B) (hs : supp (pos N) g) (n : ℤ) : |g n| ≤ B := by
  by_cases hn : n ∈ pos N
  · obtain ⟨k,c,α,β,hc,hg⟩ := hg
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hg n hn]
    exact (norm_sum_le _ _).trans (by simpa only [norm_mul, norm_chirp, mul_one] using hc)
  · simpa [hs n hn] using hB

private def corr (N : ℕ) (r : RF) (α β : T) : ℂ :=
  (∑ n ∈ box N, (r n : ℂ) * chirp α β n) / (N : ℂ)

private lemma dot_eq {N : ℕ} {r : RF} (hr : supp (pos N) r) (u : ℂ) (α β : T) :
    mean N (fun n => r n * atom N u α β n) = (u * corr N r α β).re := by
  rw [corr, ← mul_div_assoc, Finset.mul_sum]
  have hdiv (z : ℂ) : (z / (N : ℂ)).re = z.re / (N : ℝ) := by
    exact Complex.div_ofReal_re z N
  rw [hdiv, Complex.re_sum]
  unfold mean
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hp : n ∈ pos N
  · simp only [atom, if_pos hp, mul_left_comm u, Complex.re_ofReal_mul]
  · simp [atom, hp, hr n hp]

private lemma aligned {z : ℂ} (hz : 0 < ‖z‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u*z).re = ‖z‖ := by
  let u := conj z / (‖z‖:ℂ)
  refine ⟨u, ?_, ?_⟩
  · simp [u, Complex.norm_real, div_self hz.ne']
  · have he (t : ℝ) (ht : 0<t) : (t:ℂ)^2 / (t:ℂ) = (t:ℂ) := by
      field_simp
    rw [show u*z = (z * conj z) / (‖z‖:ℂ) by dsimp [u]; ring, Complex.mul_conj', he _ hz]
    simp

private lemma energy_sub (N : ℕ) (r v : RF) (τ : ℝ) :
    l2sq N (fun n => r n - τ * v n) =
      l2sq N r - 2*τ*mean N (fun n => r n * v n) + τ^2*l2sq N v := by
  unfold l2sq mean
  conv_lhs =>
    enter [1, 2, n]
    dsimp only
    rw [show (r n-τ*v n)^2 = (r n)^2 - (2*τ)*(r n*v n) + τ^2*v n^2 by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private lemma energy_tri (N : ℕ) (f g : RF) :
    l2sq N g ≤ 2*l2sq N f + 2*l2sq N (fun n => f n - g n) := by
  unfold l2sq mean
  calc
    _ ≤ (∑ n ∈ box N, (2*(f n)^2 + 2*(f n - g n)^2)) / (N:ℝ) := by
      gcongr with n hn
      nlinarith [sq_nonneg (2*f n - g n)]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

private lemma cheap_mono {N : ℕ} {g : RF} {A B : ℝ} (h : Cheap N g A) (hle : A ≤ B) :
    Cheap N g B := by
  obtain ⟨k,c,α,β,hc,hh⟩ := h
  exact ⟨k,c,α,β,hc.trans hle,hh⟩

/-- Either the tolerance has been attained in at most `steps` iterations, or the energy
budget accounts for all `steps` of descent. -/
private lemma approx_steps (N : ℕ) (f : RF) (hs : supp (pos N) f) {τ : ℝ} (hτ : 0 < τ)
    (steps : ℕ) :
    ∃ k ≤ steps, ∃ g : RF, supp (pos N) g ∧ Cheap N g ((k:ℝ)*τ) ∧
      l2sq N (fun n => f n - g n) + k*τ^2 ≤ l2sq N f ∧
      (biasLE N (fun n => f n - g n) τ ∨ k = steps) := by
  induction steps with
  | zero =>
    refine ⟨0, le_rfl, fun _ => 0, fun _ _ => rfl, ?_, ?_, Or.inr rfl⟩
    · simpa using cheap_zero N
    · simp
  | succ m ih =>
    obtain ⟨k,hkm,g,hg,hcheap,henergy,halt⟩ := ih
    by_cases hb : biasLE N (fun n => f n-g n) τ
    · exact ⟨k, hkm.trans (Nat.le_succ m), g, hg, hcheap, henergy, Or.inl hb⟩
    have hkm' := halt.resolve_left hb
    subst k
    let r : RF := fun n => f n - g n
    have hr : supp (pos N) r := fun n hn => by simp [r, hs n hn, hg n hn]
    change ¬∀ α β : T, ‖corr N r α β‖ ≤ τ at hb
    push Not at hb
    obtain ⟨α,β,hcorr⟩ := hb
    obtain ⟨u,hu,hrot⟩ := aligned (hτ.trans hcorr)
    let v := atom N u α β
    have hv := supp_atom N u α β
    have hEv : l2sq N v ≤ 1 := energy_le_one _ hv (atom_abs N hu α β)
    have hmr : τ < mean N (fun n => r n * v n) := by
      rw [show mean N (fun n => r n * v n) = _ from dot_eq hr u α β, hrot]
      exact hcorr
    let g' : RF := fun n => g n + τ*v n
    have hg' : supp (pos N) g' := fun n hn => by simp [g', hg n hn, show v n = 0 from hv n hn]
    have hdesc : l2sq N (fun n => f n - g' n) + τ^2 ≤ l2sq N r := by
      have hsub : (fun n => f n - g' n) = (fun n => r n - τ*v n) := by
        funext n; dsimp [r, g']; ring
      rw [hsub, energy_sub]
      nlinarith [mul_le_mul_of_nonneg_left hEv (sq_nonneg τ),
        mul_nonneg hτ.le (sub_nonneg.mpr hmr.le)]
    refine ⟨m+1, le_rfl, g', hg', ?_, ?_, Or.inr rfl⟩
    · simpa [g', v, add_mul] using cheap_step hcheap hτ.le hu α β
    · change l2sq N r + _ ≤ _ at henergy
      push_cast
      nlinarith

private lemma bias_mean {N : ℕ} {f g : RF} {τ : ℝ} (hb : biasLE N (fun n => f n-g n) τ) :
    |mean N f - mean N g| ≤ τ := by
  have hchirp (n : ℤ) : chirp 0 0 n = 1 := by simp [chirp, e]
  calc
    _ = ‖((mean N f-mean N g : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(∑ n ∈ box N, ((f n - g n : ℝ):ℂ) * chirp 0 0 n) / (N:ℂ)‖ := by
      congr 1
      unfold mean
      rw [← sub_div, ← Finset.sum_sub_distrib, Complex.ofReal_div, Complex.ofReal_sum]
      simp only [Complex.ofReal_natCast, hchirp, mul_one]
    _ ≤ τ := hb 0 0

/-- Quantitative greedy regularity against all ordinary mixed chirps. -/
theorem cheapApprox {N : ℕ} {f : RF} (hs : supp (pos N) f) (hf : l2sq N f ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ g : RF, supp (pos N) g ∧ l2sq N g ≤ 4 ∧
      l2sq N (fun n => f n - g n) ≤ 1 ∧ (∀ n, |g n| ≤ τ⁻¹) ∧ Cheap N g τ⁻¹ ∧
      biasLE N (fun n => f n - g n) τ ∧ |mean N f - mean N g| ≤ τ := by
  obtain ⟨steps,hsteps⟩ := exists_nat_gt (1 / τ^2)
  obtain ⟨k,hk,g,hg,hcheap,hE,halt⟩ := approx_steps N f hs hτ steps
  have hnonneg := energy_nonneg N (fun n => f n-g n)
  have hkv : (k:ℝ)*τ^2 ≤ 1 := by linarith
  have hlt := (div_lt_iff₀ (sq_pos_of_pos hτ)).mp hsteps
  have hb := halt.resolve_right (by rintro rfl; linarith)
  have hres : l2sq N (fun n => f n - g n) ≤ 1 := by
    linarith [mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) (sq_nonneg τ)]
  have hc : Cheap N g τ⁻¹ := cheap_mono hcheap (by
    rw [← one_div, le_div_iff₀ hτ]; nlinarith)
  exact ⟨g, hg, by linarith [energy_tri N f g], hres, cheap_sup hc (inv_nonneg.mpr hτ.le) hg,
    hc, hb, bias_mean hb⟩

end Greedy9

/-- The integer tolerance `1/J` requires polynomial exponent only one for the model cost. -/
theorem greedyLaw : GreedyLaw := by
  refine ⟨1, ?_⟩
  intro N J hN hJ f hs hf
  have hJpos : 0 < (J:ℝ) := Nat.cast_pos.mpr (by omega)
  simpa only [pow_one, inv_inv] using
    Greedy9.cheapApprox hs (Greedy9.energy_le_one f hs hf) (inv_pos.mpr hJpos)

end
end E773
