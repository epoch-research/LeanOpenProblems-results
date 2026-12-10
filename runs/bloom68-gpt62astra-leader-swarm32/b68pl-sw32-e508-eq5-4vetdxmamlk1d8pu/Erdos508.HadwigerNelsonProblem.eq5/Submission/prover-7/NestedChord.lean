import Mathlib

/-! Two successive chord averages have polynomial displacement product. -/

noncomputable section
namespace HN.Chord
open Polynomial Filter Finset
open scoped Topology BigOperators

def av {I : Type*} [Fintype I] (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

private lemma av_mono {I} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

private lemma av_const {I} [Fintype I] [Nonempty I] (b : ℝ) : av (fun _ : I => b) = b := by
  simp [av, Fintype.card_ne_zero]

private lemma av_smul {I} [Fintype I] (b : ℝ) (f : I → ℝ) :
    av (fun i => b * f i) = b * av f := by simp [av, ← Finset.mul_sum, mul_div_assoc]

private lemma av_add {I} [Fintype I] (f g : I → ℝ) :
    av (fun i => f i + g i) = av f + av g := by simp [av, Finset.sum_add_distrib, add_div]

private lemma av_sq {I} [Fintype I] (f : I → ℝ) : (av f)^2 ≤ av (fun i => f i ^ 2) := by
  simpa [av] using sum_div_card_sq_le_sum_sq_div_card (s := (univ : Finset I)) (f := f)

private lemma av_lim {I} [Fintype I] {f : I → ℕ → ℝ} {g : I → ℝ}
    (h : ∀ i, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n => av (fun i => f i n)) atTop (𝓝 (av g)) := by
  exact (tendsto_finsetSum univ fun i _ => h i).div_const _

def diff {n : ℕ} (x : Fin n × Fin n) : ℤ := x.1.val - x.2.val

def w (t : ℚ) (d : ℤ) : ℝ := 2 * Real.sin ((d : ℝ) * Real.arccos (t : ℝ))

def pp (d e : ℤ) : ℚ[X] :=
  4 * ((1 - X^2) * (Chebyshev.U ℚ (d - 1) * Chebyshev.U ℚ (e - 1)))

lemma pp_deg {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0) : 0 < (pp d e).natDegree := by
  have h₁ : (1 - X^2 : ℚ[X]).natDegree = 2 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp
  have h₂ : (1 - X^2 : ℚ[X]) ≠ 0 := by intro h; simp_all
  have hu := Chebyshev.U_ne_zero ℚ (d - 1) (by omega)
  have hv := Chebyshev.U_ne_zero ℚ (e - 1) (by omega)
  have huv := mul_ne_zero hu hv
  rw [pp,natDegree_mul (by norm_num : (4:ℚ[X]) ≠ 0) (mul_ne_zero h₂ huv),natDegree_mul h₂ huv,h₁]
  omega

lemma pp_eval (t : ℚ) (lo : -1 ≤ t) (hi : t ≤ 1) (d e : ℤ) :
    w t d * w t e = (((pp d e).eval t : ℚ) : ℝ) := by
  let θ := Real.arccos (t : ℝ)
  have hc : Real.cos θ = (t : ℝ) := Real.cos_arccos (by exact_mod_cast lo) (by exact_mod_cast hi)
  have U (k : ℤ) : (((Chebyshev.U ℚ (k-1)).eval t : ℚ) : ℝ) * Real.sin θ = Real.sin ((k:ℝ)*θ) := by
    have h := Chebyshev.U_real_cos θ (k-1)
    rw [hc] at h
    change (algebraMap ℚ ℝ) _ * Real.sin θ = _
    rw [Chebyshev.algebraMap_eval_U]
    simpa using h
  have ht : Real.sin θ ^ 2 = 1 - (t : ℝ)^2 := by simpa [hc] using eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
  change (2*Real.sin (_*θ))*(2*Real.sin (_*θ)) = _
  rw [←U, ←U]; simp only [pp,eval_mul,eval_sub,eval_X,eval_pow,eval_one,eval_ofNat]
  push_cast
  linear_combination (norm := ring_nf) 4 * (((Chebyshev.U ℚ (d - 1)).eval t : ℚ) : ℝ) *
    (((Chebyshev.U ℚ (e - 1)).eval t : ℚ) : ℝ) * ht

private lemma av_diag {n : ℕ} (hn : 0 < n) (B : ℝ) :
    av (fun p : Fin n × Fin n => if diff p = 0 then B else 0) = B / n := by
  have H (i j : Fin n) : diff (i,j) = 0 ↔ i=j := by
    simp only [diff, sub_eq_zero, Nat.cast_inj, Fin.val_inj]
  simp [av, Fintype.sum_prod_type, H, Fintype.card_prod, mul_div_mul_left _ _ (by positivity : (n:ℝ)≠0)]

private lemma av_move {I : Type*} [Fintype I] (L : (ℚ → ℝ) →ₗ[ℝ] ℝ) (f : I → ℚ → ℝ) :
    L (fun t => av (fun i => f i t)) = av (fun i => L (f i)) := by
  rw [show (fun t => av (fun i => f i t)) = (Fintype.card I : ℝ)⁻¹ • ∑ i, f i by
    funext t; simp [av,Finset.sum_apply, Pi.smul_apply, smul_eq_mul,div_eq_inv_mul]]
  simp [av,div_eq_inv_mul]

theorem nested_vanish (a : ℝ → ℝ) (r : ℝ)
    (M : ℕ → (ℚ → ℝ) →ₗ[ℝ] ℝ)
    (hM : ∀ n (f g : ℚ → ℝ), (∀ t, -1 ≤ t → t ≤ 1 → f t ≤ g t) → M n f ≤ M n g)
    (hconst : ∀ n (c : ℝ), M n (fun _ => c) = c)
    (hweyl : ∀ P : ℚ[X], 0 < P.natDegree →
      Tendsto (fun n => M n (fun t => a (r * ((P.eval t : ℚ) : ℝ)))) atTop (𝓝 0))
    (hB : 0 ≤ a 0)
    (hchord : ∀ (N : ℕ), 0 < N → ∀ t : ℚ, -1 ≤ t → t ≤ 1 → ∀ s : ℝ,
      (s = r ∨ ∃ d : ℤ, s = r * w t d) →
      (a s)^2 ≤ a 0 * av (fun x : Fin N × Fin N => a (s * w t (diff x)))) : a r = 0 := by
  classical
  have bound (N : ℕ) (hN : 0 < N) : (a r)^4 ≤ (a 0)^3 * (2*(a 0)/(N:ℝ)) := by
    let I := Fin N × Fin N
    let d : I → ℤ := diff
    let F (x y : I) (t : ℚ) := a (r * (((pp (d x) (d y)).eval t : ℚ):ℝ))
    have pointwise (t : ℚ) (lo : -1 ≤ t) (hi : t ≤ 1) :
        (a r)^4 ≤ (a 0)^3 * av (fun x : I => av (fun y : I => F x y t)) := by
      let b (x : I) := a (r*w t (d x))
      have h₁ : (a r)^2 ≤ a 0 * av b := hchord N hN t lo hi r (Or.inl rfl)
      have h₂ (x : I) : (b x)^2 ≤ a 0 * av (fun y : I => F x y t) := by
        have h := hchord N hN t lo hi (r*w t (d x)) (Or.inr ⟨d x,rfl⟩)
        simpa only [b, F, d, mul_assoc, pp_eval t lo hi] using h
      calc
        (a r)^4 = ((a r)^2)^2 := by ring
        _ ≤ (a 0 * av b)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
        _ ≤ (a 0)^2 * av (fun x : I => (b x)^2) := by rw [mul_pow]; gcongr; exact av_sq b
        _ ≤ (a 0)^2 * av (fun x : I => a 0 * av (fun y : I => F x y t)) := by gcongr; exact av_mono h₂
        _ = _ := by rw [av_smul]; ring
    let lim (x y : I) := if d x = 0 ∨ d y = 0 then a 0 else 0
    have hlim (x y : I) : Tendsto (fun n => M n (F x y)) atTop (𝓝 (lim x y)) := by
      by_cases h : d x = 0 ∨ d y = 0
      · obtain h | h := h <;> simpa [F, lim, pp, h, hconst] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => a 0) atTop (𝓝 (a 0)))
      · simpa [F, lim, h] using hweyl (pp (d x) (d y)) (pp_deg (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h')))
    have avlim := av_lim (fun x : I => av_lim (fun y : I => hlim x y))
    have hMbound (n : ℕ) : (a r)^4 ≤ (a 0)^3 * av (fun x : I => av (fun y : I => M n (F x y))) := by
      have h := hM n _ _ pointwise
      rw [hconst] at h
      rw [show (fun t => a 0 ^ 3 * av (fun x : I => av (fun y : I => F x y t))) = (a 0)^3 • (fun t => av (fun x : I => av (fun y : I => F x y t))) from rfl, LinearMap.map_smul, smul_eq_mul] at h
      simpa only [av_move] using h
    have limbound := le_of_tendsto_of_tendsto' tendsto_const_nhds (avlim.const_mul ((a 0)^3)) hMbound
    haveI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    have hc (x y : I) : lim x y ≤ (if d x = 0 then a 0 else 0) + (if d y = 0 then a 0 else 0) := by
      by_cases hx : d x = 0 <;> by_cases hy : d y = 0 <;> simp [lim, hx, hy, hB]
    refine limbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (av_mono fun x : I => av_mono (hc x)).trans_eq ?_
    simp only [av_add,av_const,d,I]; rw [av_diag hN]; ring
  by_contra hz
  have hp : 0 < (a r)^4 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(a 0)^4/(a r)^4)
  have hpos : 0 < N := by exact_mod_cast (show 0 < (N:ℝ) by exact lt_of_le_of_lt (by positivity) hN)
  have b := bound N hpos
  have : (a r)^4*(N:ℝ) ≤ 2*(a 0)^4 := by
    calc _ ≤ ((a 0)^3*(2*a 0/(N:ℝ)))*(N:ℝ) := mul_le_mul_of_nonneg_right b (by positivity)
         _ = _ := by field_simp <;> ring
  exact (not_le_of_gt ((div_lt_iff₀ hp).mp hN)) (by simpa [mul_comm] using this)

end HN.Chord