import Submission.HNSix.Smoothing

/-! Circle configurations. We use the parameter `t = cos θ` instead of
`2 cos θ`: the squared chords are `2 r² (1 - Tₖ(t))`, ordinary polynomials
of exact degree `k` for `r ≠ 0`, `k > 0`. -/
noncomputable section
namespace HNSix.Spherical
open Set Polynomial Filter Topology

def zeta (t : ℝ) : ℂ := Complex.exp ((Real.arccos t : ℂ) * Complex.I)

@[simp] theorem norm_zeta (t : ℝ) : ‖zeta t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- All sites have radius `‖z‖`, even outside the support of the circle test. -/
def site (z : ℂ) (j : ℕ) (t : ℝ) := z * zeta t ^ j

@[simp] theorem norm_site (z : ℂ) (j : ℕ) (t : ℝ) : ‖site z j t‖ = ‖z‖ := by simp [site,norm_pow]

def chord (z : ℂ) (k : ℕ) : ℝ[X] := C (2*‖z‖^2) * (1 - Chebyshev.T ℝ (k:ℤ))

theorem natDegree_chord {z : ℂ} (hz : z ≠ 0) {k : ℕ} (hk : 0 < k) : (chord z k).natDegree = k := by
  have h : (Chebyshev.T ℝ (k:ℤ)).natDegree = k := by simp [Chebyshev.natDegree_T]
  rw [chord,natDegree_C_mul (by positivity),natDegree_sub_eq_right_of_natDegree_lt (by simpa [h] using hk),h]

private theorem zeta_pow_re (k : ℕ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    (zeta t ^ k).re = (Chebyshev.T ℝ (k:ℤ)).eval t := by
  let θ := Real.arccos t
  have ht' : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
  have H : zeta t ^ k = Complex.exp ((((k:ℝ)*θ : ℝ) : ℂ)*Complex.I) := by
    simp only [zeta,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,θ]
  rw [H, ← ht',Chebyshev.T_real_cos]; simp [Complex.exp_re]

theorem sq_chord (z : ℂ) (i k : ℕ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    ‖site z (i+k) t - site z i t‖^2 = (chord z k).eval t := by
  have H : site z (i+k) t - site z i t = (z*zeta t^i)*(zeta t^k - 1) := by simp [site,pow_add]; ring
  have hn : Complex.normSq (zeta t^k) = 1 := by simp [Complex.normSq_eq_norm_sq,norm_pow]
  rw [H]; simp only [norm_mul,norm_pow,norm_zeta,one_pow,mul_one,mul_pow]
  rw [Complex.sq_norm (zeta t^k - 1),Complex.normSq_sub,hn]
  simp [chord,zeta_pow_re k ht]; ring

/-- A single compactly supported probability weight works for a whole finite
family of chords. Each degree can have its own positive radius interval. The
common weight is supported in the intersection of their inverse images. -/
theorem chord_test (Λ : LocalVolume) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    ∃ w : ℝ → ℝ, Continuous w ∧ HasCompactSupport w ∧ (∀ t, 0 ≤ w t) ∧ Λ.L w = 1 ∧
      tsupport w ⊆ Ioo (-1) 1 ∧ ∀ (k : ℕ), 0 < k → k ≤ n →
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t ∈ tsupport w, (chord z k).eval t ∈ Ioo a b := by
  classical
  let P (i : Fin n) := chord z (i.val+1)
  have hd (i : Fin n) : (P i).natDegree = i.val+1 := natDegree_chord hz (Nat.succ_pos _)
  have hfin : (⋃ i, {t | (P i).IsRoot t}).Finite := Set.finite_iUnion fun i =>
    finite_setOfPred_isRoot (ne_zero_of_natDegree_gt (n := 0) (by rw [hd]; omega))
  obtain ⟨t₀,ht₀,hroots⟩ := (Set.Ioo_infinite (by norm_num : (-1:ℝ)<1)).exists_notMem_finite hfin
  have hP (i : Fin n) : 0 < (P i).eval t₀ := by
    have hne : (P i).eval t₀ ≠ 0 := fun he => hroots (mem_iUnion.mpr ⟨i,he⟩)
    apply lt_of_le_of_ne _ (Ne.symm hne)
    rw [show (P i).eval t₀ = ‖site z (0+(i.val+1)) t₀ - site z 0 t₀‖^2 from
      (sq_chord z 0 (i.val+1) ⟨ht₀.1.le,ht₀.2.le⟩).symm]; positivity
  let a (i : Fin n) := (P i).eval t₀ / 2
  let b (i : Fin n) := (P i).eval t₀ + 1
  have hlocal (i : Fin n) : ∀ᶠ t in 𝓝 t₀, (P i).eval t ∈ Ioo (a i) (b i) :=
    (P i).continuous.continuousAt (Ioo_mem_nhds (by dsimp [a]; linarith [hP i]) (by dsimp [b]; linarith))
  have H := (eventually_all.mpr hlocal).and (Ioo_mem_nhds ht₀.1 ht₀.2)
  obtain ⟨l,u,htu,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp H
  obtain ⟨w,hw,hK,hS,hw₀,_,hw₁⟩ := Λ.exists_interval_bump l u (htu.1.trans htu.2)
  refine ⟨w,hw,hK,hw₀,hw₁,fun t ht => (hlu (hS ht)).2,?_⟩
  intro k hk hkn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let i : Fin n := ⟨j,by omega⟩
  exact ⟨a i,b i,half_pos (hP i),by dsimp [a,b]; linarith [hP i],fun t ht => (hlu (hS ht)).1 i⟩

end HNSix.Spherical
