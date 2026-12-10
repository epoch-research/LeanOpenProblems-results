import FormalConjecturesUtil

/-! Separation of coarse cells in the six-stage construction. -/

noncomputable section
namespace TokenCoarse
open Filter Set
open scoped Topology BigOperators

/-- If the slopes are separated by their subset sums, so are the square-root
profiles of the slopes, at all sufficiently small positive parameters. -/
theorem eventually_inj_sqrt {ι : Type*} [Finite ι] (E : ι → ℝ)
    (hinj : Function.Injective fun S : Finset ι ↦ ∑ j ∈ S, E j) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), Function.Injective fun S : Finset ι ↦
      ∑ j ∈ S, Real.sqrt (1 - u * E j) := by
  classical
  have der (S : Finset ι) : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ S, Real.sqrt (1 - u * E j)) (-(∑ j ∈ S, E j) / 2) (0 : ℝ) := by
    have h (j : ι) : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u * E j)) (-E j / 2) 0 := by
      simpa using (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id' (0:ℝ)).mul_const (E j))).sqrt
        (by simp))
    simpa only [← Finset.sum_div, Finset.sum_neg_distrib] using
      (HasDerivAt.fun_sum (u := S) fun j _ ↦ h j)
  have pair (S T : Finset ι) : ∀ᶠ u in 𝓝[>] (0 : ℝ), S ≠ T →
      (∑ j ∈ S, Real.sqrt (1 - u * E j)) ≠ ∑ j ∈ T, Real.sqrt (1 - u * E j) := by
    by_cases hST : S = T
    · simp [hST]
    have hn : ∑ j ∈ S, E j ≠ ∑ j ∈ T, E j := fun h ↦ hST (hinj h)
    have hne := ((der S).sub (der T)).eventually_ne (c := (0:ℝ)) (by intro h; apply hn; linarith)
    filter_upwards [nhdsGT_le_nhdsNE _ hne] with u hu
    exact fun _ h ↦ hu (sub_eq_zero.mpr h)
  filter_upwards [eventually_all.2 fun S ↦ eventually_all.2 (pair S)] with u hu
  intro S T h
  by_contra hST
  exact hu S T hST h

/-- A common, arbitrarily large constant makes *all* the coarse subset sums distinct. -/
theorem exists_D {ι : Type*} [Finite ι] (E : ι → ℝ)
    (hinj : Function.Injective fun S : Finset ι ↦ ∑ j ∈ S, E j) (M : ℝ) :
    ∃ D : ℝ, 0 < D ∧ M < D ∧ (∀ j, E j / 2 < D) ∧
      Function.Injective fun S : Finset ι ↦ ∑ j ∈ S, Real.sqrt ((D - E j / 2) / 2) := by
  have ev (x : ℝ) : ∀ᶠ u in 𝓝[>] (0 : ℝ), u*x < 1 := by
    have h : ContinuousAt (fun u : ℝ ↦ u * x) 0 := by fun_prop
    exact nhdsWithin_le_nhds (h.eventually_lt continuousAt_const (by simp))
  have he : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ j, u * E j < 1 := eventually_all.2 fun j ↦ ev _
  have hepos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u, hu0, hM, hE, hS⟩ := (hepos.and
    ((ev (2*M)).and (he.and (eventually_inj_sqrt E hinj)))).exists
  change 0 < u at hu0
  let D := 1 / (2*u)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD' : 2*u*D=1 := by dsimp [D]; field_simp
  have A (j : ι) : Real.sqrt ((D - E j / 2) / 2) =
      Real.sqrt (D / 2) * Real.sqrt (1 - u * E j) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ D/2)]
    congr 1
    linear_combination E j / 4 * hD'
  refine ⟨D, hD, (lt_div_iff₀ (by positivity : 0 < 2*u)).2 (by linarith), ?_, ?_⟩
  · intro i
    exact (lt_div_iff₀ (by positivity : 0 < 2*u)).2 (by linarith [hE i])
  · intro S T h
    simp only [A, ← Finset.mul_sum] at h
    exact hS (mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by positivity : 0 < D/2))) h)

/-- The four lexicographic flags of one token, with a natural base. -/
def flag (R : ℕ) {N : ℕ} (j : Fin N) (k : Fin 4) : ℝ :=
  (R : ℝ) ^ (4*j.val+k.val)

/-- Sum of squared flags of a token. -/
def energy (R : ℕ) {N : ℕ} (j : Fin N) := ∑ k : Fin 4, (flag R j k)^2

private theorem energy_eq (R : ℕ) {N : ℕ} (j : Fin N) : energy R j =
    (∑ k : Fin 4, ((R : ℝ) ^ k.val)^2) * (↑(R^8 : ℕ) : ℝ)^j.val := by
  simp only [energy, flag, pow_add, mul_pow, ← pow_mul, Nat.cast_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  rw [show 4*j.val*2=8*j.val by omega, mul_comm]

/-- The energies have distinct subset sums: after a common multiplier
these are integer powers of `R^8`. -/
theorem energy_inj {R N : ℕ} (hR : 2 ≤ R) :
    Function.Injective fun S : Finset (Fin N) ↦ ∑ j ∈ S, energy R j := by
  intro S T h
  have hK : 0 < ∑ k : Fin 4, ((R:ℝ)^k.val)^2 := by
    have : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Finset.sum_pos (fun i _ ↦ by positivity) Finset.univ_nonempty
  simp only [energy_eq, ← Finset.mul_sum] at h
  have h' := mul_left_cancel₀ hK.ne' h
  have hn : ∑ j ∈ S, (R^8)^j.val = ∑ j ∈ T, (R^8)^j.val := by exact_mod_cast h'
  let e : Fin N ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  apply Finset.map_injective e
  apply Finset.geomSum_injective (n := R^8) (by calc
    2 ≤ R := hR
    _ ≤ R^8 := Nat.le_self_pow (by decide) R)
  simpa only [Finset.sum_map, e, Function.Embedding.coeFn_mk] using hn

/-- Interface for the coarse amplitudes of the six-stage construction. -/
theorem flags_exists_D {R N : ℕ} (hR : 2 ≤ R) (M : ℝ) :
    ∃ D : ℝ, 0 < D ∧ M < D ∧ (∀ j : Fin N, energy R j / 2 < D) ∧
      Function.Injective fun S : Finset (Fin N) ↦
        ∑ j ∈ S, Real.sqrt ((D - energy R j / 2) / 2) :=
  exists_D (energy R) (energy_inj hR) M

end TokenCoarse
