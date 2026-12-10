import Submission.P773MatrixAsym
import Submission.PrimeShell773

/-!
# The matrix adapter on the actual prime representatives

The richness hypothesis below is the unfolding of `Finish773.RichShells k`.
Only `PrimeShell773` is needed here, not the Sidon finish or the scalar lift.
-/

namespace P773MatrixAsym
open Filter Scales773 P773AtomicGram PrimeShell773

/-- These are just local expansions, not new scale definitions. -/
local notation "P₀" => (fun s : ℕ => (4 : ℕ) ^ s)
local notation "N₀" => (fun s : ℕ => ((4 : ℕ) ^ s) ^ 32)

/-- `Shell` with the exact norm bounds and norm injectivity required by `matrix`. -/
theorem shell_normReps (s : ℕ) : P773KernelBounds.Shell (P₀ s) (normReps s) := by
  have hn {q : ℕ} (hq : q ∈ splitPrimes s) : P773Kernel.num (beta q) = q := by
    simp [P773Kernel.num, norm_beta_of_mem hq]
  have hm {z : GaussianInt} (hz : z ∈ normReps s) :
      P773Kernel.num z ∈ splitPrimes s ∧ beta (P773Kernel.num z) = z := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    rw [hn hq]; exact ⟨hq, rfl⟩
  have spec {z : GaussianInt} (hz : z ∈ normReps s) := mem_splitPrimes.mp (hm hz).1
  refine ⟨fun _ hz => (spec hz).2.1, fun _ hz => (spec hz).1.1, fun _ hz => ?_,
    fun _ hz => (spec hz).2.2, ?_⟩
  · simpa only [pow_succ'] using (spec hz).1.2
  · intro z hz w hw he
    exact (hm hz).2.symm.trans ((congrArg beta he).trans (hm hw).2)

/-- For one strictly increasing rich shell sequence, this is the `pos` argument of
`ChirpDict773Consumer.atomic_of_matrix` after packing each list's four parameters into `Param`.
The RHS is the truncated native form and the error uses `N`, not `P`. -/
theorem rich_matrix {C : ℕ} (hC : 0 < C) (finite : FiniteMatrix C)
    {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop) {k : ℕ → ℕ} (hk : StrictMono k)
    (rich : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (P₀ (k i) : ℝ) ^ (1 - δ) ≤ (splitPrimes (k i)).card)
    {m : ℕ → ℕ} (a : (i : ℕ) → Fin (m i) → ℂ) (p : (i : ℕ) → Fin (m i) → Param)
    (hM : Subpow V (fun i => (N₀ (k i) : ℝ)) (fun i => l1 (a i))) :
    ∃ e : ℕ → ℝ, Tiny V (fun i => (N₀ (k i) : ℝ)) e ∧ ∀ᶠ i in V,
      (1 / 25 : ℝ) * ‖weighted (a i) (fun j => muPair (N₀ (k i)) (p i j))‖ ^ 2 - e i ≤
        (quad (a i) (fun j j' => native (P₀ (k i)) (N₀ (k i)) (normReps (k i)) true
          (p i j) (p i j'))).re := by
  apply matrix_eventually hC finite (P := fun i => P₀ (k i)) (N := fun i => N₀ (k i))
    (S := fun i => normReps (k i)) _ (fun _ => rfl) (Eventually.of_forall fun i => shell_normReps (k i))
    _ a p hM
  · exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ))).comp
      (hk.tendsto_atTop.mono_left hV)
  · intro δ hδ
    simpa only [card_normReps] using (rich δ hδ).filter_mono hV

open P773Kernel
open scoped ComplexConjugate

/-- The fully expanded `pos` telescope, parameterized by the list projections to
avoid any dependency on `ChirpDict773Consumer`. Apply to `PairList.a/t/h/u/l`
(with `m := PairList.m`); its type is then *definitionally* f125's premise. -/
theorem pairList_pos {C : ℕ} (hC : 0 < C) (finite : FiniteMatrix C)
    {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop) {k : ℕ → ℕ} (hk : StrictMono k)
    (rich : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (P₀ (k i) : ℝ) ^ (1 - δ) ≤ (splitPrimes (k i)).card)
    {L : Type*} {m : L → ℕ} (a : (b : L) → Fin (m b) → ℂ)
    (t h u l : (b : L) → Fin (m b) → ℝ) :
    ∀ v : ℕ → L, Subpow V (fun i => (N₀ (k i) : ℝ)) (fun i => ∑ j, ‖a (v i) j‖) →
    ∃ e : ℕ → ℝ, Tiny V (fun i => (N₀ (k i) : ℝ)) e ∧ ∀ᶠ i in V,
      (1 / 25 : ℝ) * ‖∑ j, a (v i) j * (mu (N₀ (k i)) (chirp (t (v i) j) (h (v i) j)) *
        mu (N₀ (k i)) (chirp (u (v i) j) (l (v i) j)))‖ ^ 2 - e i ≤
      (∑ r, ∑ s, (a (v i) r * conj (a (v i) s)) * form (P₀ (k i)) (N₀ (k i)) (normReps (k i)) true
        (chirp (t (v i) r) (h (v i) r)) (chirp (u (v i) r) (l (v i) r))
        (chirp (t (v i) s) (h (v i) s)) (chirp (u (v i) s) (l (v i) s))).re := by
  intro v hM
  exact rich_matrix hC finite hV hk rich (fun i => a (v i))
    (fun i j => ⟨t (v i) j, h (v i) j, u (v i) j, l (v i) j⟩) hM

end P773MatrixAsym
