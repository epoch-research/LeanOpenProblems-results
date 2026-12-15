import Submission.GMSpatialData

/-! # Averaging the orbital correlations

Split the shell at a fixed spatial point and residue. `Along` replaces each
class by its angular mean, and `Modular` then identifies the residue average
with the Gram product of the two projections.
-/
noncomputable section
namespace E773.GM
open Filter Finset

/-- The circle through `x` either has bounded radius or misses the support. -/
private lemma orbit_lip {m r : ℕ} {A : Leaf m} {K H : ℝ} (hr : 1 ≤ (r : ℝ))
    (hA : Band r 13000 K A) (hKH : K ≤ H) (x : ℂ) (s : GU.Pair m) :
    CircleLip (3*H) (3*H*(r : ℝ)^14000) (fun u => A (u*x) s) := by
  have hk := zero_le_one.trans hA.1
  have hh := hk.trans hKH
  obtain ⟨hb, hl, hz⟩ := hA.2 s
  refine ⟨fun u _ => (hb _).trans (by linarith), ?_⟩
  intro u v hu hv
  by_cases hx : ‖x‖ ≤ 3
  · refine (hl _ _).trans ?_
    rw [← sub_mul, norm_mul]
    calc
      _ ≤ H * (r : ℝ)^14000 * (‖u-v‖ * 3) :=
        mul_le_mul (mul_le_mul hKH (pow_le_pow_right₀ hr (by decide)) (by positivity) hh)
          (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) (by positivity) (by positivity)
      _ = _ := by ac_rfl
  · rw [hz (u*x) (by rwa [norm_mul, hu, one_mul, ← not_le]),
      hz (v*x) (by rwa [norm_mul, hv, one_mul, ← not_le]), sub_self, norm_zero]
    positivity

private lemma sum_mixGrid {m : ℕ} [NeZero m] (n : ℕ) (S : Finset ZZ)
    (w : ZZ → ℂ) (F : ZZ → Leaf m) :
    (∑ p ∈ S, w p * mixGrid n (F p)) = mixGrid n (fun x s => ∑ p ∈ S, w p * F p x s) := by
  simp only [mixGrid, grid, lattice, GU.avgPairs, div_eq_inv_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun p _ => by ac_rfl

private lemma split_orbit {m : ℕ} [NeZero m] (r : ℕ) (w : ZZ → ℝ) (A B : Leaf m)
    (x : ℂ) (s : GU.Pair m) :
    (∑ p ∈ shell r, ((w p : ℂ) * (atom p : ℂ)) * orbital (r^40000) A B p x s) =
      ∑ t : GU.Pair m, angPart r w t (fun u => A (u*x) (GU.mul s (GU.bar t)))
        (fun u => B (u*x) (GU.mul s t)) := by
  rw [← sum_fiberwise _ (GU.ofInt m)]
  unfold angPart
  refine sum_congr rfl fun t _ => sum_congr rfl fun p hp => ?_
  simp only [orbital, (mem_filter.mp hp).2]

private lemma sum_main {m : ℕ} [NeZero m] (F : GU.Pair m → ℂ) :
    (∑ t : GU.Pair m, mainTerm 0 t * F t) = GU.avgUnits m F := by
  simp only [mainTerm, GU.avgUnits, GU.units, true_and, ite_mul,
    zero_mul, div_eq_inv_mul, sum_filter, mul_sum, mul_ite, mul_zero]

/-- The zero modes give the unit average in the modular Gram identity. -/
private lemma proj_main (hm : Modular) {m : ℕ} [NeZero m] (n J : ℕ) (A B : Leaf m) :
    mixGrid n (prodLeaf (proj J A) (proj J B)) =
      mixGrid n (fun x s => ∑ t : GU.Pair m, mainTerm 0 t *
        (realProj J A x (GU.mul s (GU.bar t)) * star (realProj J B x (GU.mul s t)))) := by
  simp only [sum_main, mixGrid]
  apply congrArg (grid n)
  funext x
  exact (hm m (realProj J A x) (realProj J B x)).symm

/-- Both normalized sums preserve a uniform tiny error. -/
private lemma mix_close [Scale] {m : ℕ → ℕ} [∀ i, NeZero (m i)] {F G : ∀ i, Leaf (m i)}
    (h : ∀ (x : ℕ → ℂ) (s : ∀ i, GU.Pair (m i)),
      Close (fun i => F i (x i) (s i)) (fun i => G i (x i) (s i))) :
    Close (fun i => mixGrid (N i) (F i)) (fun i => mixGrid (N i) (G i)) := by
  unfold mixGrid grid lattice
  refine Close.avg (α := fun _ => ZZ) (fun i => box (20*N i))
    (fun i => ((N i : ℂ)^2)⁻¹) ?_ ?_
  · apply (mild_const 1681).mono (mul_nonneg (vc_nonneg _) (vn_nonneg _))
    to_ev
    filter_upwards [N_pos] with i hn
    rw [norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    have hb : (box (20*N i)).card ≤ (N i)^2 * 1681 := by
      rw [card_box, show (N i)^2 * 1681 = (41*N i)^2 by ring]
      exact Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hb
  · intro a _
    simp only [GU.avgPairs, div_eq_inv_mul]
    refine Close.avg (α := fun i => GU.Pair (m i)) (fun _ => univ)
      (fun i => ((m i : ℂ)^2)⁻¹) ?_ (fun s _ => h (fun i => plane (N i) (a i)) s)
    convert mild_one using 1
    to_ev
    exact .of_forall fun i => by
      rw [norm_inv, norm_pow, Complex.norm_natCast, card_univ, GU.card_pair, Nat.cast_pow,
        inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne (m i))))]

/-- Joint angular and residue averaging gives the Gram form on projected leaves. -/
theorem orbitalGram [Scale] {W : Weights} (ha : Along W) (hm : Modular) : OrbitalGram W := by
  intro m _ A B hmod hA hB
  obtain ⟨K, hK, hA⟩ := hA
  obtain ⟨L, hL, hB⟩ := hB
  simp only [sum_mixGrid, split_orbit, proj_main hm]
  apply mix_close (m := m)
  intro x s
  refine Close.sum (α := fun i => GU.Pair (m i)) (fun _ => univ) ?_ ?_
  · simp only [card_univ, GU.card_pair, vn_pow]
    exact hmod.pow 2
  · intro t _
    refine ha m t (fun i u => A i (u*x i) (GU.mul (s i) (GU.bar (t i))))
      (fun i u => B i (u*x i) (GU.mul (s i) (t i)))
      (fun i => 3*(K i + L i)) hmod ((mild_const 3).mul (hK.add hL)) ?_
    filter_upwards [R_pos, hA, hB] with i hr hi hj
    have hr' : 1 ≤ (R i : ℝ) := by exact_mod_cast hr
    exact ⟨orbit_lip hr' hi (le_add_of_nonneg_right (zero_le_one.trans hj.1)) _ _,
      orbit_lip hr' hj (le_add_of_nonneg_left (zero_le_one.trans hi.1)) _ _⟩

end E773.GM
