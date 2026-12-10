import Submission.Small
import Submission.Triang
import Submission.Restrict
import Submission.Kernel
import Submission.CofAsymp
import Submission.Outward
import Submission.Digits

/-! # Conversion of the sparse-cycle lattices to finite sets of integers

We restrict to inputs of coordinate sum zero and use a unimodular change of
columns to triangularize the resulting matrix `A`. Perturbing the scaled
balanced columns by an integer shift gives a *primitive* lattice: the kernel
of the cofactor weights is exactly parametrized by integral inputs. The
outward shift keeps this kernel free of short nonzero vectors. All dimensions
and change-of-basis matrices are fixed before the binary digit length is
chosen; thus only pointwise cofactor asymptotics are needed.
-/

namespace E1Construction

open Filter
open scoped Matrix Topology

private theorem small_triangular (C : ℝ) (hC : 0 < C) :
    ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ),
      (∀ i j, j < i → A i j = 0) ∧ A.det ≠ 0 ∧
      (∀ z : Fin d → ℤ, (∀ i, |balance (A *ᵥ z) i| < 2) → z = 0) ∧
      |(A.det : ℝ)| < C * 2 ^ (d+1) := by
  obtain ⟨d, s, G, hs, hm, hc, hp, hsmall⟩ := exists_small (2*C) (by positivity)
  obtain ⟨U, hU, htri⟩ := exists_upper (onDiff G)
  have hd := det_onDiff_mul G s hm
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hpos : 0 < (onDiff G).det := pos_of_mul_pos_left (hd ▸ hp) hs'.le
  refine ⟨d, onDiff G * U, htri, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact mul_ne_zero hpos.ne' hU.ne_zero
  · intro z hz
    have h0 : balance (U *ᵥ z) = 0 := hc _ (by
      rw [mulVec_balance G s hm, Matrix.mulVec_mulVec]; exact hz)
    apply Matrix.mulVec_injective_of_det_ne_zero hU.ne_zero
    funext i
    simpa [balance] using congrFun h0 i.castSucc
  · have hu : |(U.det : ℝ)| = 1 := by exact_mod_cast Int.isUnit_iff_abs_eq.mp hU
    have hd' : ((onDiff G).det : ℝ) * (s : ℝ) = (G.det : ℝ) := by exact_mod_cast hd
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    rw [Matrix.det_mul, Int.cast_mul, abs_mul, hu, mul_one, abs_of_pos (by exact_mod_cast hpos)]
    apply lt_of_mul_lt_mul_right _ hsR.le
    rw [hd']
    calc (G.det : ℝ) < 2 * C * s * 2 ^ d := hsmall
      _ = C * 2 ^ (d+1) * s := by rw [pow_succ]; ring

private theorem shifted_weight_limit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (i : Fin (d+1)) (K : ℕ) :
    Tendsto (fun q : ℕ => |(weight A ((q+K : ℕ) : ℤ) i : ℝ)| / (q : ℝ)^d)
      atTop (𝓝 |(A.det : ℝ)|) := by
  have h1 := (weight_limit A i).comp (tendsto_add_atTop_nat K)
  have hscale : Tendsto (fun q : ℕ => 1 + (K:ℝ) * (q:ℝ)⁻¹) atTop (𝓝 (1:ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat.const_mul (K:ℝ))
  have hprod := h1.mul (hscale.pow d)
  simp only [one_pow, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  change |(weight A ((q+K : ℕ) : ℤ) i : ℝ)| / ((q+K : ℕ):ℝ)^d * _ = _
  push_cast
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have ht' : (q:ℝ) + (K:ℝ) ≠ 0 := by positivity
  rw [show 1 + (K:ℝ) * (q:ℝ)⁻¹ = ((q:ℝ) + K) / q by field_simp, div_pow]
  field_simp

/-- For each positive constant there is a nonempty set whose maximum is below
that constant times two to its cardinality and whose subset sums are distinct. -/
theorem counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (F : Finset ℕ), N ≠ 0 ∧ F ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : F.powerset) => S.sum id).Injective ∧ (N:ℝ) < C * 2 ^ F.card := by
  obtain ⟨d, A, htri, ha, hc, hsmall⟩ := small_triangular C hC
  obtain ⟨K, hK⟩ := outward_shift A ha hc
  have hall : ∀ᶠ q : ℕ in atTop, ∀ i : Fin (d+1),
      |(weight A ((q+K : ℕ):ℤ) i : ℝ)| / (q:ℝ)^d < C * 2^(d+1) :=
    eventually_all.mpr fun i => (shifted_weight_limit A i K).eventually_lt_const hsmall
  obtain ⟨k, hk⟩ := eventually_atTop.mp hall
  let q := (2:ℕ)^k
  have hq : 0 < q := Nat.pow_pos (by decide)
  let a := weight A ((q+K : ℕ):ℤ)
  have hweight (i : Fin (d+1)) : |(a i : ℝ)| < C * 2^(d+1) * (q:ℝ)^d :=
    (div_lt_iff₀ (by positivity)).mp (hk q Nat.lt_two_pow_self.le i)
  have hfree (x : Fin (d+1) → ℤ) (hshort : ∀ i, |x i| < (2:ℤ)^(k+1))
      (hx : a ⬝ᵥ x = 0) : x = 0 := by
    obtain ⟨z, rfl⟩ := weight_kernel A htri _ x hx
    have hz := hK q z (by simpa [q, pow_succ', Nat.cast_pow] using hshort)
    subst z
    have hcons : Fin.cons (α := fun _ : Fin (d+1) => ℤ) 0 0 = 0 := by
      funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [travel, balance, fromSum, hcons]
  obtain ⟨F, hcard, hmem, hinj⟩ := binary_set (n := d+1) (l := k+1) (by omega) (by omega) a hfree
  have hF : F.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  let N := F.max' hF
  have hN : N ∈ F := F.max'_mem hF
  refine ⟨N, F, (hmem N hN).1.ne', fun u hu => Finset.mem_Icc.mpr
    ⟨(hmem u hu).1, F.le_max' _ hu⟩, hinj, ?_⟩
  obtain ⟨i, hbound⟩ := (hmem N hN).2
  have hNR : (N:ℝ) ≤ (q:ℝ) * |(a i:ℝ)| := by
    have hZ : (N:ℤ) ≤ (q:ℤ) * ((a i).natAbs : ℤ) := by exact_mod_cast hbound
    rw [Int.natCast_natAbs] at hZ
    exact_mod_cast hZ
  calc
    (N:ℝ) ≤ (q:ℝ) * |(a i:ℝ)| := hNR
    _ < (q:ℝ) * (C * 2^(d+1) * (q:ℝ)^d) :=
      mul_lt_mul_of_pos_left (hweight i) (by exact_mod_cast hq)
    _ = C * 2 ^ F.card := by
      rw [hcard, Nat.mul_comm (d+1), pow_mul, pow_succ' (2:ℝ) k, mul_pow]
      simp [q, pow_succ, mul_comm, mul_left_comm, mul_assoc]

end E1Construction
