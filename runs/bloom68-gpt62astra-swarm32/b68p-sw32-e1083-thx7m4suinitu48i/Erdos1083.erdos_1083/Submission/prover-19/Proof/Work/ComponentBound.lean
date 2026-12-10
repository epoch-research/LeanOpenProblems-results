import Submission.Proof.Work.CriticalRoots
import Submission.Proof.Work.RegionMax

/-! # Counting regions of a real polynomial complement on coordinate space

We bound the number of sampled connected components by placing a local polynomial maximum in
each. The perturbing polynomial has a diagonal leading term. This gives an elementary version
of the Milnor--Thom component bound sufficient for the flat crossing estimate.
-/

open Set Function MvPolynomial
namespace Erdos1083.Partition

private theorem cube_interior_iff {d : ℕ} (x : Fin d → ℝ) (B : ℝ) :
    x ∈ interior (regionCube d B) ↔ ∀ i, -B < x i ∧ x i < B := by
  rw [regionCube, ← pi_univ_Icc, interior_pi_set finite_univ, mem_univ_pi]
  simp only [interior_Icc, mem_Ioo]

private noncomputable def cubeWeight (d : ℕ) (B : ℝ) : MvPolynomial (Fin d) ℝ :=
  ∏ i : Fin d, (C (B ^ 2) - X i ^ 2)

private theorem cubeWeight_pos {d : ℕ} (B : ℝ) (hB : 0 < B) {x : Fin d → ℝ}
    (hx : x ∈ interior (regionCube d B)) : 0 < eval x (cubeWeight d B) := by
  simp only [cubeWeight, map_prod, map_sub, eval_C, map_pow, eval_X]
  refine Finset.prod_pos fun i _ ↦ sub_pos.mpr (sq_lt_sq.mpr ?_)
  rw [abs_of_pos hB, abs_lt]
  exact (cube_interior_iff x B).1 hx i

private theorem cubeWeight_boundary {d : ℕ} (B : ℝ) {x : Fin d → ℝ}
    (hx : x ∈ regionCube d B \ interior (regionCube d B)) : eval x (cubeWeight d B) = 0 := by
  obtain ⟨hi, ho⟩ := hx
  obtain ⟨i, h⟩ := not_forall.mp (mt (cube_interior_iff x B).mpr ho)
  have he : x i = -B ∨ x i = B := by
    have h₁ := hi.1 i
    have h₂ := hi.2 i
    dsimp at h₁ h₂
    rcases not_and_or.mp h with h | h
    · exact Or.inl (le_antisymm (le_of_not_gt h) h₁)
    · exact Or.inr (le_antisymm h₂ (le_of_not_gt h))
  simp only [cubeWeight, map_prod, map_sub, eval_C, map_pow, eval_X]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases he with he | he <;> simp [he]

private theorem totalDegree_cubeWeight (d : ℕ) (B : ℝ) : (cubeWeight d B).totalDegree ≤ 2 * d := by
  refine (totalDegree_finsetProd ..).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, (2 : ℕ) := Finset.sum_le_sum fun i _ ↦
      (totalDegree_sub (C (B ^ 2)) (X i ^ 2)).trans (by simp only [totalDegree_C, totalDegree_X_pow, zero_le, max_eq_right, le_rfl])
    _ = _ := by simp [mul_comm]

/-- A finite sample of distinct connected components of `{p > 0}` has size `O_d(D^d)` for
`D = p.totalDegree`. -/
theorem card_posComponent_representatives {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (S : Finset (Fin d → ℝ)) (hS : ∀ x ∈ S, 0 < eval x p)
    (hsep : Set.InjOn (connectedComponentIn {x | 0 < eval x p}) (S : Set (Fin d → ℝ))) :
    S.card ≤ (2 * (p.totalDegree + 2 * d) + 1) ^ d := by
  classical
  let B : ℝ := (∑ x ∈ S, ∑ i, |x i|) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hBx (x) (hx : x ∈ S) : x ∈ interior (regionCube d B) := by
    refine (cube_interior_iff x B).mpr fun i ↦ abs_lt.mp ?_
    have h₁ : |x i| ≤ ∑ j, |x j| := Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
    have h₂ : (∑ j, |x j|) ≤ ∑ x ∈ S, ∑ j, |x j| := Finset.single_le_sum (f := fun y : Fin d → ℝ ↦ ∑ j, |y j|) (fun y _ ↦ by positivity) hx
    exact (h₁.trans h₂).trans_lt (lt_add_one _)
  let q := p * cubeWeight d B
  have hqpos (x) (hx : x ∈ S) : 0 < eval x q := by
    rw [show eval x q = eval x p * eval x (cubeWeight d B) from map_mul _ _ _]
    exact mul_pos (hS x hx) (cubeWeight_pos B hB (hBx x hx))
  let b := 2 * (p.totalDegree + 2 * d) + 1
  let loss (x : Fin d → ℝ) := ((b : ℝ) + 1)⁻¹ * ∑ i : Fin d, x i ^ (b + 1)
  let r (x : Fin d → ℝ) := loss x / eval x q
  let A := (∑ x ∈ S, |r x|) + 1
  let h := diagPerturb (C A * q) b
  have hloss (x : Fin d → ℝ) : 0 ≤ loss x := by
    have he : Even (b + 1) := ⟨p.totalDegree + 2 * d + 1, by dsimp [b]; omega⟩
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ he.pow_nonneg (x i))
  have heval (x : Fin d → ℝ) : eval x h = A * eval x q - loss x := by simp [h, loss]
  have hhpos (x) (hx : x ∈ S) : 0 < eval x h := by
    rw [heval, sub_pos]
    apply (div_lt_iff₀ (hqpos x hx)).mp
    have hle := (le_abs_self (r x)).trans (Finset.single_le_sum (fun y _ ↦ abs_nonneg (r y)) hx)
    exact hle.trans_lt (lt_add_one _)
  have hex (x : S) : ∃ z ∈ connectedComponentIn {y | 0 < eval y p} x.val,
      IsLocalMax (fun y ↦ eval y h) z := by
    obtain ⟨z, hz, hmax⟩ := exists_isLocalMax_posComponent_cube (B := B)
      p.continuous_eval h.continuous_eval (hS x x.property) (hBx x x.property) (hhpos x x.property)
      (fun y _ hpy ↦ by simp [heval, q, hpy, hloss y])
      (fun y hy _ ↦ by simp [heval, q, cubeWeight_boundary B hy, hloss y])
    exact ⟨z, hz.1, hmax⟩
  choose z hz hmax using hex
  have hzinj : Injective z := by
    intro x y hxy
    apply Subtype.ext <| hsep x.property y.property ?_
    exact (connectedComponentIn_eq (hz x)).trans ((hxy ▸ connectedComponentIn_eq (hz y)).symm)
  let Z := Finset.univ.image z
  have hpdeg : (C A * q).totalDegree < b := by
    have h₁ := totalDegree_mul (C A) q
    have h₂ := totalDegree_mul p (cubeWeight d B)
    have h₃ := totalDegree_cubeWeight d B
    simp only [totalDegree_C, zero_add] at h₁
    change (C A * q).totalDegree < 2 * (p.totalDegree + 2 * d) + 1
    change q.totalDegree ≤ _ at h₂
    omega
  have hbound := card_localMax_diagPerturb (C A * q) hpdeg Z (fun y hy ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact hmax x)
  simpa [Z, Finset.card_image_of_injective _ hzinj, b] using hbound

/-- A finite set which samples each nonzero connected component at most once. -/
theorem card_nonzeroComponent_representatives {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (S : Finset (Fin d → ℝ)) (hS : ∀ x ∈ S, eval x p ≠ 0)
    (hsep : Set.InjOn (connectedComponentIn {x | eval x p ≠ 0}) (S : Set (Fin d → ℝ))) :
    S.card ≤ (4 * p.totalDegree + 4 * d + 1) ^ d := by
  have heq : {x | 0 < eval x (p ^ 2)} = {x | eval x p ≠ 0} := by ext; simp [sq_pos_iff]
  have h := card_posComponent_representatives (p ^ 2) S
    (fun x hx ↦ by rw [map_pow]; exact sq_pos_of_ne_zero (hS x hx)) (heq.symm ▸ hsep)
  refine h.trans (Nat.pow_le_pow_left ?_ _)
  have := totalDegree_pow p 2
  omega

private theorem totalDegree_affine_subst {d k : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (g : Fin d → MvPolynomial (Fin k) ℝ) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro t ht
  rw [aeval_monomial]
  refine (totalDegree_mul ..).trans ?_
  simp only [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd (s := t.support) (f := fun j ↦ g j ^ t j)).trans ?_
  refine (Finset.sum_le_sum fun j _ ↦ (totalDegree_pow (g j) (t j)).trans
    (by simpa using Nat.mul_le_mul_left (t j) (hg j) : _ ≤ t j)).trans (le_totalDegree ht)

private theorem eval_affine_subst {d k : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (g : Fin d → MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) :
    eval x (aeval g p) = eval (fun i ↦ eval x (g i)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

/-- Flat-crossing bound for affine polynomial parametrizations. `U` is the nonvanishing set of
`p`. Count among its components a representative family on the parametrized flat. -/
theorem card_flat_component_representatives {k d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (g : Fin d → MvPolynomial (Fin k) ℝ) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (S : Finset (Fin k → ℝ)) (hS : ∀ x ∈ S, eval (fun i ↦ eval x (g i)) p ≠ 0)
    (hsep : Set.InjOn (fun x ↦ connectedComponentIn {y | eval y p ≠ 0}
        (fun i ↦ eval x (g i))) (S : Set (Fin k → ℝ))) :
    S.card ≤ (4 * p.totalDegree + 4 * k + 1) ^ k := by
  let φ (x : Fin k → ℝ) (i : Fin d) := eval x (g i)
  let U := {x | eval x p ≠ 0}
  let V := {x | eval x (aeval g p) ≠ 0}
  have hφ : Continuous φ := continuous_pi fun i ↦ (g i).continuous_eval
  have hSU : ∀ x ∈ S, x ∈ V := fun x hx ↦ by simpa only [V, Set.mem_ofPred_eq, eval_affine_subst] using hS x hx
  have hφV : φ '' V ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩; simpa only [V, U, φ, Set.mem_ofPred_eq, eval_affine_subst] using hy
  have hmono (x) (hx : x ∈ S) : MapsTo φ (connectedComponentIn V x)
      (connectedComponentIn U (φ x)) :=
    (hφ.continuousOn.mapsTo_connectedComponentIn (hSU x hx)).mono_right (connectedComponentIn_mono _ hφV)
  have hbound := card_nonzeroComponent_representatives (aeval g p) S hSU (by
    intro x hx y hy hxy
    apply hsep hx hy
    apply connectedComponentIn_eq
    apply hmono x hx
    exact hxy ▸ mem_connectedComponentIn (hSU y hy))
  refine hbound.trans (Nat.pow_le_pow_left ?_ _)
  have := totalDegree_affine_subst p g hg
  omega

open Classical in
/-- The number of components of the complement of a degree-`D` polynomial visited by a finite
sample on an affine `k`-flat is `O_k((D+1)^k)` (without a general position assumption). -/
theorem card_flat_components {k d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (g : Fin d → MvPolynomial (Fin k) ℝ) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (S : Finset (Fin k → ℝ)) (hS : ∀ x ∈ S, eval (fun i ↦ eval x (g i)) p ≠ 0) :
    (S.image (fun x ↦ connectedComponentIn {y | eval y p ≠ 0} (fun i ↦ eval x (g i)))).card ≤
      (4 * p.totalDegree + 4 * k + 1) ^ k := by
  let f (x : Fin k → ℝ) := connectedComponentIn {y | eval y p ≠ 0} (fun i ↦ eval x (g i))
  let T := S.image f
  have hpre (c : T) : ∃ x ∈ S, f x = c.val := Finset.mem_image.mp c.property
  choose x hxs hxc using hpre
  let S' := Finset.univ.image x
  have hxs' : ∀ y ∈ S', y ∈ S := by
    rintro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy; exact hxs c
  have hinj : Injective x := fun a b e ↦ Subtype.ext ((hxc a).symm.trans ((congrArg f e).trans (hxc b)))
  have hf : Set.InjOn f (S' : Set (Fin k → ℝ)) := by
    intro a ha b hb e
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
    rw [hxc, hxc] at e
    exact congrArg x (Subtype.ext e)
  have H := card_flat_component_representatives p g hg S' (fun y hy ↦ hS y (hxs' y hy)) hf
  simpa [S', Finset.card_image_of_injective _ hinj] using H

end Erdos1083.Partition
