import FormalConjecturesUtil

/-!
# A filtered, finite-family version of the hypersurface Bézout inequality

Instead of invoking Hilbert polynomials, we compare the bounded-degree Hilbert functions
of one prime ideal and several incomparable primes containing its section. No purity,
regularity, geometric irreducibility or algebraic closure assumptions are needed here.
-/

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000

namespace Erdos1083.BezoutCut

open MvPolynomial Module

variable {σ k ι : Type*} [Fintype σ] [Field k] [Fintype ι]
local notation "R" => MvPolynomial σ k

/-- The slice of the affine coordinate ring represented in total degree at most `d`. -/
noncomputable def slice (I : Ideal R) (d : ℕ) : Submodule k (R ⧸ I) :=
  (restrictTotalDegree σ k d).map (Ideal.Quotient.mkₐ k I).toLinearMap

instance sliceFinite (I : Ideal R) (d : ℕ) : Module.Finite k (slice I d) := by
  unfold slice
  infer_instance

/-- The affine filtered Hilbert function. -/
noncomputable abbrev hilb (I : Ideal R) (d : ℕ) : ℕ := finrank k (slice I d)

private theorem lift_slice (J : Ideal R) (D : ℕ) :
    ∃ L : slice J D →ₗ[k] R, ∀ v, (L v).totalDegree ≤ D ∧
      Ideal.Quotient.mk J (L v) = v.val := by
  let W := restrictTotalDegree σ k D
  let q := (Ideal.Quotient.mkₐ k J).toLinearMap.domRestrict W
  let q' : W →ₗ[k] slice J D := q.codRestrict _ (fun v => ⟨v, v.property, rfl⟩)
  have hq' : Function.Surjective q' := by
    intro v
    obtain ⟨x, hx, hx'⟩ := v.property
    exact ⟨⟨x, hx⟩, Subtype.ext hx'⟩
  obtain ⟨S, hS⟩ := q'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq')
  refine ⟨W.subtype.comp S, fun v => ⟨(mem_restrictTotalDegree _ _ _).mp (S v).property, ?_⟩⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hS v)

/-- A single filtered growth step: the parent slice can be shifted up by multiplying by
`f`, and the children can simultaneously supply all their slice dimensions in the gap. -/
theorem hilb_step (I : Ideal R) [I.IsPrime] (J : ι → Ideal R) [∀ i, (J i).IsPrime]
    (hIJ : ∀ i, I ≤ J i) (f : R) (hf : f ∉ I) (hJf : ∀ i, f ∈ J i)
    (q : ι → R) (hsep : ∀ i, q i ∉ J i) (hside : ∀ i j, i ≠ j → q i ∈ J j)
    {e D d : ℕ} (he : f.totalDegree ≤ e)
    (hdeg : ∀ i, (q i).totalDegree + D ≤ d + e) :
    hilb I d + (∑ i, hilb (J i) D) ≤ hilb I (d+e) := by
  classical
  choose L hL using fun i => lift_slice (J i) D
  let V := (i : ι) → slice (J i) D
  let π := (Ideal.Quotient.mkₐ k I)
  let F : slice I d × V →ₗ[k] R ⧸ I :=
    ((LinearMap.mul k _ (π f)).comp ((slice I d).subtype.comp (LinearMap.fst _ _ _))) +
      ∑ i, (LinearMap.mul k _ (π (q i))).comp
        (π.toLinearMap.comp ((L i).comp ((LinearMap.proj i).comp (LinearMap.snd _ _ _))))
  have hF (x : slice I d × V) : F x = π f * x.1.val + ∑ i, π (q i) * π (L i (x.2 i)) := by
    simp [F, LinearMap.sum_apply]
  have hin : ∀ x, F x ∈ slice I (d+e) := by
    intro x
    rw [hF]
    apply Submodule.add_mem
    · obtain ⟨p, hp, hpx⟩ := x.1.property
      refine ⟨p * f, (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans
        (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).1 hp) he)), ?_⟩
      change π (p*f) = _
      rw [map_mul, mul_comm]
      exact congrArg (_ * ·) hpx
    · apply Submodule.sum_mem
      intro i _
      exact ⟨q i * L i (x.2 i), (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add_left (hL i (x.2 i)).1 _).trans (hdeg i))), map_mul π _ _⟩
  let F' : slice I d × V →ₗ[k] slice I (d+e) := F.codRestrict _ hin
  have hzero (x) (hx' : F' x = 0) : x = 0 := by
    have hx := congrArg Subtype.val hx'
    change F x = 0 at hx
    rw [hF] at hx
    have hV : x.2 = 0 := by
      funext i
      have hmod := congrArg (Ideal.Quotient.factorₐ k (hIJ i)) hx
      have hπ (p : R) : Ideal.Quotient.factorₐ k (hIJ i) (π p) = Ideal.Quotient.mk (J i) p := rfl
      simp only [map_add, map_mul, map_sum, map_zero, hπ,
        Ideal.Quotient.eq_zero_iff_mem.mpr (hJf i), zero_mul, zero_add] at hmod
      rw [Finset.sum_eq_single i (fun j _ hji => by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hside j i hji), zero_mul]) (by simp)] at hmod
      have hv := (mul_eq_zero.mp hmod).resolve_left (by simpa only [Ideal.Quotient.eq_zero_iff_mem] using hsep i)
      rw [(hL i (x.2 i)).2] at hv
      exact Subtype.ext hv
    have hq0 (i) : L i (x.2 i) = 0 := by rw [hV, Pi.zero_apply, map_zero]
    simp only [hq0, map_zero, mul_zero, Finset.sum_const_zero, add_zero] at hx
    have hfπ : π f ≠ 0 := fun H => hf (Ideal.Quotient.eq_zero_iff_mem.mp H)
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp hx).resolve_left hfπ)) hV
  have hinj : Function.Injective F' := by
    intro x y h
    apply sub_eq_zero.mp
    apply hzero
    exact (map_sub F' x y).trans (sub_eq_zero.mpr h)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  dsimp only [V] at h
  have hfrees (i) : Module.Free k (slice (J i) D) := by infer_instance
  have hfreeV : Module.Free k ((i : ι) → slice (J i) D) := by infer_instance
  rw [@Module.finrank_prod k (slice I d) ((i : ι) → slice (J i) D) _ _ _ _ _ _ _ _ _,
    Module.finrank_pi_fintype k (M := fun i => slice (J i) D)] at h
  exact h

omit [Fintype σ] in
private theorem exists_separators (J : ι → Ideal R) [∀ i, (J i).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ J i ≤ J j) :
    ∃ q : ι → R, (∀ i, q i ∉ J i) ∧ ∀ i j, i ≠ j → q i ∈ J j := by
  classical
  have h (i j : ι) : ∃ p : R, p ∉ J i ∧ (i ≠ j → p ∈ J j) := by
    by_cases hij : i = j
    · refine ⟨1, (inferInstance : (J i).IsPrime).one_notMem, ?_⟩
      exact fun h' => (h' hij).elim
    · obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (hincomp j i (Ne.symm hij))
      exact ⟨x, hx', fun _ => hx⟩
  choose p hn hm using h
  refine ⟨fun i => ∏ j, p i j, fun i hp => ?_, fun i j hij => ?_⟩
  · exact (Ideal.IsPrime.prod_mem_iff.mp hp).elim (fun j h => hn i j h.2)
  · exact (J j).prod_mem (Finset.mem_univ j) (hm i j hij)

/-- Additive shifts in the argument do not change a binomial's leading coefficient. -/
theorem leading_choose {A B C k : ℕ}
    (h : ∀ n, A * n.choose k ≤ B * (n+C).choose k) : A ≤ B := by
  have hpow (n : ℕ) : A*n^k ≤ B*(n+k+C)^k := by
    have hnf : n^k ≤ (n+k).descFactorial k :=
      (Nat.pow_le_pow_left (show n ≤ n+k+1-k by omega) k).trans
        (Nat.pow_sub_le_descFactorial _ _)
    calc
      _ ≤ A*(n+k).descFactorial k := Nat.mul_le_mul_left _ hnf
      _ ≤ B*(n+k+C).descFactorial k := by
        simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_left_comm] using
          Nat.mul_le_mul_left (k.factorial) (h (n+k))
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have hlim := (((tendsto_const_div_atTop_nhds_zero_nat ((k+C:ℕ) : ℝ)).const_add 1).pow k).const_mul
    (B : ℝ)
  have eqlim : (A:ℝ) ≤ (B:ℝ) := by
    apply ge_of_tendsto (f := fun n : ℕ => (B:ℝ)*(1 + (k+C:ℕ)/(n:ℝ))^k) (by simpa using hlim)
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hnat := hpow n
    have hreal : (A:ℝ) * (n:ℝ)^k ≤ (B:ℝ) * ((n:ℝ)+(k+C:ℕ))^k := by
      exact_mod_cast (by simpa only [Nat.add_assoc] using hnat : A*n^k ≤ B*(n+(k+C))^k)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hh : (1:ℝ) + (k+C:ℕ)/(n:ℝ) = ((n:ℝ)+(k+C:ℕ))/(n:ℝ) := by
      field_simp
    change (A:ℝ) ≤ B*(1 + (k+C:ℕ)/(n:ℝ))^k
    rw [hh, div_pow, ←mul_div_assoc]
    exact (le_div_iff₀ (pow_pos hn' _)).mpr hreal
  exact_mod_cast eqlim

/-- **Affine hypersurface Bézout for filtered degree estimates.**
`parentDegree` is any sharp Hilbert upper coefficient (usually the geometric degree), and
`childDegree i` is a lower coefficient (e.g. generic linear-projection field degree).
The children need only be incomparable prime ideals and need not exhaust the section.
Shifts of any size in the lower Hilbert bounds are allowed. -/
theorem degree_section_le (I : Ideal R) [I.IsPrime] (J : ι → Ideal R)
    [∀ i, (J i).IsPrime] (hIJ : ∀ i, I ≤ J i) (hincomp : ∀ i j, i ≠ j → ¬ J i ≤ J j)
    (f : R) (hf : f ∉ I) (hJf : ∀ i, f ∈ J i) {e r parentDegree : ℕ} (he : f.totalDegree ≤ e)
    (childDegree offset : ι → ℕ)
    (hparent : ∀ n, hilb I n ≤ parentDegree * (n+(r+1)).choose (r+1))
    (hchild : ∀ i n, childDegree i * (n+r).choose r ≤ hilb (J i) (n+offset i)) :
    (∑ i, childDegree i) ≤ e * parentDegree := by
  classical
  obtain ⟨q, hsep, hside⟩ := exists_separators J hincomp
  let T := ∑ i, offset i
  let C := T + ∑ i, (q i).totalDegree
  let A := ∑ i, childDegree i
  let W (n : ℕ) := ∑ k ∈ Finset.range e, hilb I (n+C+k)
  have step (n : ℕ) : hilb I (n+C) + A * (n+r).choose r ≤ hilb I (n+C+e) := by
    apply le_trans _ (hilb_step I J hIJ f hf hJf q hsep hside he (D := n+T) (d := n+C) ?_)
    · apply Nat.add_le_add_left
      dsimp only [A]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have hoff : offset i ≤ T := Finset.single_le_sum (fun j _ => Nat.zero_le (offset j))
        (Finset.mem_univ i)
      refine (hchild i n).trans (Submodule.finrank_mono (Submodule.map_mono ?_))
      intro p hp
      exact (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hp).trans
        (Nat.add_le_add_left hoff n))
    · intro i
      have hq : (q i).totalDegree ≤ ∑ i, (q i).totalDegree := Finset.single_le_sum
        (fun j _ => Nat.zero_le (q j).totalDegree) (Finset.mem_univ i)
      dsimp only [C]; omega
  have ws (n : ℕ) : W n + A*(n+r).choose r ≤ W (n+1) := by
    have window : W n + hilb I (n+C+e) = W (n+1) + hilb I (n+C) := by
      have h := (Finset.sum_range_succ (fun j => hilb I (n+C+j)) e).symm.trans
        (Finset.sum_range_succ' (fun j => hilb I (n+C+j)) e)
      simpa only [W, Nat.add_zero, Nat.add_right_comm n 1 C, Nat.add_assoc,
        Nat.add_comm 1] using h
    grind only [step n]
  have hw (n : ℕ) : A*(n+r).choose (r+1) ≤ W n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step' := ws n
      rw [show n+1+r = (n+r)+1 by omega, Nat.choose_succ_succ, Nat.mul_add, add_comm]
      exact (Nat.add_le_add_right ih _).trans step'
  have h := @leading_choose A (e*parentDegree) (C+e+(r+1)) (r+1)
  apply h
  intro n
  calc
    A * n.choose (r+1) ≤ A * (n+r).choose (r+1) := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    _ ≤ W n := hw n
    _ ≤ ∑ _j ∈ Finset.range e, parentDegree * (n+(C+e+(r+1))).choose (r+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hje := Finset.mem_range.mp hj
      exact (hparent (n+C+j)).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
    _ = _ := by simp [Nat.mul_assoc]

end Erdos1083.BezoutCut

#print axioms Erdos1083.BezoutCut.degree_section_le
