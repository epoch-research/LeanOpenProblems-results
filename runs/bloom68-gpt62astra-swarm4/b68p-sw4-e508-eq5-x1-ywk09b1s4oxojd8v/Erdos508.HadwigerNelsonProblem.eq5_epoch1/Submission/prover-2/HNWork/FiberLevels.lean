import Submission.HNWork.GaussianDual

/-! # Observations and Haar-null graphs in the Gaussian tower -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal
namespace HNWork.GD
open HNWork.Dual HNWork.GaussianTower

private theorem precomp_inj_of_surj (f : B →+ B) (hf : Surjective f) : Injective (precomp f) := by
  intro x y h
  apply Subtype.ext; funext a
  obtain ⟨b,rfl⟩ := hf a
  exact congrArg (fun t : Y ↦ t.val b) h

theorem injective_V : Injective V := precomp_inj_of_surj _ vAut.surjective
theorem injective_W : Injective W := precomp_inj_of_surj _ wAut.surjective

theorem eval_iter_V (n : ℕ) (x : Y) (b : B) : (V^[n] x).val b = x.val (vAut^[n] b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply' V, iterate_succ_apply vAut]; exact ih _

private theorem base_mem_level (n : ℕ) (b : B0) : b.val ∈ Bn n := Bn_mono (Nat.zero_le n) (by simp)

private theorem exists_level_rep {n : ℕ} (z : B) (hz : z.val ∈ Bn n) :
    ∃ b : B0, vAut^[n] (incl b) = z := by
  induction n generalizing z with
  | zero => exact ⟨⟨_, by simpa using hz⟩, rfl⟩
  | succ n ih =>
    rw [← SetLike.mem_coe, ← v_image_Bn] at hz
    obtain ⟨u, hu, he⟩ := hz
    obtain ⟨b,hb⟩ := ih ⟨u, mem_B_iff.mpr ⟨_,hu⟩⟩ hu
    exact ⟨b, by rw [iterate_succ_apply', hb]; exact Subtype.ext he⟩

theorem eq_on_level {n : ℕ} {x y : Y} (h : P (V^[n] x) = P (V^[n] y)) (z : B)
    (hz : z.val ∈ Bn n) : x.val z = y.val z := by
  obtain ⟨b,rfl⟩ := exists_level_rep z hz
  rw [← eval_iter_V, ← eval_iter_V]; exact congrArg (fun t : Y0 ↦ t.val b) h

theorem refine_V (n : ℕ) (x y : Y) (h : P (V^[n] x) = P (V^[n] y)) : P x = P y :=
  Subtype.ext <| funext fun b ↦ eq_on_level h (incl b) (base_mem_level n b)

theorem separate_levels (x y : Y) (h : ∀ n : ℕ, P (V^[n] x) = P (V^[n] y)) : x = y := by
  apply Subtype.ext; funext z
  obtain ⟨n, hn⟩ := mem_B_iff.mp z.property
  exact eq_on_level (h n) z hn

theorem refine_W (x y : Y) (h : P (W x) = P (W y)) : P x = P y := by
  apply Subtype.ext; funext b
  let c : B0 := ⟨w⁻¹ * b.val, B0.mul_mem w_inv_mem b.property⟩
  have he : wAut (incl c) = incl b := Subtype.ext (mul_inv_cancel_left₀ w_ne_zero _)
  have hh := congrArg (fun t : Y0 ↦ t.val c) h
  change x.val (wAut (incl c)) = y.val (wAut (incl c)) at hh
  rw [he] at hh; exact hh

/-- A character of the tower trivial at level `n`, but not at level `n+1`.
Only character separation of a discrete quotient is used. -/
private theorem exists_level_character (n : ℕ) : ∃ (χ : Y) (z : B), z.val ∈ Bn (n+1) ∧
    χ.val z ≠ 0 ∧ ∀ b : B, b.val ∈ Bn n → χ.val b = 0 := by
  obtain ⟨a, ha, hna⟩ := Set.exists_of_ssubset (show (Bn n : Set ℂ) ⊂ Bn (n+1) from Bn_strictMono (Nat.lt_succ_self n))
  let H := (Bn n).comap B.toAddSubgroup.subtype
  let z : B := ⟨a, mem_B_iff.mpr ⟨_,ha⟩⟩
  let q : B →+ B ⧸ H := QuotientAddGroup.mk' H
  have hq : q z ≠ 0 := by exact fun e ↦ hna ((QuotientAddGroup.eq_zero_iff (N := H) z).mp e)
  obtain ⟨χ,hχ⟩ := exists_e_ne_one hq
  refine ⟨precomp q χ, z, ha, fun he ↦ hχ ?_, fun b hb ↦ ?_⟩
  · change (↑(AddCircle.toCircle (χ.val (q z))) : ℂ) = 1
    change χ.val (q z) = 0 at he; simp [he]
  · change χ.val (q b) = 0
    have : q b = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hb
    simpa only [this] using χ.property.1

/-- Haar assigns zero to any measurable partial section; this includes graphs
of measurable predictions, but does not require their construction. -/
theorem haar_null_of_injOn_P {A : Set Y} (hA : MeasurableSet A) (hi : InjOn P A) : haar B A = 0 := by
  choose χ z hz hn hk using exists_level_character
  have hP (n : ℕ) : P (χ n) = 0 := Subtype.ext (funext fun b ↦ hk n (incl b) (base_mem_level n b))
  have hχ : Injective χ := by
    suffices h : ∀ i j : ℕ, i < j → χ i ≠ χ j by
      intro i j he; exact le_antisymm (le_of_not_gt fun hji ↦ h j i hji he.symm) (le_of_not_gt fun hij ↦ h i j hij he)
    intro i j hij he
    exact hn i (he ▸ hk j (z i) (Bn_mono hij (hz i)))
  let S (n : ℕ) := (χ n + ·) ⁻¹' A
  have hs (n) : MeasurableSet (S n) := (measurable_const_add _) hA
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]; intro x hix hjx
    have he := hi hix hjx (by change P (χ i + x) = P (χ j + x); simp [hP])
    exact hij (hχ (add_right_cancel he))
  by_contra h0
  have ht := measure_iUnion (μ := haar B) hd hs
  simp only [S, measure_preimage_add, ENNReal.tsum_const_eq_top_of_ne_zero h0] at ht
  exact measure_ne_top _ _ ht

end HNWork.GD
