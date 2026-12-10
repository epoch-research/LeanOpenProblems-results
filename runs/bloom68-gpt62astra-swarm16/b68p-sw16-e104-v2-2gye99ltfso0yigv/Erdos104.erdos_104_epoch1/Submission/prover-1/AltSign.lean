import Submission.AltZero
noncomputable section
namespace Erdos104.AltSign
open Set MvPolynomial Function
attribute [local instance low] Classical.propDecidable
variable {σ τ : Type*}
private theorem decode {a t : ℝ} (h : a*((a*t^2)^2-1)=0) : a*t^2 = (SignType.sign a : ℝ) := by
  rcases mul_eq_zero.mp h with rfl | hh
  · simp
  rcases sq_eq_one_iff.mp (sub_eq_zero.mp hh) with eq | eq
  · have hpos : 0 < a := pos_of_mul_pos_left (by rw [eq]; norm_num) (sq_nonneg t)
    simp [hpos,eq]
  · have hneg : a < 0 := neg_of_mul_neg_left (by rw [eq]; norm_num) (sq_nonneg t)
    simp [hneg,eq]
private def witness (a : ℝ) := Real.sqrt (|a|⁻¹)
private theorem admits (a : ℝ) : a*((a*(witness a)^2)^2-1) = 0 := by
  rw [witness,Real.sq_sqrt (inv_nonneg.mpr (abs_nonneg a))]
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [abs_of_neg h, mul_inv_cancel₀ h.ne]
  · simp
  · simp [abs_of_pos h, mul_inv_cancel₀ h.ne']
private def tests (P : τ → AltZero.Poly σ) (j : τ) : AltZero.Poly (σ ⊕ τ) := rename Sum.inl (P j)
private def readout (P : τ → AltZero.Poly σ) (j : τ) := tests P j * (X (Sum.inr j))^2
private def residue (P : τ → AltZero.Poly σ) (j : τ) := tests P j * ((readout P j)^2-1)
private def wall [Fintype τ] (P : τ → AltZero.Poly σ) := ∑ j, residue P j ^2
private def lift (P : τ → AltZero.Poly σ) (x : σ → ℝ) : (σ ⊕ τ) → ℝ :=
  Sum.elim x (fun j => witness (eval x (P j)))
private def proj (x : (σ ⊕ τ) → ℝ) := x ∘ Sum.inl
private theorem proj_lift (P : τ → AltZero.Poly σ) (x : σ → ℝ) : proj (lift P x) = x := rfl
private theorem lifted [Fintype τ] (P : τ → AltZero.Poly σ) (x : σ → ℝ) : eval (lift P x) (wall P) = 0 := by
  simp only [wall,map_sum,map_pow, map_sub,map_one,map_mul,residue,readout,tests,eval_rename,eval_X, lift,Sum.elim_inr]
  change (∑ j, (eval x (P j) * ((eval x (P j) * witness (eval x (P j)) ^2)^2 - 1))^2) = 0
  simp only [admits, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
private theorem decomp [Fintype τ] (P : τ → AltZero.Poly σ) {y : (σ ⊕ τ) → ℝ} (hy : eval y (wall P)=0) (j : τ) :
    eval y (readout P j) = (SignType.sign (eval (proj y) (P j)) : ℝ) := by
  simp only [wall,map_sum,map_pow] at hy
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (eval y (residue P i))).mp hy j (Finset.mem_univ j)
  have h1 := sq_eq_zero_iff.mp h0
  simp only [residue,readout,tests,eval_rename,map_mul,map_pow,map_sub,eval_X,map_one] at h1 ⊢
  exact decode h1
private theorem degree [Fintype τ] (P : τ → AltZero.Poly σ) {D : ℕ} (hd : ∀ j, (P j).totalDegree ≤ D) :
    (wall P).totalDegree ≤ 6*D+8 := by
  apply totalDegree_finsetSum_le
  intro j _
  have h := (totalDegree_rename_le (Sum.inl : σ → (σ ⊕ τ)) (P j)).trans (hd j)
  change (tests P j).totalDegree ≤ D at h
  have r : (readout P j).totalDegree ≤ D+2 := (totalDegree_mul ..).trans (by rw [totalDegree_X_pow]; omega)
  have sub : ((readout P j)^2-1).totalDegree ≤ 2*(D+2) :=
    (totalDegree_sub_C_le ((readout P j)^2) 1).trans ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 r))
  have res := (totalDegree_mul (tests P j) ((readout P j)^2-1)).trans (Nat.add_le_add h sub)
  exact (totalDegree_pow (residue P j) 2).trans ((Nat.mul_le_mul_left 2 res).trans (by omega))
private theorem cast_inj : Injective (SignType.cast : SignType → ℝ) := by
  intro a b; cases a <;> cases b <;> norm_num [SignType.cast]
private def word (P : τ → AltZero.Poly σ) (x : σ → ℝ) (j : τ) := SignType.sign (eval x (P j))
private def region (P : τ → AltZero.Poly σ) (x : σ → ℝ) := connectedComponentIn {y | word P y = word P x} x
private theorem projects [Fintype τ] (P : τ → AltZero.Poly σ) (x : σ → ℝ) :
    MapsTo proj (connectedComponentIn {y | eval y (wall P)=0} (lift P x)) (region P x) := by
  let Z := {y | eval y (wall P)=0}
  let S := connectedComponentIn Z (lift P x)
  have hs : IsPreconnected S := isPreconnected_connectedComponentIn
  have mem : lift P x ∈ S := mem_connectedComponentIn (lifted P x)
  have closed_color {y} (hy : y ∈ S) : word P (proj y) = word P x := by
    funext j; apply cast_inj
    have hread {z} (hz : z ∈ S) := decomp P (connectedComponentIn_subset Z (lift P x) hz) j
    have hmem := hread mem
    rw [proj_lift] at hmem
    change (SignType.sign (eval (proj y) (P j)) : ℝ) = (SignType.sign (eval x (P j)) : ℝ)
    rw [← hread hy, ← hmem]
    exact hs.constant_of_mapsTo (Set.finite_range (SignType.cast : SignType → ℝ)).isDiscrete
      (readout P j).continuous_eval.continuousOn (fun _ hz => ⟨_,(hread hz).symm⟩) hy mem
  have hc : Continuous (@proj σ τ) := continuous_pi fun i => continuous_apply (Sum.inl i)
  have hp := hs.image proj hc.continuousOn
  have m : x ∈ proj '' S := ⟨_,mem,proj_lift P x⟩
  have sub : proj '' S ⊆ {y | word P y = word P x} := by rintro _ ⟨_,hy,rfl⟩; exact closed_color hy
  exact mapsTo_iff_image_subset.mpr (hp.subset_connectedComponentIn m sub)
theorem image_bound [Fintype σ] [Fintype τ] (P : τ → AltZero.Poly σ) (D : ℕ)
    (hd : ∀ j, (P j).totalDegree ≤ D) (A : Finset (σ → ℝ)) :
    (A.image fun x => connectedComponentIn {y | (fun j => SignType.sign (eval y (P j))) =
       (fun j => SignType.sign (eval x (P j)))} x).card ≤ (12*D+17)^(Fintype.card σ + Fintype.card τ) := by
  let V := A.image (region P)
  change V.card ≤ _
  have ex (u : V) : ∃ x, region P x = u.val := by
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp u.property; exact ⟨x,hx⟩
  choose a ha using ex
  let Z := {y | eval y (wall P)=0}
  have inj : Injective fun i => connectedComponentIn Z (lift P (a i)) := by
    intro i j h; change connectedComponentIn Z (lift P (a i)) = connectedComponentIn Z (lift P (a j)) at h
    have hm : lift P (a j) ∈ connectedComponentIn Z (lift P (a i)) := h ▸ mem_connectedComponentIn (lifted P (a j))
    have hj := projects P (a i) hm
    change a j ∈ region P (a i) at hj
    have e : word P (a j) = word P (a i) := connectedComponentIn_subset {y | word P y = word P (a i)} (a i) hj
    apply Subtype.ext; rw [← ha i,← ha j]; unfold region; rw [e,connectedComponentIn_eq hj]
  have out := AltZero.card_zero (wall P) _ (degree P hd) (fun i => lift P (a i)) (fun i => lifted P (a i)) inj
  simpa only [Fintype.card_coe, Fintype.card_sum, show 2*(6*D+8)+1 = 12*D+17 by omega] using out
end Erdos104.AltSign
