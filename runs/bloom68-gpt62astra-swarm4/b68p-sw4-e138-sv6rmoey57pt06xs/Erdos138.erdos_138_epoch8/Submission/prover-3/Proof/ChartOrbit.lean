import Submission.Proof.ChartTraces
import Submission.Proof.ResonanceKernel

/-! Pair each internal digit frequency with a highly amplified copy. The
integer unwrapping lemma gives a slow signed track in the scaled digit phases.
Even a single outside slot then suffices for global affinity on the row. -/
namespace Erdos138.Bootstrap
open Finset GuideDetector FiberTransfer

abbrev chartDim (m : ℕ) := (m-1)+(m-1)

noncomputable def chartFreq (m M Λ R : ℕ) : Fin (chartDim m) → ℝ :=
  let β (i : Fin (m-1)) := 1/(R:ℝ)^(i.val+1)
  Fin.append β (fun i ↦ ((M*Λ:ℕ):ℝ)*β i)

noncomputable def chartPoint {n : ℕ} (α : Fin n → ℝ) (u : ℕ) : TorusN n :=
  fun i ↦ ((α i*(u:ℝ) : ℝ) : UnitAddCircle)

/-- Orbit readout on the unit circles coincides with the real grid definition
used to bound the skew language, with no exclusion of endpoints. -/
theorem chartGrid_row {n B : ℕ} (hB : 0 < B) (H : Box n B → Fin 2)
    (α : Fin n → ℝ) (a d j : ℕ) :
    gridColor hB H (chartPoint α a + j • chartPoint α d) = chartGrid hB H α (a+j*d) := by
  apply congrArg H; funext i
  have he : ((α i*((a+j*d:ℕ):ℝ) : ℝ) : UnitAddCircle) = chartPoint α a i + j • chartPoint α d i := by
    rw [show α i*((a+j*d:ℕ):ℝ) = α i*(a:ℝ)+(j:ℝ)*(α i*(d:ℝ)) by push_cast; ring,
      AddCircle.coe_add, ←nsmul_eq_mul, AddCircle.coe_nsmul]; rfl
  change cell hB (rep (chartPoint α a i + j • chartPoint α d i)) = _
  rw [←he,rep_coe]; apply Fin.ext; simp only [cell,add_zero,Int.fract_fract]

private theorem chart_return_coord {n q d : ℕ} {α : Fin n → ℝ} {s : ℝ}
    (hr : ‖q • chartPoint α d‖ ≤ s) (i : Fin n) :
    ∃ b : ℤ, |(q:ℝ)*(α i*(d:ℝ)) - b| ≤ s := by
  have h := (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hr)).mp hr i
  change ‖q • ((α i*(d:ℝ) : ℝ) : UnitAddCircle)‖ ≤ s at h
  rw [←AddCircle.coe_nsmul,nsmul_eq_mul,UnitAddCircle.norm_eq] at h
  exact ⟨_,h⟩

/-- A single common return in the `2*(m-1)`-torus supplies an integer drift in
EVERY scaled coordinate, with *total* travel at most the seam width. -/
theorem chart_slow {m M Λ R k q d D : ℕ} {ξ : ℝ}
    (hΛ : 0 < Λ) (hM : 0 < M) (hk : 0 < k) (hq : 0 < q) (hdiv : q ∣ Λ)
    (hlarge : 2*((M*Λ:ℕ):ℝ)*((D:ℝ)/k)<1) (hspan : (D:ℝ)/M ≤ ξ)
    (hret : (k:ℝ)*‖q • chartPoint (chartFreq m M Λ R) d‖ ≤ (D:ℝ)) :
    ∀ i : Fin (m-1), ∃ b : ℤ, (k:ℝ)*|chartAxis m Λ R d i-b| ≤ ξ := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hs : ‖q • chartPoint (chartFreq m M Λ R) d‖ ≤ (D:ℝ)/k :=
    (le_div_iff₀ hk').mpr (by rwa [mul_comm])
  intro i
  let v := (1/(R:ℝ)^(i.val+1))*(d:ℝ)
  obtain ⟨a,ha⟩ := chart_return_coord hs (i.castAdd (m-1))
  obtain ⟨b,hb⟩ := chart_return_coord hs (i.natAdd (m-1))
  simp only [chartFreq,Fin.append_left] at ha
  simp only [chartFreq,Fin.append_right] at hb
  have hb' : |((M*Λ:ℕ):ℝ)*((q:ℝ)*v)-b| ≤ (D:ℝ)/k := by
    convert hb using 2; dsimp [v]; ring
  obtain ⟨t,ht⟩ := paired_integer hq hΛ hM hdiv hlarge a b ha hb'
  have hv : chartAxis m Λ R d i = (Λ:ℝ)*v := by dsimp [chartAxis,v]; push_cast; ring
  refine ⟨t, ?_⟩; rw [hv]
  calc (k:ℝ)*|↑Λ*v-t| ≤ k*((D/k)/M) := mul_le_mul_of_nonneg_left ht hk'.le
       _ = (D:ℝ)/M := by field_simp
       _ ≤ _ := hspan

/-- Affinity on the full digit vector when at least one slot avoids every seam. -/
theorem chart_digits_affine {m Λ R k L a d : ℕ} {ξ : ℝ} (hR : 0 < R) (hsize : Λ*L < R^m)
    (hf : Fits L k a d) (t : Fin k) (hout : chartOutside m Λ R ξ (a+t.val*d) = true)
    (hs : ∀ i : Fin (m-1), ∃ b : ℤ, (k:ℝ)*|chartAxis m Λ R d i-b| ≤ ξ) :
    ∀ i ∈ range m, ∃ u v : ℤ, ∀ j : Fin k, dig (Λ*(a+j.val*d)) R i = u+(j.val:ℤ)*v := by
  have ho := (chartOutside_row m Λ R a t.val d ξ).mp hout
  have hlt (j : Fin k) : Λ*(a+j.val*d) < R^m :=
    (Nat.mul_le_mul_left _ (mem_Icc.mp (hf.2 j)).2).trans_lt hsize
  have hquot (i : ℕ) (him : i ≤ m) : ∃ A b : ℤ, ∀ j : Fin k,
      quotient (Λ*(a+j.val*d)) R i = A + (j.val:ℤ)*b := by
    by_cases h0 : i=0
    · subst i; refine ⟨(Λ:ℤ)*a,(Λ:ℤ)*d,fun j ↦ ?_⟩; rw [quotient,pow_zero,div_one,Int.floor_natCast]; push_cast; ring
    by_cases hm : i=m
    · subst i; refine ⟨0,0,fun j ↦ ?_⟩; simp only [mul_zero,add_zero,quotient]
      apply Int.floor_eq_zero_iff.mpr
      exact ⟨by positivity,(div_lt_one (pow_pos (by exact_mod_cast hR) _)).mpr (by exact_mod_cast hlt j)⟩
    let i' : Fin (m-1) := ⟨i-1,by omega⟩
    have he : i'.val+1=i := by dsimp [i']; omega
    obtain ⟨b,hb⟩ := hs i'
    have h := affine_floors_of_safe t.isLt b hb (ho i')
    refine ⟨⌊chartAxis m Λ R a i'⌋, b, fun j ↦ ?_⟩
    rw [←he]; change ⌊chartAxis m Λ R (a+j.val*d) i'⌋ = _
    rw [chartAxis_row]; exact h j j.isLt
  intro i hi; have him := mem_range.mp hi
  obtain ⟨u,v,h⟩ := hquot i him.le
  obtain ⟨u',v',h'⟩ := hquot (i+1) him
  refine ⟨u-(R:ℤ)*u',v-(R:ℤ)*v',fun j ↦ ?_⟩; rw [dig,h,h']; ring

end Erdos138.Bootstrap
