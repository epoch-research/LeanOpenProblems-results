import FormalConjecturesUtil
/-! # Quantitative near equality in the double Cauchy bound for books

For an oriented edge `i-j`, `w i j = (1 + number of heavy partners of i adjacent to j) / b`.
The estimates here are independent of the fiber size `b`.
-/
noncomputable section
open scoped BigOperators
namespace Erdos713.BookStability
variable {I J : Type*} [Fintype I]
/-- Real-valued size of the `i`th neighborhood. -/
def drow (s : I → Finset J) (i : I) : ℝ := (s i).card
/-- Sum over addressable entries of a sparse array. -/
def total (s : I → Finset J) (f : I → J → ℝ) : ℝ := ∑ i, ∑ j ∈ s i, f i j
/-- Sum of the row degrees. -/
def mass (s : I → Finset J) : ℝ := ∑ i, drow s i

@[simp] lemma total_const (s : I → Finset J) (c : ℝ) : total s (fun _ _ => c) = mass s * c := by
  simp only [total, Finset.sum_const, nsmul_eq_mul, mass, drow, Finset.sum_mul]
@[simp] lemma total_add (s : I → Finset J) (f g : I → J → ℝ) :
    total s (fun i j => f i j + g i j) = total s f + total s g := by simp only [total, Finset.sum_add_distrib]
@[simp] lemma total_sub (s : I → Finset J) (f g : I → J → ℝ) :
    total s (fun i j => f i j - g i j) = total s f - total s g := by simp only [total, Finset.sum_sub_distrib]
@[simp] lemma total_smul (s : I → Finset J) (c : ℝ) (f : I → J → ℝ) :
    total s (fun i j => c * f i j) = c * total s f := by simp only [total, Finset.mul_sum]
lemma total_mono {s : I → Finset J} {f g : I → J → ℝ}
    (h : ∀ i, ∀ j ∈ s i, f i j ≤ g i j) : total s f ≤ total s g := by
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => h i j hj
lemma total_nonneg {s : I → Finset J} {f : I → J → ℝ}
    (h : ∀ i, ∀ j ∈ s i, 0 ≤ f i j) : 0 ≤ total s f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => h i j hj

private lemma sq_sum (s : Finset J) (f : J → ℝ) :
    (∑ j ∈ s, f j)^2 ≤ (s.card : ℝ) * (∑ j ∈ s, (f j)^2) := by
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f)
private lemma at_s {z : ℝ} (hz : 0 < z) (hZ : z ≤ 2) :
    (z^2 - 1)^2 ≤ 18 * (1/z - 1 + (z^2-1)/2) := by
  have hu : (z+1)^2 ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hZ) (by linarith : 0 ≤ 4+z)]
  calc
    (z^2 - 1)^2 = (z-1)^2 * (z+1)^2 := by ring
    _ ≤ (z-1)^2 * 9 := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg (z - 1)]
private lemma tangent {w : ℝ} (hw : 0 < w) (hW : w ≤ 4) :
    (w-1)^2 ≤ 18 * (1/Real.sqrt w - 1 + (w-1)/2) := by
  convert at_s (Real.sqrt_pos.mpr hw) (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩) using 1 <;>
    rw [Real.sq_sqrt hw.le]
private lemma abs_weight {w : ℝ} (hw : 0 < w) :
    |1/Real.sqrt w-1| ≤ 1/Real.sqrt w-1 + 2*|w-1| := by
  let z := Real.sqrt w
  have hz : 0 < z := Real.sqrt_pos.mpr hw
  have h : z^2 = w := Real.sq_sqrt hw.le
  change |1/z-1| ≤ 1/z-1+2*|w-1|
  by_cases h₀ : z ≤ 1
  · rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hz).mpr (by simpa using h₀)))]
    linarith [abs_nonneg (w-1)]
  · have h₁ : 1 ≤ z := by linarith
    have h₂ : 1 ≤ w := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (by linarith : 0≤z+1)]
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hz).mpr (by simpa using h₁))),
        abs_of_nonneg (sub_nonneg.mpr h₂), ← h]
    field_simp
    nlinarith [mul_nonneg (by nlinarith [sq_nonneg (z-1)] : 0 ≤ z*z+z-1) (sub_nonneg.mpr h₁)]
/-- Normalized reciprocal-square-root at an entry. -/
def rf (w : I → J → ℝ) (i : I) (j : J) : ℝ := 1 / Real.sqrt (w i j)
/-- Row mass in the square-root weighting. -/
def rsum (s : I → Finset J) (w : I → J → ℝ) (i : I) : ℝ := ∑ j ∈ s i, rf w i j

private lemma energy (s : I → Finset J) (w : I → J → ℝ) (D a : ℝ)
    (hD : 0 < D) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : ∀ i, ∀ j ∈ s i, 0 < w i j ∧ w i j ≤ 4)
    (hlo : (1 - a^2) * (Fintype.card I : ℝ)*D ≤ mass s)
    (hhi : mass s ≤ (1 + a^2) * (Fintype.card I : ℝ)*D)
    (hwing : total s w ≤ (1 + a^2) * (Fintype.card I : ℝ)*D)
    (hrec : total s (fun i j => drow s i / w i j) ≤ (1+a^2)*(Fintype.card I : ℝ)*D^2) :
    (∀ i, drow s i ≤ 2*rsum s w i) ∧
    total s (rf w) ≤ (1+a^2)*(Fintype.card I : ℝ)*D ∧
    (∑ i, (rsum s w i - D)^2) ≤ 5*a^2*(Fintype.card I : ℝ)*D^2 ∧
    total s (fun i j => (w i j - 1)^2) ≤ 60*a^2*(Fintype.card I : ℝ)*D := by
  classical
  let n : ℝ := Fintype.card I
  let f := rf w
  let F := rsum s w
  have hn : 0 ≤ n := by dsimp [n]; positivity
  change (1-a^2)*n*D ≤ mass s at hlo
  change mass s ≤ (1+a^2)*n*D at hhi
  change total s w ≤ (1+a^2)*n*D at hwing
  change total s _ ≤ (1+a^2)*n*D^2 at hrec
  have hf_sq : ∀ i, ∀ j ∈ s i, (f i j)^2 = 1/w i j := by
    intro i j hj
    simp [f, rf, div_pow, Real.sq_sqrt (hw i j hj).1.le]
  have hfhalf : ∀ i, ∀ j ∈ s i, 1/2 ≤ f i j := by
    intro i j hj
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (hw i j hj).1)).mpr
    have hh : Real.sqrt (w i j) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [(hw i j hj).2]⟩
    linarith
  have hFdeg (i) : drow s i ≤ 2*F i := by
    have hh := Finset.sum_le_sum (fun j (hj : j∈s i) => hfhalf i j hj)
    change (s i).card ≤ 2*∑ j ∈ s i, f i j
    simp only [Finset.sum_const, nsmul_eq_mul] at hh
    linarith
  have hsq : ∑ i, (F i)^2 ≤ (1+a^2)*n*D^2 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hrec
    change (F i)^2 ≤ ∑ j ∈ s i, drow s i / w i j
    calc
      (F i)^2 ≤ drow s i * ∑ j ∈ s i, (f i j)^2 := sq_sum (s i) _
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [hf_sq i j hj]; ring
  have heq : (∑ i, (F i-D)^2) = (∑ i, (F i)^2) - (2*D)*(total s f) + n*D^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp_rw [show ∀ i, 2*F i*D = (2*D)*F i by intro; ring, ← Finset.mul_sum]
    rfl
  have hFu : total s f ≤ (1+a^2)*n*D := by
    have hh := (Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => (F i-D)^2) (fun i _ => sq_nonneg _))
    rw [heq] at hh
    apply le_of_mul_le_mul_left (a:=(2:ℝ)*D) _ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg a) hn) (sq_nonneg D)]
  have htan : total s (fun i j => (w i j-1)^2) ≤
      18 * total s f - 27 * mass s + 9 * total s w := by
    have h : total s (fun i j => (w i j - 1)^2) ≤ total s
        (fun i j => (18*f i j-27)+9*w i j) := total_mono fun i j hj => by
      calc _ ≤ 18 * (1/Real.sqrt (w i j) - 1 + (w i j - 1)/2) := tangent (hw i j hj).1 (hw i j hj).2
           _ = _ := by dsimp [f, rf]; ring
    simpa only [total_add, total_sub, total_smul, total_const, mul_comm _ (27:ℝ)] using h
  have htan0 : 0 ≤ total s (fun i j => (w i j-1)^2) := total_nonneg fun _ _ _ => sq_nonneg _
  have hFl : (1-2*a^2)*n*D ≤ total s f := by linarith
  have hFvar : (∑ i, (F i-D)^2) ≤ 5*a^2*n*D^2 := by
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hFl (show 0 ≤ 2 * D by positivity)]
  have hedge : total s (fun i j => (w i j - 1)^2) ≤ 60*a^2*n*D := by
    linarith [mul_nonneg (mul_nonneg (sq_nonneg a) hn) hD.le]
  exact ⟨hFdeg, hFu, hFvar, hedge⟩
/-- `w`: wing cardinality normalized by the putative fiber size; `D`: the putative common
degree. The reciprocal-square-root bound forces concentration on edges, uniformly as the
fiber size tends to infinity. The last assertion weights each oriented edge by its root's
degree: it is the corresponding concentration along wedges. -/
theorem numeric_bounds (s : I → Finset J) (w : I → J → ℝ) (D a : ℝ)
    (hD : 0 < D) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : ∀ i, ∀ j ∈ s i, 0 < w i j ∧ w i j ≤ 4)
    (hlo : (1 - a^2) * (Fintype.card I : ℝ)*D ≤ mass s)
    (hhi : mass s ≤ (1 + a^2) * (Fintype.card I : ℝ)*D)
    (hwing : total s w ≤ (1 + a^2) * (Fintype.card I : ℝ)*D)
    (hrec : total s (fun i j => drow s i / w i j) ≤ (1+a^2)*(Fintype.card I : ℝ)*D^2) :
    total s (fun i j => (w i j - 1)^2) ≤ 60*a^2*(Fintype.card I : ℝ)*D ∧
    (∑ i, (drow s i-D)^2) ≤ 350*a*(Fintype.card I : ℝ)*D^2 ∧
    total s (fun i j => drow s i * (w i j - 1)^2) ≤ 13000*a*(Fintype.card I : ℝ)*D^2 := by
  classical
  obtain ⟨hFdeg, hFu,hFvar,hedge⟩ := energy s w D a hD ha ha' hw hlo hhi hwing hrec
  let n : ℝ := Fintype.card I
  let f := rf w
  let F := rsum s w
  have hn : 0 ≤ n := by dsimp [n]; positivity
  change (1-a^2)*n*D ≤ mass s at hlo
  change mass s ≤ (1+a^2)*n*D at hhi
  change total s f ≤ (1+a^2)*n*D at hFu
  change (∑ i, (F i-D)^2) ≤ 5*a^2*n*D^2 at hFvar
  change total s (fun i j => (w i j - 1)^2) ≤ 60*a^2*n*D at hedge
  change ∀ i, drow s i ≤ 2*F i at hFdeg
  have hsa : total s (fun i j => |w i j-1|) ≤ 32*a*n*D := by
    have h := total_mono (s:=s) (f:=fun i j => (2*a)*|w i j-1|) (g:=fun i j => (w i j-1)^2+a^2)
      (fun i j _ => by nlinarith [sq_nonneg (|w i j-1| - a), sq_abs (w i j-1)])
    simp only [total_smul, total_add, total_const] at h
    apply le_of_mul_le_mul_left (a:=2*a) _ (by positivity)
    have hb : mass s ≤ 2*n*D := by nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le ha' (n:=2)) hn) hD.le]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg a), mul_nonneg (mul_nonneg (sq_nonneg a) hn) hD.le]
  have hab : total s (fun i j => |f i j-1|) ≤ 67*a*n*D := by
    have h := total_mono (s:=s) (f:=fun i j => |f i j-1|)
        (g:= fun i j => (f i j - 1) + 2*|w i j-1|) (fun i j hj => abs_weight (hw i j hj).1)
    simp only [total_add, total_sub, total_smul, total_const, mul_one] at h
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' ha.le) hn) hD.le,
        mul_nonneg (mul_nonneg ha.le hn) hD.le]
  have hdF : ∑ i, |F i - drow s i| ≤ total s (fun i j => |f i j - 1|) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.abs_sum_le_sum_abs (fun j => f i j - 1) (s i)
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, F, rsum, f, drow] using h
  have hpt (i) : (drow s i-D)^2 ≤ 10*(F i-D)^2 + (4*D) * |F i-drow s i| := by
    have hd₀ : 0 ≤ drow s i := by dsimp [drow]; positivity
    have habs : |F i-drow s i| ≤ F i := abs_le.mpr ⟨by linarith [hFdeg i], by linarith⟩
    have haux : (drow s i-F i)^2 ≤ 4*(F i-D)^2+2*D*|F i-drow s i| := by
      by_cases h : F i ≤ 2*D
      · have hu := mul_le_mul_of_nonneg_right (habs.trans h) (abs_nonneg (F i-drow s i))
        nlinarith [sq_abs (F i-drow s i), sq_nonneg (F i-D)]
      · have hu := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ F i by linarith [hFdeg i])).mpr habs
        have hv := (sq_le_sq₀ (show 0 ≤ F i by linarith [hFdeg i]) (show 0 ≤ 2*(F i-D) by linarith)).mpr (show F i ≤ 2*(F i-D) by linarith)
        nlinarith [sq_abs (F i-drow s i), mul_nonneg hD.le (abs_nonneg (F i-drow s i))]
    nlinarith [sq_nonneg ((F i-D) - (drow s i-F i))]
  have hvar : ∑ i, (drow s i-D)^2 ≤ 350*a*n*D^2 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpt i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    nlinarith [mul_le_mul_of_nonneg_left (hdF.trans hab) (show 0 ≤ 4*D by positivity),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' ha.le) hn) (sq_nonneg D),
      mul_nonneg (mul_nonneg ha.le hn) (sq_nonneg D)]
  refine ⟨hedge, hvar, ?_⟩
  let r := fun i => ∑ j ∈ s i, (w i j - 1)^2
  have hb (i) : r i ≤ 9*drow s i := by
    calc
      r i ≤ ∑ _j ∈ s i, (9:ℝ) := Finset.sum_le_sum fun j hj => by
        have hx := hw i j hj
        nlinarith [mul_nonneg (show 0 ≤ 4-w i j by linarith [hx.2]) (show 0≤w i j+2 by linarith [hx.1])]
      _ = _ := by simp [drow, mul_comm]
  have hweighted (i) : drow s i * r i ≤ (2*D) * r i + 36 * (drow s i-D)^2 := by
    have h₀ : 0 ≤ drow s i := by dsimp [drow]; positivity
    have h₁ : 0 ≤ r i := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases h : drow s i ≤ 2*D
    · linarith [mul_le_mul_of_nonneg_right h h₁, sq_nonneg (drow s i - D)]
    · have hh := (sq_le_sq₀ h₀ (show 0 ≤ 2*(drow s i-D) by linarith)).mpr (show drow s i ≤ 2*(drow s i-D) by linarith)
      nlinarith [mul_le_mul_of_nonneg_left (hb i) h₀, mul_nonneg hD.le h₁]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hweighted i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  simp only [total, ← Finset.mul_sum]
  change ∑ i, drow s i * r i ≤ _
  change ∑ i, r i ≤ _ at hedge
  nlinarith [mul_le_mul_of_nonneg_left hedge (show 0 ≤ 2*D by positivity),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' ha.le) hn) (sq_nonneg D),
      mul_nonneg (mul_nonneg ha.le hn) (sq_nonneg D)]

end Erdos713.BookStability
