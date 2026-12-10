import Submission.NearMean
import Submission.ArchSupplement
import Submission.StreamCalibration

/-! # Weighted near rows in the mixed-radix stream

Our index family `T` contains ordered pairs of physical epochs; in this file
we use the first (smaller) half of the antidiagonal. Normalized masks on
a full period can therefore be tested against an antitone weight.
-/

namespace Erdos66.Stream.HalfRows

open Finset Erdos66 Erdos66.Stream
open scoped Classical

variable (C : Configuration)

/-- Left endpoint of the interval of possible first summands. -/
def lo (i j n : ℕ) := max (place C.B i) (n+1-place C.B (j+1))

/-- Right endpoint (excluded), including the cut to the first half. -/
def hi (i j n : ℕ) := min (n/2+1) (min (place C.B (i+1)) (n+1-place C.B j))

def row (i j n : ℕ) := Ico (lo C i j n) (hi C i j n)

theorem mem_row {i j n a : ℕ} : a ∈ row C i j n ↔
    a ≤ n/2 ∧ a ∈ C.cell i ∧ n-a ∈ C.cell j := by
  simp only [row,Configuration.cell,lo,hi,mem_Ico, max_le_iff,lt_min_iff]
  omega

noncomputable def pairs (i j n : ℕ) := (C.rawPairs i j n).filter (fun z ↦ z.1 ≤ z.2)

/-- The whole normalized probability mass on a half-row. -/
noncomputable def pairMass (p : Key → ℝ) (n : ℕ) (ij : ℕ×ℕ) : ℝ :=
  ∑ z ∈ pairs C ij.1 ij.2 n, p (C.key ij.1 z.1)*p (C.key ij.2 z.2)

/-- Any marked subset of raw half-representations; e.g. some shared slot ambiguous. -/
noncomputable def subMass (p : Key → ℝ) (mark : ℕ×ℕ → ℕ×ℕ → Prop) (n : ℕ) (ij : ℕ×ℕ) : ℝ :=
  ∑ z ∈ (pairs C ij.1 ij.2 n).filter (mark ij),
     p (C.key ij.1 z.1)*p (C.key ij.2 z.2)

theorem sum_pairs (i j n : ℕ) (f : ℕ×ℕ → ℝ) :
    ∑ z ∈ pairs C i j n, f z =
      ∑ a ∈ (row C i j n).filter (fun a ↦ C.accept i a ∧ C.accept j (n-a)), f (a,n-a) := by
  classical
  refine Finset.sum_bij (fun z _ ↦ z.1) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hr,hle⟩ := mem_filter.mp hz
    obtain ⟨hadd,ha,hb⟩ := Configuration.mem_rawPairs.mp hr
    obtain ⟨a,b⟩ := z
    change a+b=n at hadd
    change a ≤ b at hle
    have hnb : n-a=b := by omega
    exact mem_filter.mpr ⟨(mem_row C).mpr ⟨by simpa using (show a≤n/2 by omega),ha.1, hnb ▸ hb.1⟩,ha,hnb ▸ hb⟩
  · intro z hz v hv hEq
    have hz' := (Configuration.mem_rawPairs.mp (mem_filter.mp hz).1).1
    have hv' := (Configuration.mem_rawPairs.mp (mem_filter.mp hv).1).1
    exact Prod.ext hEq (by omega)
  · intro a ha
    obtain ⟨hr,ha,hb⟩ := mem_filter.mp ha
    have hhalf := ((mem_row C).mp hr).1
    exact ⟨(a,n-a),mem_filter.mpr ⟨Configuration.mem_rawPairs.mpr ⟨by simp; omega,ha,hb⟩,by simp;omega⟩,rfl⟩
  · intro z hz
    have hadd := (Configuration.mem_rawPairs.mp (mem_filter.mp hz).1).1
    have hb : n-z.1=z.2 := by omega
    simp [hb]

/-- `arc` product for an ordered representation, before its logarithmic factor. -/
noncomputable def kernel (n a : ℕ) : ℝ := Arch.arc a * Arch.arc (n-a)

theorem kernel_nonneg (n a : ℕ) : 0 ≤ kernel n a := mul_nonneg (Arch.arc_pos _).le (Arch.arc_pos _).le

noncomputable def baseline (T : Finset (ℕ×ℕ)) (n : ℕ) : ℝ :=
  ∑ ij ∈ T, ∑ a ∈ row C ij.1 ij.2 n, kernel n a

/-- Restrict to nonempty intervals so their left endpoints satisfy both cell conditions. -/
def nonemptyRows (T : Finset (ℕ×ℕ)) (n : ℕ) :=
  T.filter (fun ij ↦ lo C ij.1 ij.2 n < hi C ij.1 ij.2 n)

theorem rowsum_trim (T : Finset (ℕ×ℕ)) (n : ℕ) (f : ℕ×ℕ → ℕ → ℝ) :
    (∑ ij ∈ nonemptyRows C T n, ∑ a ∈ row C ij.1 ij.2 n, f ij a) =
     ∑ ij ∈ T, ∑ a ∈ row C ij.1 ij.2 n, f ij a := by
  apply Finset.sum_subset_zero_on_sdiff (Finset.filter_subset ..)
  · intro ij hij
    have hx := (mem_sdiff.mp hij).2
    have ht := (mem_sdiff.mp hij).1
    have hem : hi C ij.1 ij.2 n ≤ lo C ij.1 ij.2 n := by
      simpa [nonemptyRows,ht] using hx
    simp [row,Finset.Ico_eq_empty_of_le hem]
  · intros; rfl

private theorem kernel_step {n i j a : ℕ} (ha : a+1 < hi C i j n) :
    kernel n (a+1) ≤ kernel n a := by
  have hn : a+1 < n/2+1 := ha.trans_le (min_le_left ..)
  exact Arch.arc_pair_step (by omega)

/-- Actual mass before normalization equals a sum over left summands with their
(possibly identically zero) probability factor, useful for arbitrary marked subsets. -/
theorem subMass_div_eq (p : Key→ℝ) (mark : ℕ×ℕ→ℕ×ℕ→Prop) (n : ℕ) (ij : ℕ×ℕ) :
    subMass C p mark n ij / Real.log n =
      ∑ a ∈ row C ij.1 ij.2 n, (if C.accept ij.1 a ∧ C.accept ij.2 (n-a) ∧ mark ij (a,n-a)
        then p (C.key ij.1 a) * p (C.key ij.2 (n-a)) / Real.log n else 0) := by
  classical
  simp only [subMass, Finset.sum_filter, Finset.sum_div]
  rw [sum_pairs C, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs <;> simp_all

private theorem pairMass_eq (p : Key→ℝ) (n : ℕ) (ij : ℕ×ℕ) :
    pairMass C p n ij = subMass C p (fun _ _ ↦ True) n ij := by
  simp [pairMass,subMass]

/-- Sum of one-period endpoint costs of all nonempty near cells. -/
noncomputable def edgeCost (T : Finset (ℕ×ℕ)) (n : ℕ) (P : ℕ×ℕ → ℕ) : ℝ :=
  ∑ ij ∈ nonemptyRows C T n, (P ij:ℝ)*kernel n (lo C ij.1 ij.2 n)

/-- One uses this with `r` a uniform upper bound on the period divided by the target. -/
theorem edgeCost_le (T : Finset (ℕ×ℕ)) (n : ℕ) (P : ℕ×ℕ → ℕ) {r : ℝ}
    (hPeriod : ∀ ij ∈ nonemptyRows C T n,
        P ij ≤ lo C ij.1 ij.2 n ∧ (P ij:ℝ)/n ≤ r) :
    edgeCost C T n P ≤ T.card * (2*Real.sqrt r) := by
  calc edgeCost C T n P ≤ ∑ _ij ∈ nonemptyRows C T n, 2*Real.sqrt r := by
         apply Finset.sum_le_sum
         intro ij hij
         obtain ⟨hle, hfrac⟩ := hPeriod ij hij
         have hx := (Finset.mem_filter.mp hij).2
         have hh : lo C ij.1 ij.2 n ∈ row C ij.1 ij.2 n := Finset.mem_Ico.mpr ⟨le_rfl,hx⟩
         have hk := Arch.arc_unit_density (n:=n) hle ((mem_row C).mp hh).1
         change P ij*(Arch.arc _*Arch.arc _) ≤ _
         rw [←mul_assoc]
         exact hk.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrac) (by norm_num))
       _ ≤ _ := by
         simp only [sum_const, nsmul_eq_mul]
         gcongr
         unfold nonemptyRows
         exact Finset.filter_subset .. 

/-- The normalized actual probability factor of a raw pair differs from the
smooth `arc` product times its inverse density by a small relative error. -/
theorem pair_calibrated_abs (p : Key → ℝ) (D : ℕ → ℝ) {ε : ℝ} {n : ℕ}
    (hpos : 0 < Real.log n) (he : 0 ≤ ε) (he' : ε ≤ 1)
    {i j a : ℕ} (hD : 0 < D i) (hD' : 0 < D j)
    (hleft : (1-ε)*(D i*Arch.arc a*Real.sqrt (Real.log n)) ≤ p (C.key i a) ∧
         p (C.key i a) ≤ (1+ε)*(D i*Arch.arc a*Real.sqrt (Real.log n)))
    (hright : (1-ε)*(D j*Arch.arc (n-a)*Real.sqrt (Real.log n)) ≤ p (C.key j (n-a)) ∧
         p (C.key j (n-a)) ≤ (1+ε)*(D j*Arch.arc (n-a)*Real.sqrt (Real.log n))) :
    |p (C.key i a)*p (C.key j (n-a)) / Real.log n - kernel n a*(D i*D j)| ≤
       (3*ε)*(kernel n a*(D i*D j)) := by
  have h := StreamCal.normalize_pair hD hD' hpos (Arch.arc_pos _).le (Arch.arc_pos _).le
    he he' hleft hright
  change |p (C.key i a)*p (C.key j (n-a))/(D i*D j*Real.log n) - kernel n a| ≤ 3*ε*kernel n a at h
  have hid : (p (C.key i a)*p (C.key j (n-a))/(D i*D j*Real.log n) - kernel n a)*(D i*D j) =
    p (C.key i a)*p (C.key j (n-a))/Real.log n - kernel n a*(D i*D j) := by field_simp
  have hx := mul_le_mul_of_nonneg_right h (mul_nonneg hD.le hD'.le)
  rw [←hid,abs_mul,abs_of_pos (mul_pos hD hD')]
  exact hx.trans_eq (by ring)

/-- Deterministic approximation of the actual half-pair probability mass. A supplied
full-cycle test is only compared with the actual mask on the corresponding interval. -/
theorem pair_mean_compare (T : Finset (ℕ×ℕ)) (n : ℕ) (P : ℕ×ℕ→ℕ) (p : Key→ℝ)
    (D : ℕ → ℝ) (mask : ℕ×ℕ→ℕ→ℝ) {ε η : ℝ} (hη : 0 ≤ η)
    (hP : ∀ ij ∈ nonemptyRows C T n, 0 < P ij)
    (hper : ∀ ij ∈ nonemptyRows C T n, Function.Periodic (mask ij) (P ij))
    (hF0 : ∀ ij ∈ nonemptyRows C T n, ∀ a, 0 ≤ mask ij a)
    (hmean : ∀ ij ∈ nonemptyRows C T n, |(∑ a ∈ range (P ij), mask ij a)/ P ij - 1| ≤ ε)
    (hMask : ∀ ij ∈ nonemptyRows C T n, ∀ a ∈ row C ij.1 ij.2 n,
      mask ij a = if C.accept ij.1 a ∧ C.accept ij.2 (n-a) then D ij.1*D ij.2 else 0)
    (hCal : ∀ ij ∈ nonemptyRows C T n, ∀ a ∈ row C ij.1 ij.2 n,
      |p (C.key ij.1 a)*p (C.key ij.2 (n-a))/Real.log n - kernel n a*(D ij.1*D ij.2)| ≤
        η*(kernel n a*(D ij.1*D ij.2))) :
    |(∑ ij ∈ T, pairMass C p n ij)/Real.log n - baseline C T n| ≤
      (ε+η*(1+ε))*baseline C T n + (1+η)*(1+ε)*edgeCost C T n P := by
  let U : ℕ×ℕ→ℕ→ℝ := fun ij a ↦
    if C.accept ij.1 a ∧ C.accept ij.2 (n-a) then p (C.key ij.1 a)*p (C.key ij.2 (n-a))/Real.log n else 0
  have hU : (∑ ij ∈ T, pairMass C p n ij)/Real.log n =
      ∑ ij ∈ nonemptyRows C T n, ∑ a ∈ row C ij.1 ij.2 n,U ij a := by
    rw [rowsum_trim, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ij _
    rw [pairMass_eq,subMass_div_eq]
    simp [U]
  have hW : ∀ j, 0 ≤ kernel n j := kernel_nonneg _
  have hr := NearMean.rows_approx (nonemptyRows C T n) (fun ij ↦ lo C ij.1 ij.2 n)
    (fun ij ↦ hi C ij.1 ij.2 n) P (kernel n) mask U hη hW hP hper hF0
    (fun ij _ a _ ha ↦ kernel_step C ha) hmean (by
      intro ij hij a ha
      rw [hMask ij hij a ha]
      dsimp only [U]
      split_ifs
      · exact hCal ij hij a ha
      · simp)
  rw [hU]
  change |(∑ ij ∈ nonemptyRows C T n, ∑ a ∈ row C ij.1 ij.2 n, U ij a) -
        (∑ ij ∈ nonemptyRows C T n, ∑ a ∈ row C ij.1 ij.2 n, kernel n a)| ≤
        _ * (∑ ij ∈ nonemptyRows C T n, ∑ a ∈ row C ij.1 ij.2 n, kernel n a) +
          _*edgeCost C T n P at hr
  simpa only [rowsum_trim C T n (fun _ a ↦ kernel n a), baseline] using hr

/-- Parallel one-sided variant for the ambiguous part of the normalized mean. -/
theorem marked_mean_upper (T : Finset (ℕ×ℕ)) (n : ℕ) (P : ℕ×ℕ→ℕ) (p : Key→ℝ)
    (D : ℕ → ℝ) (mask : ℕ×ℕ→ℕ→ℝ) (mark : ℕ×ℕ→ℕ×ℕ→Prop) {δ c : ℝ}
    (hc : 0 ≤ c) (hP : ∀ ij ∈ nonemptyRows C T n, 0 < P ij)
    (hper : ∀ ij ∈ nonemptyRows C T n, Function.Periodic (mask ij) (P ij))
    (hF0 : ∀ ij ∈ nonemptyRows C T n, ∀ a, 0 ≤ mask ij a)
    (hmean : ∀ ij ∈ nonemptyRows C T n, (∑ a ∈ range (P ij), mask ij a)/P ij ≤ δ)
    (hMask : ∀ ij ∈ nonemptyRows C T n, ∀ a ∈ row C ij.1 ij.2 n,
      mask ij a = if C.accept ij.1 a ∧ C.accept ij.2 (n-a) ∧ mark ij (a,n-a)
        then D ij.1*D ij.2 else 0)
    (hCal : ∀ ij ∈ nonemptyRows C T n, ∀ a ∈ row C ij.1 ij.2 n,
      p (C.key ij.1 a)*p (C.key ij.2 (n-a))/Real.log n ≤ c*(kernel n a*(D ij.1*D ij.2))) :
    (∑ ij ∈ T, subMass C p mark n ij)/Real.log n ≤ c*δ*(baseline C T n + edgeCost C T n P) := by
  let U : ℕ×ℕ→ℕ→ℝ := fun ij a ↦
    if C.accept ij.1 a ∧ C.accept ij.2 (n-a) ∧ mark ij (a,n-a)
    then p (C.key ij.1 a)*p (C.key ij.2 (n-a))/Real.log n else 0
  have hU : (∑ ij ∈ T, subMass C p mark n ij)/Real.log n =
      ∑ ij ∈ nonemptyRows C T n, ∑ a ∈ row C ij.1 ij.2 n,U ij a := by
    rw [rowsum_trim,Finset.sum_div]
    exact Finset.sum_congr rfl (fun ij _ ↦ subMass_div_eq ..)
  have hr := NearMean.rows_upper (nonemptyRows C T n) (fun ij ↦ lo C ij.1 ij.2 n)
    (fun ij ↦ hi C ij.1 ij.2 n) P (kernel n) mask U hc (kernel_nonneg n) hP hper hF0
    (fun ij _ a _ ha ↦ kernel_step C ha) hmean (by
      intro ij hij a ha
      rw [hMask ij hij a ha]
      dsimp only [U]
      split_ifs
      · exact hCal ij hij a ha
      · simp)
  rw [hU]
  change _ ≤ c*δ*((∑ ij ∈ nonemptyRows C T n, ∑ a ∈ row C ij.1 ij.2 n, kernel n a)+edgeCost C T n P) at hr
  rwa [rowsum_trim] at hr

end Erdos66.Stream.HalfRows
