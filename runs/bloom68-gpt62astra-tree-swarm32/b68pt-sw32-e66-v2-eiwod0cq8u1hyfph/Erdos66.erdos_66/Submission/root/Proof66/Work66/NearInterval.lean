import Submission.Proof66.Work66.NearGeom
import Submission.Proof66.Work66.FreezeWeight
import Submission.Proof66.Work66.PeriodMean
/-! Quantitative comparison of nominal frozen weights and ordinary weights on a canonical near block. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Layout
open Finset E66.Weight
variable (L : Layout)

/-- Filtered nominal mass on a block: `r` is usually `1`, or a tag indicator. -/
def blockNom (w r : ℕ → ℝ) (i j n : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ q ∈ (L.nearPairs i j n).filter (fun q ↦ q.1 ∈ I), r q.1 *
    (w (L.cell i q.1 * L.M i) * L.P i) * (w (L.cell j q.2 * L.M j) * L.P j)

/-- Frozen-weight and within-period variation factors for the interval estimate. -/
def freezeFactor (D : ℕ) (A : ℝ) : ℝ := (1+2*D/A)^2
def varyFactor (P : ℕ) (A : ℝ) : ℝ := (1+P/A)^2

theorem blockNom_nonneg {w r : ℕ → ℝ} (hw : ∀ x, 0 ≤ w x) (hr : ∀ x, 0 ≤ r x) (i j n : ℕ) (I : Finset ℕ) :
    0 ≤ L.blockNom w r i j n I := sum_nonneg fun q _ ↦ by positivity [hr q.1,hw (L.cell i q.1 * L.M i),hw (L.cell j q.2 * L.M j)]

/-- Recover the original sum without restricting the first site. -/
theorem blockNom_full {i j n : ℕ} (hij : i ≤ j) (w r : ℕ → ℝ) :
    L.blockNom w r i j n (L.nearDomain i j n) = ∑ q ∈ L.nearPairs i j n, r q.1 *
      (w (L.cell i q.1 * L.M i) * L.P i) * (w (L.cell j q.2 * L.M j) * L.P j) := by
  classical
  rw [blockNom, filter_eq_self.mpr (fun q hq ↦ L.nearPairs_fst_memDomain hij hq)]

theorem blockNom_split {i j n : ℕ} (hij : i ≤ j) (w r : ℕ → ℝ) (B : ℕ) :
    L.blockNom w r i j n (L.nearDomain i j n) =
    L.blockNom w r i j n (L.nearSmall i j n B) + L.blockNom w r i j n (L.nearBulk i j n B) := by
  classical
  rw [L.blockNom_full hij]
  unfold blockNom
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hx := L.nearPairs_fst_memDomain hij hq
  rw [← L.nearDomain_union i j n B,mem_union] at hx
  obtain h|h := hx
  · simp [h, disjoint_left.mp (L.nearDomain_disjoint ..) h]
  · simp [h, disjoint_right.mp (L.nearDomain_disjoint ..) h]

open scoped Classical in
/-- Recover the nominal mass for a tagged bad (or good) subfamily. -/
theorem blockNom_indicator_full {i j n : ℕ} (hij : i ≤ j) (w r : ℕ → ℝ) (p : ℕ × ℕ → Prop)
    (hr : ∀ q ∈ L.nearPairs i j n, r q.1 = if p q then 1 else 0) :
    L.blockNom w r i j n (L.nearDomain i j n) =
    ∑ q ∈ (L.nearPairs i j n).filter p, (w (L.cell i q.1 * L.M i) * L.P i) * (w (L.cell j q.2 * L.M j) * L.P j) := by
  classical
  rw [L.blockNom_full hij, sum_filter]
  apply sum_congr rfl
  intro q hq
  rw [hr _ hq]
  split_ifs <;> simp

open scoped Classical in
theorem blockNom_eq {i j n : ℕ} (hij : i ≤ j) {I : Finset ℕ} (hI : I ⊆ L.nearDomain i j n)
    (b h r f : ℕ → ℝ) (hcal : ∀ x ∈ I, f x = if L.eligible i x ∧ L.eligible j (n-x)
      then (L.P i : ℝ) * L.P j * r x else 0) :
    L.blockNom (wt b h) r i j n I = ∑ x ∈ I, f x * frozen b h (L.M i) (L.M j) n x := by
  classical
  rw [blockNom, L.sum_nearPairs_on hij hI (fun x y ↦ r x *
    (wt b h (L.cell i x * L.M i) * L.P i) * (wt b h (L.cell j y * L.M j) * L.P j))]
  apply sum_congr rfl
  intro x hx
  rw [hcal x hx]
  split_ifs <;> simp only [frozen, snap, cell] <;> ring

open scoped Classical in
/-- A smooth periodic-weight bound, including its boundary term, also controls nominal
mass on any part of the near interval, with explicit calibration factors. -/
theorem blockNom_bounds_of_smooth {i j n P : ℕ} (hij : i ≤ j) {I : Finset ℕ}
    (hI : I ⊆ L.nearDomain i j n) {b h : ℕ → ℝ} (H : Control b h) (r f : ℕ → ℝ)
    (hcal : ∀ x ∈ I, f x = if L.eligible i x ∧ L.eligible j (n-x) then (L.P i:ℝ) * L.P j * r x else 0)
    (hf : ∀ x ∈ I, 0 ≤ f x) {A ρₗ ρᵤ U : ℝ} (hA : 0 < A) (hxA : ∀ x ∈ I, A ≤ x)
    (hsmooth : (varyFactor P A)⁻¹ * ρₗ * ((∑ x ∈ I, kern b h n x) - P*U) ≤ ∑ x ∈ I, f x * kern b h n x)
    (hsmooth' : (∑ x ∈ I, f x * kern b h n x) ≤ varyFactor P A * ρᵤ * (∑ x ∈ I, kern b h n x) + U*ρᵤ*P) :
    (freezeFactor (L.M j) A)⁻¹ * ((varyFactor P A)⁻¹ * ρₗ * ((∑ x ∈ I, kern b h n x) - P*U)) ≤
        L.blockNom (wt b h) r i j n I ∧
    L.blockNom (wt b h) r i j n I ≤ freezeFactor (L.M j) A *
      (varyFactor P A * ρᵤ * (∑ x ∈ I, kern b h n x) + U*ρᵤ*P) := by
  rw [L.blockNom_eq hij hI b h r f hcal]
  have hx (x) (hx : x ∈ I) := L.nearDomain_heights hij (hI hx)
  have hh := sum_frozen_bounds H hA (L.M_pos i) (L.M_pos j) (L.near_M_mono hij) le_rfl
    (I:=I) (n:=n) (fun x hx' ↦ ⟨hxA x hx', (hxA x hx').trans (by exact_mod_cast
      (L.nearDomain_ordered hij (hI hx')).le), (hx x hx').1.trans (hx x hx').2.1, (hx x hx').2.2⟩) f hf
  exact ⟨(mul_le_mul_of_nonneg_left hsmooth (by unfold freezeFactor; positivity)).trans hh.1,
    hh.2.trans (mul_le_mul_of_nonneg_left hsmooth' (by positivity))⟩

open Erdos66.Period

private theorem sumFrom_as_Ico (g : ℕ → ℝ) (s v : ℕ) :
    sumFrom g s (v-s) = ∑ x ∈ Ico s v, g x := (sum_Ico_eq_sum_range ..).symm

open scoped Classical in
/-- Per-interval nominal mean estimate. No endpoint ordering of `s,v` is required: a reversed
interval has length and sum zero. The correction is one incomplete period, not a supremum of
the masked weights. -/
theorem blockNom_period_bounds {i j n P s v : ℕ} (hij : i ≤ j)
    (hI : Ico s v ⊆ L.nearDomain i j n) {b h : ℕ → ℝ} (H : Control b h) (r f : ℕ → ℝ)
    (hcal : ∀ x ∈ Ico s v, f x = if L.eligible i x ∧ L.eligible j (n-x) then (L.P i:ℝ) * L.P j * r x else 0)
    (hf : ∀ x, 0 ≤ f x) (hP : 0 < P) (hper : Function.Periodic f P)
    {A ρₗ ρᵤ U : ℝ} (hA : 0 < A) (hxA : ∀ x ∈ Ico s v, A ≤ x) (hρₗ : 0 ≤ ρₗ) (hρᵤ : 0 ≤ ρᵤ)
    (hU : 0 ≤ U) (hbound : ∀ x ∈ Ico s v, kern b h n x ≤ U)
    (hmeanₗ : ρₗ * P ≤ ∑ x ∈ range P, f x) (hmeanᵤ : (∑ x ∈ range P, f x) ≤ ρᵤ * P) :
    (freezeFactor (L.M j) A)⁻¹ * ((varyFactor P A)⁻¹ * ρₗ * ((∑ x ∈ Ico s v, kern b h n x) - P*U)) ≤
        L.blockNom (wt b h) r i j n (Ico s v) ∧
    L.blockNom (wt b h) r i j n (Ico s v) ≤ freezeFactor (L.M j) A *
      (varyFactor P A * ρᵤ * (∑ x ∈ Ico s v, kern b h n x) + U*ρᵤ*P) := by
  have heq : Ico s (s+(v-s)) = Ico s v := by ext x; simp only [mem_Ico]; omega
  have hxA' (x) (hx : x ∈ Ico s (s+(v-s))) : A ≤ x ∧ A ≤ (n-x:ℕ) := by
    rw [heq] at hx
    exact ⟨hxA x hx,(hxA x hx).trans (by exact_mod_cast (L.nearDomain_ordered hij (hI hx)).le)⟩
  have hh := periodic_weight_bounds (f:=f) (w:=kern b h n) (s:=s) (n:=v-s)
    (l:=(varyFactor P A)⁻¹) (u:=varyFactor P A) hP hf hper (kernel_nonneg H n)
    (by unfold varyFactor; positivity) (by unfold varyFactor; positivity) hρₗ hρᵤ hU
    (by rwa [heq]) (by simpa only [sumFrom,zero_add] using hmeanₗ)
    (by simpa only [sumFrom,zero_add] using hmeanᵤ)
    (fun _ hx _ hy ↦ kernel_hclose H hA hxA' hx hy)
  simp_rw [sumFrom_as_Ico] at hh
  exact L.blockNom_bounds_of_smooth hij hI H r f hcal (fun x _ ↦ hf x) hA hxA hh.1 hh.2

open scoped Classical in
/-- Coarse upper bound down to `x = M j`. It is homogeneous in `ρ` and hence suitable for
arbitrarily rare (`ρ→0`) tagged bad classes. -/
theorem blockNom_upper_coarse {i j n s v : ℕ} (hij : i ≤ j) (hI : Ico s v ⊆ L.nearDomain i j n)
    {b h : ℕ → ℝ} (H : Control b h) (r f : ℕ → ℝ)
    (hcal : ∀ x ∈ Ico s v, f x = if L.eligible i x ∧ L.eligible j (n-x) then (L.P i:ℝ) * L.P j * r x else 0)
    (hf : ∀ x, 0 ≤ f x) (hper : Function.Periodic f (L.M j)) {ρ U : ℝ} (hρ : 0 ≤ ρ)
    (hU : 0 ≤ U) (hbound : ∀ x ∈ Ico s v, kern b h n x ≤ U)
    (hmean : (∑ x ∈ range (L.M j), f x) ≤ ρ * L.M j) :
    L.blockNom (wt b h) r i j n (Ico s v) ≤ 36*ρ*((∑ x ∈ Ico s v, kern b h n x) + L.M j*U) := by
  have hpos : (0:ℝ) < L.M j := by exact_mod_cast L.M_pos j
  have hh := (L.blockNom_period_bounds hij hI H r f hcal hf (L.M_pos j) hper
    (ρₗ:=0) hpos (fun _ hx ↦ by exact_mod_cast (L.nearDomain_heights hij (hI hx)).2.1)
    le_rfl hρ hU hbound (by simp [sum_nonneg fun x _ ↦ hf x]) hmean).2
  have hv : varyFactor (L.M j) (L.M j) = 4 := by norm_num [varyFactor,hpos.ne']
  have hfz : freezeFactor (L.M j) (L.M j) = 9 := by norm_num [freezeFactor,hpos.ne']
  rw [hv,hfz] at hh
  exact hh.trans <| by nlinarith [mul_nonneg (mul_nonneg hU hρ) hpos.le]

private theorem nominal_abs_bound {X S q e B : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hlo : ((1+2*q)^2)⁻¹ * (((1+q)^2)⁻¹ * (1-e) * (S-B)) ≤ X)
    (hhi : X ≤ (1+2*q)^2 * ((1+q)^2 * (1+e) * S + (1+e)*B)) :
    |X-S| ≤ (70*q+e)*S + 18*B := by
  let F := (1+2*q)^2
  let V := (1+q)^2
  let l := (1-e)/(F*V)
  have hq2 : q*q ≤ q := by nlinarith [mul_nonneg hq (sub_nonneg.2 hq')]
  have hF0 : 1 ≤ F := by dsimp [F]; nlinarith [sq_nonneg q]
  have hV0 : 1 ≤ V := by dsimp [V]; nlinarith [sq_nonneg q]
  have hF : F ≤ 1+8*q := by dsimp [F]; nlinarith
  have hV : V ≤ 1+3*q := by dsimp [V]; nlinarith
  have hp0 : 1 ≤ F*V := one_le_mul_of_one_le_of_one_le hF0 hV0
  have hp : F*V ≤ 1+35*q := by
    calc _ ≤ (1+8*q)*(1+3*q) := mul_le_mul hF hV (zero_le_one.trans hV0) (by positivity)
      _ ≤ _ := by nlinarith
  have hl : l ≤ 1 := (div_le_one (zero_lt_one.trans_le hp0)).2 (by linarith)
  have hdif : 1-l ≤ 35*q+e := calc
    1-l = (F*V-1+e)/(F*V) := by dsimp [l]; field_simp [ne_of_gt (zero_lt_one.trans_le hp0)]; ring
    _ ≤ F*V-1+e := div_le_self (by linarith) hp0
    _ ≤ _ := by linarith
  have hu : F*V*(1+e)-1 ≤ 70*q+e := by
    have hh := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1+e)
    nlinarith [mul_nonneg hq (sub_nonneg.2 he')]
  have hFB : F*(1+e) ≤ 18 := by
    have := mul_le_mul (show F ≤ 9 by linarith) (show 1+e ≤ 2 by linarith) (by positivity : 0 ≤ 1+e)
      (by norm_num : (0:ℝ)≤9)
    linarith
  change F⁻¹*(V⁻¹*(1-e)*(S-B)) ≤ X at hlo
  change X ≤ F*(V*(1+e)*S+(1+e)*B) at hhi
  have hlo' : l * (S-B) ≤ X := by simpa [l,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hlo
  rw [abs_sub_le_iff]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hu hS, mul_le_mul_of_nonneg_right hFB hB]
  · nlinarith [mul_le_mul_of_nonneg_right hdif hS, mul_le_mul_of_nonneg_right hl hB,
      mul_nonneg hq hS]

open scoped Classical in
/-- Bulk nominal-minus-baseline estimate with explicit relative and boundary losses.
Only used with `A ≥ M j`; thus no hidden constants depend on the layout. -/
theorem blockNom_error {i j n s v : ℕ} (hij : i ≤ j) (hI : Ico s v ⊆ L.nearDomain i j n)
    {b h : ℕ → ℝ} (H : Control b h) (r f : ℕ → ℝ)
    (hcal : ∀ x ∈ Ico s v, f x = if L.eligible i x ∧ L.eligible j (n-x) then (L.P i:ℝ) * L.P j * r x else 0)
    (hf : ∀ x, 0 ≤ f x) (hper : Function.Periodic f (L.M j)) {A e U : ℝ}
    (hA : 0 < A) (hMA : L.M j ≤ A) (hxA : ∀ x ∈ Ico s v, A ≤ x) (he : 0 ≤ e) (he' : e ≤ 1)
    (hU : 0 ≤ U) (hbound : ∀ x ∈ Ico s v, kern b h n x ≤ U)
    (hl : (1-e)*L.M j ≤ ∑ x ∈ range (L.M j), f x)
    (hu : (∑ x ∈ range (L.M j), f x) ≤ (1+e)*L.M j) :
    |L.blockNom (wt b h) r i j n (Ico s v) - ∑ x ∈ Ico s v, kern b h n x| ≤
      (70*(L.M j/A)+e)*(∑ x ∈ Ico s v, kern b h n x) + 18*(L.M j*U) := by
  have hh := L.blockNom_period_bounds hij hI H r f hcal hf (L.M_pos j) hper hA hxA
    (sub_nonneg.2 he') (by positivity) hU hbound hl hu
  refine nominal_abs_bound (sum_nonneg (fun x _ ↦ kernel_nonneg H n x)) (by positivity)
    (by positivity) ((div_le_one hA).2 hMA) he he' ?_ ?_
  · simpa only [freezeFactor,varyFactor,mul_div_assoc] using hh.1
  · simpa only [freezeFactor,varyFactor,mul_div_assoc, mul_assoc, mul_left_comm, mul_comm] using hh.2
end E66.Layout
