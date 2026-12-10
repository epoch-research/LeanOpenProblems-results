import Submission.Proof.TinyLink10
import Submission.Proof.MidRows1

/-!
# Signed compact anomalies from one positive raw-square surplus

The two excluded pieces are individually priced by L¹ bounds on the actual
coefficients. Good rows are retained with their true signs by `MidRows1`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Split10
open Finset Filter Frontier1 KernelCoeff1 MaskedBins1 BinKernel1 GridPrice1 Third10
open scoped Classical

abbrev Pair := ℕ × ℕ
abbrev bank (P : Finset ℕ) (R : ℕ) : Finset Pair := moduli P R ×ˢ moduli P R
noncomputable abbrev rows (W H : ℕ) (a : ℤ) : Finset ℤ :=
  (Ico a (a+H)).filter (fun x ↦ ∀ p ∈ W.primesLE, ¬(p:ℤ)∣x)
noncomputable abbrev cost (D : ℕ → ℝ) (E : ℝ) (b R N K : ℕ) (v : Pair) :=
  E*(clipped D (level b R v/N) + Tolerant1.tolerance K)/(lcmOf v:ℝ)

/-- Good bank supplied to the `MidRows1.Uniform` callback. No filtering on the sign. -/
noncomputable def good (P : Finset ℕ) (R b N K : ℕ) (D : ℕ→ℝ) (E M : ℝ) (Z : Finset ℤ) : Finset Pair :=
  (bank P R).filter (fun v ↦ level b R v < K*N ∧ |discrepancy Z M (lcmOf v)| ≤ cost D E b R N K v)

theorem mem_good {P : Finset ℕ} {R b N K : ℕ} {D : ℕ→ℝ} {E M : ℝ} {Z : Finset ℤ} {v : Pair} :
    v∈good P R b N K D E M Z ↔ v∈bank P R ∧ level b R v<K*N ∧ |discrepancy Z M (lcmOf v)|≤cost D E b R N K v :=
  mem_filter

/-- Compact unmollified row anomalies. A two-slot buffer handles signed floor endpoints. -/
noncomputable def bad (P : Finset ℕ) (R H b N K : ℕ) (D : ℕ→ℝ) (E M t : ℝ) (Z : Finset ℤ) : Finset Pair :=
  ((bank P R \ good P R b N K D E M Z).filter (fun v ↦ ¬((H:ℝ)/(lcmOf v:ℝ) ≤ t+2))).filter
    (fun v ↦ level b R v<K*N)

theorem mem_bad {P : Finset ℕ} {R H b N K : ℕ} {D : ℕ→ℝ} {E M t : ℝ} {Z : Finset ℤ} {v : Pair} :
    v∈bad P R H b N K D E M t Z ↔ v∈bank P R ∧ level b R v<K*N ∧ t+2<(H:ℝ)/(lcmOf v:ℝ) ∧
      cost D E b R N K v < |discrepancy Z M (lcmOf v)| := by
  constructor
  · intro h
    obtain ⟨hU,hl⟩ := mem_filter.mp h
    obtain ⟨hO,ht⟩ := mem_filter.mp hU
    obtain ⟨ha,hng⟩ := mem_sdiff.mp hO
    exact ⟨ha,hl,lt_of_not_ge ht,lt_of_not_ge (fun hc ↦ hng (mem_good.mpr ⟨ha,hl,hc⟩))⟩
  · rintro ⟨ha,hl,ht,hc⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,fun hg ↦
      hc.not_ge (mem_good.mp hg).2.2⟩,ht.not_ge⟩,hl⟩

/-- The complete outer-edge estimate expected from the logarithmically deep tail. -/
def FarInput : Prop := ∀ ε:ℝ, 0<ε → ∃ K₀ : ℕ, ∀ N:ℕ, 0<N → ∀ᶠ b:ℕ in atTop,
  let w := b^(500*N); let W := b^(1000*N)
  ∀ R H:ℕ, 2*(b:ℝ)^2≤Real.log R → Real.log R≤(W:ℝ)/b → R^2≤H →
    ∀P:Finset ℕ, (∀p∈P,p.Prime) → (∀p∈P,W<p) → ∀a:ℤ, ∀ S:Finset Pair,
    S⊆bank P R → (∀v∈S,N*K₀<level b R v) →
    (∑v∈S,|err (rows W H a) P R (H*fullV W) v|) ≤ ε*H*fullV w

/-- The compact sign ledger. All constants are fixed before the signed origin and row;
the profile `D` need not be independent of `b`. -/
def Compact : Prop := ∀ σ:ℝ, 0<σ → ∃c:ℝ, 0<c ∧ c<1 ∧ ∃K:ℕ, 499≤K ∧ ∀ N:ℕ, 0<N → ∀ᶠ b:ℕ in atTop,
  let w:=b^(500*N); let W:=b^(1000*N)
  ∀ R H:ℕ, 2*(b:ℝ)^2≤Real.log R → Real.log R≤(W:ℝ)/b → R^2≤H →
    ∀ P:Finset ℕ, (∀p∈P,p.Prime) → (∀p∈P,W<p) → ∀a:ℤ, ∀ D:ℕ→ℝ,
    let Z:=rows W H a; let M:ℝ:=H*fullV W; let E:ℝ:=H*fullV w
    σ*E < ∑v∈bank P R \ good P R b N K D E M Z,err Z P R M v →
      (σ/2)*E < ∑v∈bad P R H b N K D E M ((w:ℝ)^c) Z,err Z P R M v

theorem compact_of_far (far:FarInput) : Compact := by
  intro σ hσ
  have hε : 0<σ/4 := by positivity
  obtain ⟨c,hc,hc',htiny⟩ := TinyLink10.base_loss _ hε
  obtain ⟨j,hfar⟩ := far _ hε
  let K := max 499 (j+1)
  refine ⟨c,hc,hc',K,le_max_left ..,?_⟩
  intro N hN
  filter_upwards [htiny N hN,hfar N hN] with b ht hf
  intro w W R H hl hu hR P hp hr a D Z M E hbig
  let f (v : Pair) := err Z P R M v
  let O := bank P R \ good P R b N K D E M Z
  let tiny (v : Pair) := (H:ℝ)/(lcmOf v:ℝ) ≤ (w:ℝ)^c+2
  let T := O.filter tiny
  let U := O.filter (fun v ↦ ¬ tiny v)
  let B := U.filter (fun v ↦ level b R v<K*N)
  let F := U.filter (fun v ↦ ¬level b R v<K*N)
  have hT : T⊆bank P R := filter_subset .. |>.trans sdiff_subset
  have hU : U⊆bank P R := filter_subset .. |>.trans sdiff_subset
  have hF : F⊆bank P R := (filter_subset ..).trans hU
  have hf' (v : Pair) (hv : v∈F) : N*j < level b R v := by
    have ha : K*N ≤ level b R v := Nat.le_of_not_gt (mem_filter.mp hv).2
    have hj : j<K := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
    rw [Nat.mul_comm] at ha
    exact (Nat.mul_lt_mul_of_pos_left hj hN).trans_le ha
  have ht' : ∑v∈T,|f v| ≤ (σ/4)*H*fullV w :=
    ht R H hl hu hR P hp hr a T hT (fun v hv ↦ (mem_filter.mp hv).2)
  have hf'' : ∑v∈F,|f v| ≤ (σ/4)*H*fullV w := hf R H hl hu hR P hp hr a F hF hf'
  have hpart : ∑v∈T,f v + ∑v∈U,f v = ∑v∈O,f v := by
    exact sum_filter_add_sum_filter_not O tiny f
  have hpart' : ∑v∈B,f v + ∑v∈F,f v = ∑v∈U,f v := by
    exact sum_filter_add_sum_filter_not U _ f
  rw [mul_assoc] at ht' hf''
  have st : ∑v∈T,f v ≤ (σ/4)*E := (sum_le_sum (fun v _ ↦ le_abs_self (f v))).trans ht'
  have sf : ∑v∈F,f v ≤ (σ/4)*E := (sum_le_sum (fun v _ ↦ le_abs_self (f v))).trans hf''
  change σ*E < ∑v∈O,f v at hbig
  change σ/2*E < ∑v∈B,f v
  linarith only [st,sf,hbig,hpart,hpart']

#print axioms compact_of_far
end Erdos970.Split10
