import Submission.Proof.Short127Period
import Submission.Proof.Short127Ram

/-! # The joint discrete correlation with separate modular and real obstructions -/
namespace Erdos970.Research.Short127
open Finset ClassSmooth126
open scoped ComplexConjugate Classical
noncomputable section

def arch (h : ℤ) (F : ℝ) (m k : ℕ) := (h:ℝ)*F/((m:ℝ)*k)
def freq (h : ℤ) (F : ℝ) (m k j : ℕ) := arch h F m k - arch h F m j

def entry {D : ℕ} [NeZero D] (N b l : ℕ) (h : ℤ) (F : ℝ) (m : ℕ) (c : ZMod D) (k v : ℕ) :=
  (maskChar (c*(k:ZMod D)⁻¹) v * wave (arch h F m k/v)) * weightAt N b l h m k v

private theorem wave_conj (x : ℝ) : conj (wave x) = wave (-x) := by
  unfold wave; rw [← Complex.exp_conj]; congr 1; simp; rw [Complex.conj_ofNat]; simp

private theorem mask_pair {D : ℕ} [NeZero D] (a b v : ZMod D) : maskChar a v * conj (maskChar b v) = maskChar (a-b) v := by
  by_cases hv : IsUnit v
  · simp only [maskChar,if_pos hv,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]; congr 1; ring
  · simp [maskChar,hv]

theorem entry_pair {D : ℕ} [NeZero D] (N b l P m k j i : ℕ) (h : ℤ) (F : ℝ) (c : ZMod D) :
    entry N b l h F m c k (P+i)*conj (entry N b l h F m c j (P+i)) =
      maskChar (c*(k:ZMod D)⁻¹-c*(j:ZMod D)⁻¹) ((P:ZMod D)+i) *
      (weights N b l h m k j P i * oscill P (freq h F m k j) i) := by
  simp only [entry,Nat.cast_add,map_mul,weights,oscill,freq]
  rw [← mask_pair,sub_div,sub_eq_add_neg,wave_add,← wave_conj]; ring

theorem freq_abs (h : ℤ) (F : ℝ) {m k j : ℕ} (mp : 0 < m) (kp : 0 < k) (jp : 0<j) :
    |freq h F m k j| = |(h:ℝ)| *|F| *(k.dist j:ℝ)/((m:ℝ)*k*j) := by
  have e : freq h F m k j = (h:ℝ)*F*((j:ℝ)-k)/((m:ℝ)*k*j) := by unfold freq arch; field_simp
  rw [e,abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0<(m:ℝ)*k*j)]; congr 2
  rcases le_total k j with hi|hi
  · rw [Nat.dist_eq_sub_of_le hi,Nat.cast_sub hi,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi))]
  · rw [Nat.dist_eq_sub_of_le_right hi,Nat.cast_sub hi,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hi)),neg_sub]

/-- Dimensionless remainder uniform for both branches. `Y` bounds `|freq|/P`.
The whole centered term, not just the phase error at a gridpoint, is charged. -/
def err (V Y : ℝ) (D P : ℕ) : ℝ := (1+V+8*Y)*(2*D)/P

/-- On an arbitrary composite modulus: two independent bounds for the very same
pair sum. The second is used only for a nonzero, resolved real frequency. -/
theorem correlation {D P m k j : ℕ} [NeZero D] (N b l : ℕ) (h : ℤ) (F : ℝ) (c : ZMod D) (cu : IsUnit c)
    (pp : 0<P) (mp : 0 < m) (kp : 0 < k) (jp : 0<j) (ck : k.Coprime D) (cj : j.Coprime D) (hn : h≠0)
    (hk : 2*|(h:ℝ)| ≤ (P:ℝ)*m*k) (hj : 2*|(h:ℝ)| ≤ (P:ℝ)*m*j) {Y : ℝ} (ub : |freq h F m k j|/P ≤ Y) :
    let A := freq h F m k j; let s := order D (k.dist j); let V := 2*lip N b l
    let Z := ‖∑ i ∈ range P, entry N b l h F m c k (P+i)*conj (entry N b l h F m c j (P+i))‖
    Z ≤ P*(err V Y D P + 1/(s:ℝ)) ∧ (A≠0 → 2*|A|≤(P:ℝ)^2 → Z ≤ P*(err V Y D P + 24*(1+V)*P/|A|)) := by
  let A := freq h F m k j; let s := order D (k.dist j); let V := 2*lip N b l
  let a := c*(k:ZMod D)⁻¹-c*(j:ZMod D)⁻¹; let μ := periodMean a
  let w := weights N b l h m k j P; let y := fun i => w i*oscill P A i
  let z := ∑ i ∈ range P, maskChar a ((P:ZMod D)+i)*y i
  have pn : 0<(P:ℝ) := Nat.cast_pos.mpr pp
  have vp : 0≤V := by dsimp [V,lip]; positivity
  have ⟨u,d⟩ := weights_bounds N b l pp mp kp jp hn hk hj
  have e := center_error pp (maskChar a) (mask_unit a) w vp u d A
  change ‖z-μ*∑ i ∈ range P, y i‖ ≤ _ at e
  have e' : ‖z-μ*∑ i ∈ range P, y i‖ ≤ P*err V Y D P := calc
    _ ≤ (1+V+8*(|A|/P))*(2*D) := e.trans_eq (by ring)
    _ ≤ (1+V+8*Y)*(2*D) := by gcongr
    _ = _ := by unfold err; field_simp
  have norm : ‖z‖ ≤ P*err V Y D P + ‖μ‖*‖∑ i ∈ range P, y i‖ := by
    have := norm_add_le (z-μ*∑ i ∈ range P, y i) (μ*∑ i ∈ range P, y i)
    rw [sub_add_cancel,norm_mul] at this; linarith only [this,e']
  have me : ‖μ‖≤1/(s:ℝ) := pair_mean c cu ck cj
  have mu1 : ‖μ‖≤1 := me.trans ((div_le_one (Nat.cast_pos.mpr (Nat.div_gcd_pos_of_pos_left _ (NeZero.pos D)))).mpr (by exact_mod_cast Nat.div_gcd_pos_of_pos_left (k.dist j) (NeZero.pos D)))
  dsimp only; simp_rw [entry_pair]; change ‖z‖ ≤ _ ∧ _
  constructor
  · have sy : ‖∑ i ∈ range P, y i‖≤P := (norm_sum_le_of_le _ (fun i _ => by simpa [y,oscill] using u i)).trans_eq (by simp)
    apply norm.trans; rw [mul_add]; exact add_le_add le_rfl ((mul_le_mul me sy (norm_nonneg _) (by positivity)).trans_eq (mul_comm ..))
  · intro an half; change ‖z‖ ≤ _; apply norm.trans; rw [mul_add]; apply add_le_add le_rfl
    apply (mul_le_of_le_one_left (norm_nonneg _) mu1).trans
    exact (smooth_osc pp w vp u d an half).trans_eq (by ring)

end
end Erdos970.Research.Short127
