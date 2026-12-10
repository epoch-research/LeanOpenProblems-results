import Submission.Proof.CoreChronology

/-! A finite product-space private-blocker sample. Tags 0 and 1 are the two
sampled physical roles; all other tags are unsampled. This implements the
role partition and sampling simultaneously, with exact Q_f=32(f+1)^2. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore.Sampling
open Finset
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

abbrev Tag (f : ℕ) := Fin (4*f+4)
def rho (f : ℕ) : ℝ := 1 / (4 * (f+1 : ℝ))
def Q (f : ℕ) : ℝ := 32 * (f+1 : ℝ)^2

def density (f : ℕ) (_s : V → Tag f) : ℝ := ∏ _v : V, rho f

def Keep (f : ℕ) (u c : V) (F : Finset V) (s : V → Tag f) : Prop :=
  s u = 0 ∧ s c = 1 ∧ ∀ v ∈ F, s v ≠ 0 ∧ s v ≠ 1

theorem rho_pos (f : ℕ) : 0 < rho f := by unfold rho; positivity
theorem rho_mul (f : ℕ) : (4*(f:ℝ)+4) * rho f = 1 := by
  unfold rho
  have hf : (4:ℝ) * (f+1) ≠ 0 := by positivity
  field_simp

theorem rho_le_quarter (f : ℕ) : rho f ≤ 1/4 := by
  have h := rho_mul f
  have h' := mul_nonneg (Nat.cast_nonneg f : (0:ℝ) ≤ f) (rho_pos f).le
  nlinarith

theorem density_nonneg (f : ℕ) (s : V → Tag f) : 0 ≤ density f s :=
  prod_nonneg (fun _ _ => (rho_pos f).le)

theorem sum_rho (f : ℕ) : (∑ _j : Tag f, rho f) = 1 := by
  simp only [sum_const,card_univ,Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact rho_mul f

theorem total_density (f : ℕ) : (∑ s : V → Tag f, density f s) = 1 := by
  unfold density
  rw [← Fintype.prod_sum (fun (_v : V) (_j : Tag f) => rho f)]
  simp only [sum_rho, prod_const_one]

def Allowed (f : ℕ) (u c : V) (F : Finset V) (v : V) (j : Tag f) : Prop :=
  (v = u → j = 0) ∧ (v = c → j = 1) ∧ (v ∈ F → j ≠ 0 ∧ j ≠ 1)

theorem keep_iff (f : ℕ) (u c : V) (F : Finset V) (s : V → Tag f) :
    Keep f u c F s ↔ ∀ v, Allowed f u c F v (s v) := by
  simp only [Keep,Allowed]
  constructor
  · rintro ⟨hu,hc,hF⟩ v
    exact ⟨fun h => h ▸ hu,fun h => h ▸ hc, hF v⟩
  · intro h
    exact ⟨(h u).1 rfl,(h c).2.1 rfl,fun v => (h v).2.2⟩

theorem indicator_product (f : ℕ) (u c : V) (F : Finset V) (s : V → Tag f) :
    (if Keep f u c F s then density f s else 0) =
      ∏ v, if Allowed f u c F v (s v) then rho f else 0 := by
  by_cases hk : Keep f u c F s
  · rw [if_pos hk]
    have ha := (keep_iff f u c F s).mp hk
    simp only [ha,if_true,density]
  · rw [if_neg hk]
    obtain ⟨v,hv⟩ := Classical.not_forall.mp (mt (keep_iff f u c F s).mpr hk)
    symm
    exact prod_eq_zero (mem_univ v) (by rw [if_neg hv])

theorem sum_avoid (f : ℕ) :
    (∑ j : Tag f, if j ≠ 0 ∧ j ≠ 1 then rho f else 0) = 1 - 2 * rho f := by
  have h01 : (0 : Tag f) ≠ 1 := by simp [Tag]
  have he (j : Tag f) : (if j ≠ 0 ∧ j ≠ 1 then rho f else 0) =
      rho f - (if j = 0 then rho f else 0) - (if j = 1 then rho f else 0) := by
    by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;> simp_all <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib,sum_rho]
  simp
  ring

theorem one_coordinate (f : ℕ) {u c : V} {F : Finset V}
    (huc : u ≠ c) (hu : u ∉ F) (hc : c ∉ F) (v : V) :
    (∑ j : Tag f, if Allowed f u c F v j then rho f else 0) =
      (if v = u then rho f else 1) * (if v = c then rho f else 1) *
      (if v ∈ F then 1-2*rho f else 1) := by
  by_cases hvu : v = u
  · subst v
    simp [Allowed,huc,hu]
  · by_cases hvc : v = c
    · subst v
      simp [Allowed,Ne.symm huc,hc]
    · by_cases hvF : v ∈ F
      · simp only [Allowed,hvu,hvc,hvF,false_implies,true_implies,true_and,if_true,if_false,one_mul]
        exact sum_avoid f
      · simp [Allowed,hvu,hvc,hvF,rho_mul]

theorem exact_probability (f : ℕ) {u c : V} {F : Finset V}
    (huc : u ≠ c) (hu : u ∉ F) (hc : c ∉ F) :
    (∑ s : V → Tag f, if Keep f u c F s then density f s else 0) =
      (rho f)^2 * (1-2*rho f)^F.card := by
  simp_rw [indicator_product]
  rw [← Fintype.prod_sum (fun (v : V) (j : Tag f) => if Allowed f u c F v j then rho f else 0)]
  simp_rw [one_coordinate f huc hu hc]
  rw [prod_mul_distrib,prod_mul_distrib]
  simp only [prod_ite_eq',mem_univ,if_true,prod_ite_mem_eq,prod_const]
  ring

theorem private_blocker_probability (f : ℕ) {u c : V} {F : Finset V}
    (huc : u ≠ c) (hu : u ∉ F) (hc : c ∉ F) (hF : F.card ≤ f) :
    1 / Q f ≤ ∑ s : V → Tag f, if Keep f u c F s then density f s else 0 := by
  rw [exact_probability f huc hu hc]
  have hρ := rho_pos f
  have hρ' := rho_le_quarter f
  have hb := one_add_mul_le_pow (a := -(2 * rho f)) (by linarith : -(2:ℝ) ≤ -(2 * rho f)) F.card
  have hc' : (F.card : ℝ) ≤ f := by exact_mod_cast hF
  have hmul := rho_mul f
  have hFρ := mul_le_mul_of_nonneg_right hc' hρ.le
  have hh : (1:ℝ)/2 ≤ (1-2*rho f)^F.card := by
    have hber : 1-(F.card:ℝ)*(2*rho f) ≤ (1-2*rho f)^F.card := by simpa only [sub_eq_add_neg,mul_neg] using hb
    nlinarith
  have he : 1 / Q f = (rho f)^2 * (1/2) := by
    unfold Q rho
    field_simp
    <;> ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

/-- Weighted averaging: the same sample is used for all charges. -/
theorem simultaneous_lower_bound {ι : Type*} [Fintype ι] (f : ℕ)
    (u c : ι → V) (F : ι → Finset V)
    (huc : ∀ i, u i ≠ c i) (hu : ∀ i, u i ∉ F i) (hc : ∀ i, c i ∉ F i)
    (hF : ∀ i, (F i).card ≤ f) :
    (Fintype.card ι : ℝ) / Q f ≤
      ∑ s : V → Tag f, density f s * ∑ i : ι, if Keep f (u i) (c i) (F i) s then (1:ℝ) else 0 := by
  have hs := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    private_blocker_probability f (huc i) (hu i) (hc i) (hF i))
  simp only [sum_const,nsmul_eq_mul,mul_one_div] at hs
  rw [sum_comm] at hs
  calc
    _ ≤ ∑ s : V → Tag f, ∑ i : ι, if Keep f (u i) (c i) (F i) s then density f s else 0 := by
      simpa only [card_univ] using hs
    _ = _ := by
      apply sum_congr rfl
      intro s _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      split_ifs <;> simp

end
end SquareCore.Sampling
