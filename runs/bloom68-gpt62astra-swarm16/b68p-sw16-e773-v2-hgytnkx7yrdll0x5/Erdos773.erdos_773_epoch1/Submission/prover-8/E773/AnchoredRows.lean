import Submission.E773.FromTriadsCross
import Submission.E773.AnchorLock
import Submission.E773.TwoCols

/-! # From separated phases to the reciprocal reading in the original column fibers -/
noncomputable section
namespace E773.AnchoredRows
open Finset Reciprocal FromTriadsCross

/-- Thin a boxed column family, paying one fixed factor in the inverse density. -/
theorem dense_fibers {S : Finset ℤ} {Y D : ℕ} (hY : 0 < Y) (hS : S.card ≤ 2*Y)
    (v : ℤ → ℕ) (hv : ∀ n ∈ S, v n ≤ 2*Y) (hd : Y^2 ≤ D*∑ n ∈ S, v n) :
    ∃ R ⊆ S, Y ≤ (4*D)*R.card ∧ ∀ n ∈ R, Y ≤ (4*D)*v n := by
  classical
  let R := S.filter fun n => Y ≤ (4*D)*v n
  have hmem : ∀ n ∈ R, Y ≤ (4*D)*v n := fun _ h => (mem_filter.mp h).2
  refine ⟨R,filter_subset ..,?_,hmem⟩
  have hs' : ∑ n ∈ S, ((4*D)*v n) ≤ ∑ n ∈ S, ((if n ∈ R then (4*D)*(2*Y) else 0)+Y) := by
    apply sum_le_sum; intro n hn
    by_cases h : n ∈ R
    · simp only [if_pos h]; exact (Nat.mul_le_mul_left _ (hv n hn)).trans (Nat.le_add_right ..)
    · have h' : ¬ Y ≤ (4*D)*v n := fun hi => h (mem_filter.mpr ⟨hn,hi⟩)
      simp only [if_neg h, zero_add]; omega
  have hef : S.filter (fun n => n ∈ R) = R := by
    ext n; exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  rw [sum_add_distrib,←sum_filter,hef] at hs'
  simp only [sum_const, smul_eq_mul,←Finset.mul_sum] at hs'
  have hbound : Y*Y ≤ Y*((4*D)*R.card) := by
    nlinarith only [hs',Nat.mul_le_mul_right Y hS,Nat.mul_le_mul_left 4 hd]
  exact Nat.le_of_mul_le_mul_left hbound hY

/-- The first number dominates the row inverse density, reciprocal gaps, gcd and
cross tolerance after the two common columns have been chosen. -/
def lockCost (K : ℕ) : ℕ := (9216*(crossCost K)^2)^4
/-- A single loss simultaneously bounds all densities, the small denominator,
and the final reciprocal reading error. -/
def rowCost (K : ℕ) : ℕ := 4096 * lockCost K ^ 10

private lemma costs {K : ℕ} (hK : 0 < K) :
    512*(crossCost K)^2 ≤ lockCost K ∧ (32*crossCost K)^2 ≤ lockCost K ∧
    8*FromTriads.cost K ≤ lockCost K ∧ crossCost K ≤ lockCost K ∧
    128*(crossCost K)^2 ≤ lockCost K := by
  let J := crossCost K
  let R := FromTriads.cost K
  have hR : 0 < R := FromTriads.cost_pos hK
  have hJ : 1 ≤ J := crossCost_pos hK
  have hstep : 9216*J^2 ≤ lockCost K := Nat.le_self_pow (by decide : 4 ≠ 0) _
  have hh : J ≤ J^2 := Nat.le_self_pow (by decide) _
  have hr : 8*R ≤ J := by
    change 8*FromTriads.cost K ≤ 8*FromTriads.cost K*(4*FromTriads.cost K)^4
    apply Nat.le_mul_of_pos_right; positivity
  change 512*J^2 ≤ _ ∧ (32*J)^2 ≤ _ ∧ 8*R ≤ _ ∧ J ≤ _ ∧ 128*J^2 ≤ _
  refine ⟨le_trans ?_ hstep,le_trans ?_ hstep,hr.trans (hh.trans (le_trans ?_ hstep)),
    hh.trans (le_trans ?_ hstep),le_trans ?_ hstep⟩ <;> nlinarith only [Nat.zero_le (J^2)]

/-- `γ` from the two-anchor lock is common to all rows. The column-dependent
frequencies below are in the very same (unquotiented) chart as the original peaks. -/
abbrev Rows (Y K : ℕ) (S : Finset ℤ) (G : Finset (ℤ×ℤ)) (u : ℤ → ℤ → ℝ) : Prop :=
  ∃ Q : ℕ, 0 < Q ∧ Q ≤ rowCost K ∧ ∃ R ⊆ S, Y ≤ rowCost K * R.card ∧
      ∃ (V : ℤ → Finset ℤ) (θ β : ℤ → ℝ), ∀ n ∈ R, Y ≤ rowCost K * (V n).card ∧
        ∀ m ∈ V n, (m,n) ∈ G ∧ AlmostInt ((rowCost K : ℝ)*Y/rootN Y)
          ((Q:ℝ)*m*(((m:ℝ)*n*u m n)-(m:ℝ)*θ n)-β n)

set_option maxHeartbeats 1000000 in
/-- The exact propagation of the locked row readings back onto the original
incidence graph. Each resulting heavy frequency is `m n u`, with no division
or lifting by the variable `m`. -/
theorem of_crossed {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ×ℤ)} {u : ℤ → ℤ → ℝ}
    (hY : 8*lockCost K ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y)
    (hS : S ⊆ Icc (0:ℤ) Y) (hG : G ⊆ M ×ˢ S) (hcross : Crossed Y K M S G u) : Rows Y K S G u := by
  classical
  let J := crossCost K
  let R := FromTriads.cost K
  let L := lockCost K
  let N : ℝ := rootN Y
  have hJ : 0 < J := crossCost_pos hK
  obtain ⟨h512,hgap,hR, hJL, h128⟩ := costs hK
  change 512*J^2 ≤ L at h512
  change (32*J)^2 ≤ L at hgap
  change 8*R ≤ L at hR
  change J ≤ L at hJL
  change 128*J^2 ≤ L at h128
  have hL : 0 < L := hJ.trans_le hJL
  change 8*L ≤ Y at hY
  have hy : 0 < Y := by omega
  have hN : 0 < N := by dsimp [N,rootN]; positivity
  have hboxM := FromTriads.card_box hy hM
  have hboxS := FromTriads.card_box hy hS
  obtain ⟨E,hEG,_,A,B,C,D,hsep,m₀,hm₀,n₀,hn₀,T,hTE,hT,hdata⟩ := hcross
  obtain ⟨a,ha,b,hb,_,hya,_,hg,hcommon⟩ := TwoCols.select M S T hM hS
    (Subset.trans hTE (Subset.trans hEG hG)) hT hn₀ hJ (h512.trans (by omega))
  let V := TwoCols.commonRows M T a b
  have hVm : ∀ m ∈ V, m ∈ M := fun _ hm => (TwoCols.mem_commonRows.mp hm).1
  have hsub : V ⊆ Icc (0:ℤ) Y := fun _ hm => hM (hVm _ hm)
  have hx : ∀ n ∈ S, |((n^2-n₀^2:ℤ):ℝ)| ≤ (Y:ℝ)^2 := by
    intro n hn; simpa only [Int.cast_sub,Int.cast_pow] using abs_sq_sub_sq_le (hS hn) (hS hn₀)
  have hgap' : (Y:ℝ)^2 ≤ (L:ℝ)*|((a^2-n₀^2:ℤ):ℝ)| := by
    have hgapZ : (32*(J:ℤ))^2 ≤ L := by exact_mod_cast hgap
    exact_mod_cast hya.trans (mul_le_mul_of_nonneg_right hgapZ (abs_nonneg (a^2-n₀^2)))
  have hV : Y ≤ L*V.card := hcommon.trans (Nat.mul_le_mul_right _ h128)
  have hrad : 8*(Y:ℝ)^2*((R:ℝ)/N) ≤ (L:ℝ)*(Y:ℝ)^2/N := by
    calc
      _ = ((8*(R:ℝ))*(Y:ℝ)^2)/N := by ring
      _ ≤ _ := by gcongr; exact_mod_cast hR
  have hhit (n : ℤ) (m : ℤ) (hmn : (m,n) ∈ T) : AlmostInt ((L:ℝ)*(Y:ℝ)^2/N)
      (((n^2-n₀^2:ℤ):ℝ)*(A m-A m₀)-((m:ℝ)^2-(m₀:ℝ)^2)*(D n-D n₀)) := by
    have h : AlmostInt (8*(Y:ℝ)^2*((R:ℝ)/N)) _ := (hdata m n hmn).2.2
    simpa only [Int.cast_sub,Int.cast_pow] using h.mono hrad
  obtain ⟨Q,γ,hQ,hQL,hlock⟩ := lock_poly (A:=fun m => A m-A m₀) hL hY hV hsub (hM hm₀)
    (hx a ha) (hx b hb) hgap' hg (fun m hm => ⟨hhit a m (TwoCols.mem_commonRows.mp hm).2.1,
      hhit b m (TwoCols.mem_commonRows.mp hm).2.2⟩)
  let F (n : ℤ) := V.filter fun m => (m,n) ∈ E
  have hswap : ∑ m ∈ V, (S.filter fun n => (m,n) ∈ E).card = ∑ n ∈ S, (F n).card := by
    simp only [F, card_filter]; rw [sum_comm]
  have hsumV : V.card*Y ≤ J*∑ n ∈ S, (F n).card := by
    rw [←hswap,Finset.mul_sum,show V.card*Y = ∑ _m ∈ V, Y by simp]; apply sum_le_sum
    exact fun m hm => (hdata m a (TwoCols.mem_commonRows.mp hm).2.1).2.1
  have hedge : Y^2 ≤ (L*J)*∑ n ∈ S, (F n).card := by
    nlinarith only [Nat.mul_le_mul_right Y hV,Nat.mul_le_mul_left L hsumV]
  obtain ⟨S',hS',hcol,hF⟩ := dense_fibers hy hboxS (fun n => (F n).card)
    (fun n _ => (card_le_card (show F n ⊆ M from fun _ h => hVm _ (mem_filter.mp h).1)).trans hboxM) hedge
  have hL₁ : 1 ≤ L := hL
  have hL2 : L*L ≤ L^10 := (le_of_eq (by ring : L*L=L^2)).trans (Nat.pow_le_pow_right hL (by decide))
  have hC : 4*(L*J) ≤ rowCost K := calc
    _ ≤ 4*(L*L) := by gcongr
    _ ≤ 4096*L^10 := Nat.mul_le_mul (by decide) hL2
  have hQ₀ : Q ≤ rowCost K := hQL.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hL (by decide)))
  let θ (n : ℤ) := (n:ℝ)*γ/Q
  let β (n : ℤ) := (n:ℝ)*((Q:ℝ)*(B n+A m₀)-γ*(m₀:ℝ)^2)
  refine ⟨Q,hQ,hQ₀,S',hS',hcol.trans (Nat.mul_le_mul_right _ hC),F,θ,β,?_⟩
  intro n hn
  refine ⟨(hF n hn).trans (Nat.mul_le_mul_right _ hC),?_⟩
  intro m hm
  obtain ⟨hmV,hmE⟩ := mem_filter.mp hm
  refine ⟨hEG hmE,?_⟩
  have h₁ : AlmostInt ((R:ℝ)/N) ((m:ℝ)^2*u m n-A m-B n) := (hsep m n hmE).1
  have h₂ := ((h₁.zmul (Q:ℤ)).add (hlock m hmV)).zmul n
  have hQ' : (Q:ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hid : (n:ℝ)*((Q:ℤ)*((m:ℝ)^2*u m n-A m-B n)+
      ((Q:ℝ)*(A m-A m₀)-γ*((m:ℝ)^2-(m₀:ℝ)^2))) =
        (Q:ℝ)*m*(((m:ℝ)*n*u m n)-(m:ℝ)*θ n)-β n := by
    dsimp [θ,β]; push_cast; field_simp; ring
  rw [hid] at h₂
  have hnabs : |(n:ℝ)| ≤ Y := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hS (hS' hn)); exact_mod_cast abs_le.mpr ⟨by omega,h₂⟩
  have hR' : R ≤ L := by omega
  have hnum : Q*R+2048*L^10 ≤ rowCost K := by
    change _ ≤ 4096*L^10
    have ha := Nat.mul_le_mul hQL hR'
    change Q*R ≤ 64*L^5*L at ha
    have hb : L^6 ≤ L^10 := Nat.pow_le_pow_right hL (by decide)
    nlinarith only [ha,hb]
  apply h₂.mono
  simp only [Int.cast_natCast,Nat.abs_cast]
  calc
    _ ≤ (Y:ℝ)*((Q:ℝ)*((R:ℝ)/N)+(2048*(L:ℝ)^10)/N) := by gcongr
    _ = ((Q:ℝ)*R+2048*(L:ℝ)^10)*Y/N := by ring
    _ ≤ _ := by gcongr; exact_mod_cast hnum

end E773.AnchoredRows
