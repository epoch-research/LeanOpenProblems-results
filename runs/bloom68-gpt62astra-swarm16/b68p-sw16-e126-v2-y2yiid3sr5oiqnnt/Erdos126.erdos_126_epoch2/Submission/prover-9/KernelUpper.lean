import Submission.FactorLogs
import Submission.Cut

/-! Upper bound for the total signed congruence energy using prime factorization. -/

noncomputable section
namespace Erdos126.Poly

private lemma ker_eq_of_lt {p M x y : ℕ} (hp : p.Prime) (hxy : x < y) (hy : y ≤ M) :
    ker p M x y = wt p (y-x) - wt p (x+y) := by
  simp only [ker, lev, Nat.modEq_iff_dvd' hxy.le, Finset.sum_sub_distrib, sub_mul]
  rw [dvdlevel_eq p M (y-x) hp (by omega) (by omega),
      dvdlevel_eq p M (x+y) hp (by omega) (by omega)]

private lemma sum_ker_of_lt (S : Finset ℕ) {M x y : ℕ} (hxy : x<y) (hy : y≤M)
    (hS : ∀ p∈S, p.Prime) (hs : (x+y).primeFactors ⊆ S) :
    ∑ p∈S, ker p M x y ≤ 0 := by
  calc
    ∑ p∈S, ker p M x y = ∑ p∈S, (wt p (y-x) - wt p (x+y)) :=
      Finset.sum_congr rfl (fun _ hp ↦ ker_eq_of_lt (hS _ hp) hxy hy)
    _ ≤ 0 := by
      rw [Finset.sum_sub_distrib, sub_nonpos, sum_wt_eq S _ (by omega) hs]
      apply (sum_wt_le _ _ (by omega)).trans
      exact Real.log_le_log (by exact_mod_cast Nat.sub_pos_of_lt hxy) (by exact_mod_cast (show y-x ≤ x+y by omega))

private lemma ker_comm (p M x y : ℕ) : ker p M x y = ker p M y x := by
  simp only [ker, lev, add_comm y x, show ∀ n : ℕ, Nat.ModEq n y x ↔ Nat.ModEq n x y from fun _ ↦ ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩]

private lemma ker_diag_le {p M : ℕ} (hp : p.Prime) (hm : 0<M) (x : ℕ) :
    ker p M x x ≤ ht M := by
  have hl (i : ℕ) : lev (p^(i+1)) x x ≤ 1 := by
    simp only [lev, Nat.ModEq.refl, if_true]
    split_ifs <;> norm_num
  calc
    ker p M x x ≤ (∑ _i ∈ Finset.range (cut p M), (1:ℝ))*Real.log p :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun i _ ↦ hl i)) (Real.log_natCast_nonneg p)
    _ ≤ ht M := by simpa using cut_mul_log_le p M hp hm

lemma energy_upper (B S : Finset ℕ) (M : ℕ) (hm : 0<M) (hB : ∀ b∈B, 0<b ∧ b≤M)
    (hS : ∀ p∈S, p.Prime) (hs : ∀ x∈B, ∀ y∈B, x≠y → (x+y).primeFactors ⊆ S) :
    ∑ p∈S, energy B p M ≤ (B.card:ℝ) * (S.card:ℝ) * ht M := by
  classical
  have hpair (x y : ℕ) (hx : x∈B) (hy : y∈B) :
      ∑ p∈S, ker p M x y ≤ if y=x then (S.card:ℝ)*ht M else 0 := by
    rcases lt_trichotomy x y with he|he|he
    · rw [if_neg he.ne']
      exact sum_ker_of_lt S he (hB _ hy).2 hS (hs _ hx _ hy he.ne)
    · subst y
      simp only [if_pos rfl]
      simpa using Finset.sum_le_sum (s := S) (fun p hp ↦ ker_diag_le (hS p hp) hm x)
    · rw [if_neg he.ne]
      simp_rw [ker_comm _ _ x y]
      exact sum_ker_of_lt S he (hB _ hx).2 hS (hs _ hy _ hx he.ne)
  calc
    ∑ p∈S, energy B p M = ∑ x∈B, ∑ y∈B, ∑ p∈S, ker p M x y := by
      simp only [energy]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ x∈B, ∑ y∈B, if y=x then (S.card:ℝ)*ht M else 0 :=
      Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpair x y hx hy
    _ = (B.card:ℝ)*(S.card:ℝ)*ht M := by
      simp [Finset.sum_ite_eq', mul_assoc]

end Erdos126.Poly
