import Submission.CFSStrip
import Submission.CFSPortalDefs

/-! Simultaneous removal of outliers from the intercluster portal candidate sets. -/
namespace Erdos184.CFS

universe u

private lemma strip_numeric_bound (n k : ℕ) (hn : 1000^100 ≤ n)
    (hk : (k:ℝ) ≤ (n:ℝ)^(5/1000:ℝ)) :
    (n:ℝ)^(92/100:ℝ) + (⌈(n:ℝ)^(7/10:ℝ)⌉₊:ℝ)*(k*k:ℕ)*(1+Real.log (n^2:ℕ)) ≤
    (n:ℝ)^(99/100:ℝ) := by
  have hN : (1000:ℝ)^100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1≤(n:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 1000^100) hN
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hsmall : (1000:ℝ) ≤ (n:ℝ)^(1/100:ℝ) := by
    calc
      _ = ((1000:ℝ)^100)^(1/100:ℝ) := by rw [←Real.rpow_natCast_mul (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hN (by norm_num)
  have hceil : (⌈(n:ℝ)^(7/10:ℝ)⌉₊ : ℝ) ≤ 2*(n:ℝ)^(7/10:ℝ) := by
    have := Nat.ceil_lt_add_one (show 0≤(n:ℝ)^(7/10:ℝ) by positivity)
    linarith [Real.one_le_rpow hn1 (by norm_num : 0≤(7/10:ℝ))]
  have hkk : (↑(k*k):ℝ) ≤ (n:ℝ)^(1/100:ℝ) := by
    rw [Nat.cast_mul, show (1/100:ℝ) = 5/1000+5/1000 by norm_num,Real.rpow_add hn0]; gcongr
  have hlg : 1 + Real.log ((n^2:ℕ):ℝ) ≤ 201*(n:ℝ)^(1/100:ℝ) := by
    simp only [Nat.cast_pow,Real.log_pow]; norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_rpow_div hn0.le (by norm_num : 0<(1/100:ℝ))]
  have hlg0 : 0 ≤ 1 + Real.log ((n^2:ℕ):ℝ) := by
    rw [Nat.cast_pow]; have := Real.log_nonneg (show 1 ≤ (n:ℝ)^2 by nlinarith only [hn1,sq_nonneg ((n:ℝ)-1)])
    linarith
  have h1 : (⌈(n:ℝ)^(7/10:ℝ)⌉₊:ℝ)*(k*k:ℕ)*(1+Real.log (n^2:ℕ)) ≤
      2*(n:ℝ)^(7/10:ℝ)*(n:ℝ)^(1/100:ℝ)*(201*(n:ℝ)^(1/100:ℝ)) := by
    gcongr
  have he1 : 2*(n:ℝ)^(7/10:ℝ)*(n:ℝ)^(1/100:ℝ)*(201*(n:ℝ)^(1/100:ℝ)) = 402*(n:ℝ)^(72/100:ℝ) := by
    rw [show (72/100:ℝ) = 7/10+1/100+1/100 by norm_num,Real.rpow_add hn0,Real.rpow_add hn0]; ring
  have he2 : (n:ℝ)^(72/100:ℝ) ≤ (n:ℝ)^(92/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have he3 : 403 ≤ (n:ℝ)^(7/100:ℝ) := by
    calc
      403 ≤ (n:ℝ)^(1/100:ℝ) := by linarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  calc
    _ ≤ 403*(n:ℝ)^(92/100:ℝ) := by linarith
    _ ≤ (n:ℝ)^(7/100:ℝ)*(n:ℝ)^(92/100:ℝ) := by gcongr
    _ = _ := by rw [←Real.rpow_add hn0]; norm_num

open scoped Classical in
/-- Starting with a small excluded reservoir, remove at most `n^(.99)` vertices
total so that every cluster pair has low maximum endpoint incidence. -/
theorem exists_portal_bad :
    ∃ N0 : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
      (cl : V → Fin k) (hsize : N0 ≤ Fintype.card V)
      (hk : (k : ℝ) ≤ (Fintype.card V:ℝ)^(5/1000:ℝ)) (U0 : Finset V)
      (hU0 : (U0.card : ℝ) ≤ (Fintype.card V : ℝ)^(92/100:ℝ)),
      ∃ bad : Finset V, U0 ⊆ bad ∧ (bad.card:ℝ) ≤ (Fintype.card V:ℝ)^(99/100:ℝ) ∧
      ∀ i j v, ⌈(Fintype.card V:ℝ)^(7/10:ℝ)⌉₊ *
        ((portalPairs G bad cl i j).filter (fun z ↦ z.1=v ∨ z.2=v)).card ≤ (portalPairs G bad cl i j).card := by
  classical
  refine ⟨1000^100, ?_⟩
  intro V _ _ G k cl hsize hk U0 hU0
  let n := Fintype.card V
  let D := ⌈(n:ℝ)^(7/10:ℝ)⌉₊
  let E (b : Fin k × Fin k) := portalPairs G U0 cl b.1 b.2
  have hE (b : Fin k × Fin k) (_ : b∈Finset.univ) : (E b).card ≤ n^2 := by
    simpa [n,Fintype.card_prod,pow_two] using Finset.card_le_univ (E b)
  obtain ⟨X,-,hX,hinc⟩ := exists_strip_balanced Finset.univ E Finset.univ (by simp) D (n^2) hE
  refine ⟨U0∪X, Finset.subset_union_left, ?_, ?_⟩
  · have hu : ((U0 ∪ X).card : ℝ) ≤ (U0.card : ℝ) + X.card := by exact_mod_cast Finset.card_union_le U0 X
    have hJ : Finset.univ.card (α := Fin k × Fin k) = k*k := by simp
    rw [hJ] at hX
    exact hu.trans ((add_le_add hU0 hX).trans (strip_numeric_bound _ _ hsize hk))
  · intro i j v
    have he : stripEdges (E (i,j)) X = portalPairs G (U0∪X) cl i j := by
      ext b; simp only [E,stripEdges,portalPairs,Finset.mem_filter,Finset.mem_univ, true_and, Finset.mem_union]; tauto
    simpa only [he,incidentEdges] using hinc (i,j) (Finset.mem_univ _) v

end Erdos184.CFS
