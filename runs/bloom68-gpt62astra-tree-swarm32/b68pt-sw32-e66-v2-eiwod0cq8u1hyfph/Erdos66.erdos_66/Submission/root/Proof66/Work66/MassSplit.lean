import Submission.Proof66.Work66.Stats
import Submission.Proof66.Work66.BadTagMass

/-! Comparison of regular mass and mass lost to exceptional tag classes. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Filter Finset
open scoped Topology
namespace E66.Layout
variable (L : Layout)

def nearMass (w : ℕ→ℝ) (i j n : ℕ) := L.nominal w i j (L.nearPairs i j n)

lemma nom_nonneg {w : ℕ→ℝ} (hw : ∀x, 0≤w x) (i j : ℕ) (T : Finset (ℕ×ℕ)) : 0 ≤ L.nominal w i j T :=
  sum_nonneg fun p _ => mul_nonneg (mul_nonneg (hw _) (Nat.cast_nonneg _)) (mul_nonneg (hw _) (Nat.cast_nonneg _))

lemma nom_sum {w : ℕ→ℝ} (i j n : ℕ) : L.goodMass w i j n + L.badMass w i j n = L.nearMass w i j n := by
  classical
  have h : L.goodPairs i j n ⊆ L.nearPairs i j n := filter_subset ..
  simpa only [goodMass,badMass,badPairs,nearMass,nominal,add_comm] using sum_sdiff h (f:=fun q : ℕ×ℕ => L.cellMass w i (L.cell i q.1) * L.cellMass w j (L.cell j q.2))

lemma bad_tagged {i j n J : ℕ} {p : ℕ×ℕ} (hp : p ∈ L.badPairs i j n) (hJ:0<J) (hi:L.J i ∣ J) (hj:L.J j ∣ J) :
    p ∈ L.nearPairs i j n ∧ (⟨p.1%J,Nat.mod_lt _ hJ⟩ : Fin J) ∈ BadMass.badTags L i j n J := by
  classical
  have h := mem_sdiff.mp hp
  refine ⟨h.1,?_⟩
  have he:= (mem_filter.mp h.1).1
  exact BadMass.actual_bad_mem L ((mem_truePairs L).mp he).1 hJ hi hj (fun hr => h.2 (mem_filter.mpr ⟨h.1,hr⟩))

lemma badMass_le_tag {w : ℕ→ℝ} (hw : ∀x, 0≤w x) (i j n J : ℕ) (hJ: 0<J) (hi : L.J i∣J) (hj:L.J j∣J) :
    L.badMass w i j n ≤ L.nominal w i j ((L.nearPairs i j n).filter (fun p=> (⟨p.1%J,Nat.mod_lt _ hJ⟩ : Fin J) ∈ BadMass.badTags L i j n J)) := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.mpr (L.bad_tagged hp hJ hi hj))
    (fun p _ _ => mul_nonneg (mul_nonneg (hw _) (Nat.cast_nonneg _)) (mul_nonneg (hw _) (Nat.cast_nonneg _)))

lemma abs_good_sub_le {w : ℕ→ℝ} (hw : ∀x,0≤w x) (i j n : ℕ) (B : ℝ) :
    |L.goodMass w i j n - B| ≤ |L.nearMass w i j n - B| + L.badMass w i j n := by
  have e := L.nom_sum (w:=w) i j n
  have hbad: 0 ≤ L.badMass w i j n := L.nom_nonneg hw ..
  rw [show L.goodMass w i j n - B = L.nearMass w i j n - B - L.badMass w i j n by linarith]
  simpa only [abs_of_nonneg hbad] using abs_sub (L.nearMass w i j n - B) (L.badMass w i j n)
end E66.Layout
