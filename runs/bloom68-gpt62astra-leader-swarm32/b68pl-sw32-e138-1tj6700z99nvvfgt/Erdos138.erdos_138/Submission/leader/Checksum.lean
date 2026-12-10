import Submission.Defs
import Submission.OrbitTemplates

/-! # Finite polynomial-size menu of all checksum words -/

namespace E138

private theorem check_bound (k : ℕ) (hk : 2 ≤ k) :
    k * checkMod k * (2*k*k*checkMod k+1) ≤ (k+1)^14 := by
  have h : checkMod k ≤ (k+1)^5 := by
    calc
      10 * (k+1)^2 ≤ (k+1)^3 * (k+1)^2 := by
        have : 3^3 ≤ (k+1)^3 := Nat.pow_le_pow_left (by omega) _
        gcongr; omega
      _ = _ := by ring
  have hh : 2*k*k*checkMod k+1 ≤ (k+1)*(k+1)^2 * checkMod k := by
    have hM : 0 < checkMod k := by unfold checkMod; positivity
    nlinarith [show 0 ≤ k^3*checkMod k by positivity, show 0 ≤ k^2*checkMod k by positivity, show 0 ≤ k*checkMod k by positivity]
  calc
    _ ≤ (k+1) * (k+1)^5 * ((k+1)*(k+1)^2 * (k+1)^5) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) h) (hh.trans (Nat.mul_le_mul_left _ h))
    _ = _ := by ring

private theorem check_menu {k B m K : ℕ} (hk : 2≤k) (W : Finset (Fin k → ℕ))
    (hw : W.card ≤ k * checkMod k * (2*k*k*checkMod k+1))
    (hall : ∀ A D : ℝ,
      (fun t : Fin k => (⌊A + ((t:ℕ):ℝ)*D⌋ % (checkMod k : ℤ)).toNat) ∈ W)
    (R : ℕ) :
    ∃ T : Finset (Fin k → Fin (B+1) → Fin m → ℤ), T.card ≤ (k+1)^(14*m*(B+1)) ∧ ∀ a d,
      (fun (t:Fin k) (i:Fin (B+1)) (j:Fin m) =>
        chart m K R (a+t.val*d) i.val j.val % (checkMod k:ℤ)) ∈ T := by
  classical
  let pull (ws : Fin (B+1) → Fin m → Fin k → ℕ) (t : Fin k) (i : Fin (B+1)) (j : Fin m) : ℤ := ws i j t
  refine ⟨(Fintype.piFinset fun _ : Fin (B+1) => Fintype.piFinset fun _ : Fin m => W).image pull,
    Finset.card_image_le.trans ?_, ?_⟩
  · simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [pow_mul, pow_mul]
    gcongr
    exact hw.trans (check_bound k hk)
  · intro a d
    let A (i : Fin (B+1)) (j : Fin m) : ℝ := (K:ℝ)*a / (R:ℝ)^i.val + (j.val:ℝ)/m
    let D (i : Fin (B+1)) : ℝ := (K:ℝ)*d / (R:ℝ)^i.val
    let ws (i : Fin (B+1)) (j : Fin m) (t : Fin k) : ℕ := (⌊A i j + (t.val:ℝ)*D i⌋ % (checkMod k:ℤ)).toNat
    refine Finset.mem_image.mpr ⟨ws,Fintype.mem_piFinset.mpr (fun i =>
      Fintype.mem_piFinset.mpr (fun j => hall (A i j) (D i))),?_⟩
    funext t i j
    change (((⌊A i j + (t.val:ℝ)*D i⌋ % (checkMod k:ℤ)).toNat):ℤ) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast show checkMod k≠0 by unfold checkMod; positivity))]
    congr 2
    unfold A D
    push_cast
    ring

/-- The checksum words have polynomial complexity for fixed coordinate and chart counts;
no near-slope hypothesis is needed. -/
theorem check_templates (B m K : ℕ) : ∃ C : ℕ, ∀ᶠ k : ℕ in Filter.atTop, ∀ R : ℕ,
    ∃ T : Finset (Fin k → Fin (B+1) → Fin m → ℤ), T.card ≤ (k+1)^C ∧ ∀ a d,
      (fun (t : Fin k) (i : Fin (B+1)) (j : Fin m) =>
        chart m K R (a+t.val*d) i.val j.val % (checkMod k:ℤ)) ∈ T := by
  refine ⟨14*m*(B+1), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with k hk
  intro R
  obtain ⟨W, hw, hall⟩ := Erdos138.OrbitTemplates.saw_templates k (checkMod k) (by omega)
    (by unfold checkMod; positivity)
  exact check_menu hk W hw hall R

end E138
