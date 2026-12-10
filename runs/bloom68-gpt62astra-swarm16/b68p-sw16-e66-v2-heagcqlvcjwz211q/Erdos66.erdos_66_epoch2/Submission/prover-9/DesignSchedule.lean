import Submission.E66Layer
import Submission.Schedule

/-! # Immutable field layers along a single increasing scale schedule

A layer belongs to a *site*, not an operand era. The high precision for a prescribed
future window can be fixed before the threshold at which the layer becomes available.
The number of tags may depend arbitrarily on the requested precision: it contributes to
the waiting threshold, not to a rate that has already been chosen.
-/

namespace Erdos66.DesignSchedule

open Filter Finset

noncomputable section

/-- The target for one prime. The tag modulus must be fixed before choosing this prime;
the cardinality of the paint palette may still vary with the prime. -/
def Admissible (eps : ℝ) (t p : ℕ) : Prop :=
  ∃ D : Layer.Family, D.p = p ∧ D.t = t ∧ D.Good eps eps ∧
    (D.t : ℝ) * (1 + Real.log D.K) ≤ eps * Real.log p

/-- An adequate supply of local designs on one fixed reduced AP at each precision. -/
def APSupply : Prop := ∀ eps : ℝ, 0 < eps → ∃ q : ℕ, ∃ a : ZMod q, ∃ t : ℕ,
  q ≠ 0 ∧ IsUnit a ∧ ∀ᶠ p : ℕ in atTop, p.Prime → (p : ZMod q) = a → Admissible eps t p

/-- A diluted log-gap statement directly suited to the schedule. -/
def GapSupply (C : ℝ) : Prop := ∀ eps : ℝ, 0 < eps → ∃ t : ℕ,
  ∀ᶠ R : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ Admissible eps t p ∧ R < Real.log p ∧ Real.log p < C * R

/-- For the finitely many preliminary sites use an empty pattern, still of the prescribed
radix. None of the asymptotic local assertions need to hold at preliminary sites. -/
def initial (p : ℕ) (hp : 2 ≤ p) : Layer.Family where
  p := p
  hp := hp
  t := 1
  ht := by decide
  K := 1
  hK := by decide
  raw := fun _ => ∅
  raw_lt := by simp
  mark := fun _ _ => 0

/-- The local assumptions that are actually used by products and profile bounds, after
selection of one family at each site. -/
structure Run (C : ℝ) (eps : ℕ → ℝ) (H : ℕ → ℕ) where
  G : Schedule.Geometry C
  D : ℕ → Layer.Family
  prime_eq (j : ℕ) : (D j).p = G.p j
  /-- The deterministic geometry has paid its comparison budget. -/
  geometry_budget : ∀ᶠ j : ℕ in atTop, G.growthBudget j ≤ j
  /-- The same schedule pays an arbitrary stage-indexed extra budget. -/
  overhead : ∀ᶠ j : ℕ in atTop, H (G.e j) ≤ j
  local_good : ∀ᶠ j : ℕ in atTop, (D j).Good (eps (G.e j)) (eps (G.e j))
  profile_charge : ∀ᶠ j : ℕ in atTop,
    ((D j).t : ℝ) * (1 + Real.log (D j).K) ≤ eps (G.e j) * Real.log (G.p j)
  ancient_ratio : ∀ᶠ j : ℕ in atTop, ((D j).t : ℝ) / G.p (j/2) ≤ eps (G.e j)
  /-- Bounding the tag sizes themselves relative to an old prime also pays the loss for
graph unions over all tag choices in far-edge estimates. -/
  log_tag_charge : ∀ᶠ j : ℕ in atTop, Real.log (2 * (D j).t : ℝ) ≤ eps (G.e j) * Real.log (G.p j)
  /-- Raw representation caps hold even at discarded preliminary sites. -/
  all_trimRow (j : ℕ) : ∀ r s k l n i, (D j).trimRow r s k l n i ≤ 2

private lemma log_le_self (x : ℝ) (hx : 0 < x) : Real.log x ≤ x :=
  le_trans (Real.log_le_sub_one_of_pos hx) (by linarith)

/-- Generic choice theorem. The overhead is chosen *after* the tag moduli have been fixed
and so there is no circular dependence between scale threshold and local tolerance. -/
theorem exists_run_of_gap {C : ℝ} (supply : GapSupply C) (eps : ℕ → ℝ)
    (heps : ∀ e, 0 < eps e) (H : ℕ → ℕ) : Nonempty (Run C eps H) := by
  classical
  choose t ht using fun m => supply (eps m) (heps m)
  let B (m : ℕ) := ⌈((4*t m+4 : ℕ):ℝ) / eps m⌉₊
  let A (m : ℕ) := max (H m) ((m+1)*B m)
  obtain ⟨G,hp,hg,hA,hA'⟩ := Schedule.exists_geometry C (fun m p => Admissible (eps m) (t m) p) A ht
  let D (j : ℕ) := if h : Admissible (eps (G.e j)) (t (G.e j)) (G.p j) then h.choose
    else initial (G.p j) (G.prime j).two_le
  have hs (j : ℕ) (h : Admissible (eps (G.e j)) (t (G.e j)) (G.p j)) :
      (D j).p = G.p j ∧ (D j).t = t (G.e j) ∧ (D j).Good (eps (G.e j)) (eps (G.e j)) ∧
      ((D j).t : ℝ)*(1 + Real.log (D j).K) ≤ eps (G.e j) * Real.log (G.p j) := by
    dsimp only [D]; rw [dif_pos h]; exact h.choose_spec
  have hcost (j : ℕ) (hb : Admissible (eps (G.e j)) (t (G.e j)) (G.p j))
      (hanc : A (G.e j) ≤ Real.log (G.p (j/2))) :
      ((4*(D j).t+4:ℕ):ℝ) ≤ eps (G.e j)*Real.log (G.p (j/2)) := by
    rw [(hs j hb).2.1, mul_comm (eps _) _]
    apply (div_le_iff₀ (heps _)).mp
    calc
      _ ≤ (B (G.e j):ℝ) := Nat.le_ceil _
      _ ≤ (A (G.e j):ℝ) := by
        exact_mod_cast (Nat.le_mul_of_pos_left (B _) (Nat.succ_pos _)).trans (le_max_right _ _)
      _ ≤ _ := hanc
  have hcost' : ∀ᶠ j : ℕ in atTop, (B (G.e j):ℝ) ≤ Real.log (G.p j) := by
    filter_upwards [hA', G.step] with j hj hstep
    apply le_trans _ hstep.1
    apply (le_div_iff₀ (by positivity : 0 < (G.e j+1:ℝ))).mpr
    have hmul : (G.e j+1)*B (G.e j) ≤ j := (le_max_right ..).trans hj
    rw [mul_comm]
    exact (by exact_mod_cast hmul : (G.e j+1:ℝ)*B (G.e j) ≤ (j:ℝ)).trans (G.le_L j)
  refine ⟨⟨G, D, ?_, hg, ?_, hp.mono (fun j h => (hs j h).2.2.1),
    hp.mono (fun j h => (hs j h).2.2.2), ?_, ?_, ?_⟩⟩
  · intro j
    by_cases h : Admissible (eps (G.e j)) (t (G.e j)) (G.p j)
    · exact (hs j h).1
    · simp [D, h, initial]
  · exact hA'.mono fun j h => (le_max_left ..).trans h
  · filter_upwards [hp, hA] with j h ha
    apply (div_le_iff₀ (show 0 < (G.p (j/2):ℝ) by exact_mod_cast (G.prime _).pos)).mpr
    have hh := hcost j h ha
    push_cast at hh
    have hx := mul_le_mul_of_nonneg_left
      (log_le_self (G.p (j/2)) (by exact_mod_cast (G.prime _).pos)) (heps (G.e j)).le
    linarith [Nat.cast_nonneg (α:=ℝ) (D j).t]
  · filter_upwards [hp,hcost'] with j h hB
    have hTb : 0 < (2*(D j).t:ℝ) := by have hpos := (D j).ht; positivity
    apply (log_le_self _ hTb).trans
    have hg' := (div_le_iff₀ (heps _)).mp ((Nat.le_ceil (((4*t (G.e j)+4 : ℕ):ℝ)/eps (G.e j))).trans hB)
    rw [(hs j h).2.1]; push_cast at hg'; nlinarith [Nat.cast_nonneg (α:=ℝ) (t (G.e j))]
  · intro j
    by_cases h : Admissible (eps (G.e j)) (t (G.e j)) (G.p j)
    · exact (hs j h).2.2.1.trim_row
    · have hinit : D j = initial (G.p j) (G.prime _).two_le := dif_neg h
      rw [hinit]
      intro r s k l n i
      have hc : (initial (G.p j) (G.prime j).two_le).cell r k = ∅ :=
        Finset.Subset.antisymm (Finset.filter_subset ..) (Finset.empty_subset _)
      simp [Layer.Family.trimRow, Layer.Family.trimCount, hc, Layer.count]

end
end Erdos66.DesignSchedule
