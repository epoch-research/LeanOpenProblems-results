import FormalConjecturesUtil

/-!
# Finite relative bins for the torus heights

At level `l`, let `a = 2^(-(l+1))` and divide `[a, 2*a]` into `2*k`
subintervals. Use both the grid points and their reflections about `1/2` as
cuts. The label records both weak comparisons, so points exactly on a cut
cause no ambiguity. Only the number of cuts, not the size of the label type,
is used by the scalar word catalog.
-/

namespace Torus138

noncomputable section

/-- Side (`false` is unreflected), dyadic level, and subdivision index. -/
abbrev RelCutIndex (J k : ℕ) := Bool × Fin (J + 1) × Fin (2 * k + 1)

/-- The (finite) type of two-sided comparison vectors. -/
abbrev RelSlotLabel (J k : ℕ) := RelCutIndex J k → Bool × Bool

/-- The lower endpoint of dyadic band `l`. -/
def relBandStart (l : ℕ) : ℝ := 1 / (2 : ℝ) ^ (l + 1)

/-- The unreflected `j`-th point in the dyadic band at level `l`. -/
def relGridPoint (k l j : ℕ) : ℝ :=
  relBandStart l + (j : ℝ) * (relBandStart l / (2 * (k : ℝ)))

/-- The real cuts, including the mirror image of the mesh for `1-x`. -/
def relCuts (J k : ℕ) : RelCutIndex J k → ℝ
  | (false, l, j) => relGridPoint k l.val j.val
  | (true, l, j) => 1 - relGridPoint k l.val j.val

/-- A relative label of a real number, with both comparisons at each cut. -/
def relSlot (J k : ℕ) (x : ℝ) : RelSlotLabel J k :=
  fun i => (decide (relCuts J k i ≤ x), decide (x ≤ relCuts J k i))

/-- Exact cardinality of the indexed family (coincident cut values are harmless). -/
theorem card_relCuts (J k : ℕ) :
    Fintype.card (RelCutIndex J k) = 2 * ((J + 1) * (2 * k + 1)) := by
  simp [RelCutIndex]

/-- An explicit polynomial bound on the cut count for positive `k`. -/
theorem card_relCuts_le (J k : ℕ) (hk : 0 < k) :
    Fintype.card (RelCutIndex J k) ≤ 2 * (4 * k * (J + 1) + 2) := by
  rw [card_relCuts, Nat.mul_comm (J + 1) (2 * k + 1)]
  exact Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_right (J + 1) (by omega : 2 * k + 1 ≤ 4 * k)).trans
    (Nat.le_add_right _ _))

/-- Equality of labels is exactly agreement of both weak comparisons at every cut. -/
theorem relSlot_eq_iff (J k : ℕ) (x y : ℝ) :
    relSlot J k x = relSlot J k y ↔
      (∀ i, relCuts J k i ≤ x ↔ relCuts J k i ≤ y) ∧
      (∀ i, x ≤ relCuts J k i ↔ y ≤ relCuts J k i) := by
  simp only [relSlot, funext_iff, Prod.mk.injEq, decide_eq_decide, forall_and]

/-- This is definitionally `ThresholdDetermines (relCuts J k) (relSlot J k)`
when the catalog module is imported. This file needs no catalog imports. -/
theorem relCuts_determine (J k : ℕ) :
    ∀ ⦃x y : ℝ⦄, x ∈ Set.Ico 0 1 → y ∈ Set.Ico 0 1 →
      (∀ i, relCuts J k i ≤ x ↔ relCuts J k i ≤ y) →
      (∀ i, x ≤ relCuts J k i ↔ y ≤ relCuts J k i) → relSlot J k x = relSlot J k y :=
  fun {_ _} _ _ hlo hhi => (relSlot_eq_iff J k _ _).2 ⟨hlo, hhi⟩

/-- A dyadic band of the finite mesh contains `x`; either adjacent band may be
used at a common endpoint. -/
private theorem exists_band (J : ℕ) {x : ℝ} (hx : 1 / (2 : ℝ) ^ J ≤ x) (hx₁ : x ≤ 1) :
    ∃ l : Fin (J + 1), relBandStart l.val ≤ x ∧ x ≤ relBandStart l.val + relBandStart l.val := by
  induction J with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · norm_num [relBandStart] at hx ⊢
      linarith only [hx]
    · norm_num [relBandStart]
      exact hx₁
  | succ J ih =>
    by_cases h : 1 / (2 : ℝ) ^ J ≤ x
    · obtain ⟨l, hlo, hhi⟩ := ih h
      exact ⟨l.castSucc, hlo, hhi⟩
    · refine ⟨⟨J, by omega⟩, hx, ?_⟩
      calc
        x ≤ 1 / (2 : ℝ) ^ J := (lt_of_not_ge h).le
        _ = relBandStart J + relBandStart J := by rw [relBandStart, pow_succ, ← div_div]; ring

/-- On an equally spaced grid, two points between the first and last cuts
with the same upper comparisons are at most one grid spacing apart. -/
private theorem uniform_grid_close {a w x y : ℝ} (hw : 0 ≤ w) (hx : a ≤ x) (hy : a ≤ y)
    (N : ℕ) (htop : x ≤ a + (N : ℝ) * w)
    (hcut : ∀ n ≤ N, x ≤ a + (n : ℝ) * w ↔ y ≤ a + (n : ℝ) * w) : |x - y| ≤ w := by
  induction N with
  | zero =>
    have hxa : x = a := le_antisymm (by simpa using htop) hx
    have hya : y = a := le_antisymm (by simpa using (hcut 0 le_rfl).1 htop) hy
    simpa only [hxa, hya, sub_self, abs_zero] using hw
  | succ n ih =>
    have hc := hcut n (Nat.le_succ n)
    by_cases hn : x ≤ a + (n : ℝ) * w
    · exact ih hn (fun m hm => hcut m (hm.trans (Nat.le_succ n)))
    · have hlx := lt_of_not_ge hn
      have hly := lt_of_not_ge (mt hc.2 hn)
      have hytop := (hcut _ le_rfl).1 htop
      simp only [Nat.cast_succ, add_mul, one_mul] at htop hytop
      exact abs_sub_le_iff.mpr ⟨by linarith only [htop, hly], by linarith only [hytop, hlx]⟩

/-- Compare within a band containing `x`. Its first and last cuts trap `y`
in the same band, so no independent range assumption on `y` is necessary. -/
private theorem close_on_mesh {J k : ℕ} {x y : ℝ} (hk : 0 < k)
    (hx : 1 / (2 : ℝ) ^ J ≤ x) (hx₁ : x ≤ 1)
    (hlo : ∀ (l : Fin (J + 1)) (j : Fin (2 * k + 1)),
      relGridPoint k l.val j.val ≤ x ↔ relGridPoint k l.val j.val ≤ y)
    (hhi : ∀ (l : Fin (J + 1)) (j : Fin (2 * k + 1)),
      x ≤ relGridPoint k l.val j.val ↔ y ≤ relGridPoint k l.val j.val) :
    |x - y| ≤ x / (2 * (k : ℝ)) := by
  obtain ⟨l, hxlo, hxhi⟩ := exists_band J hx hx₁
  let a := relBandStart l.val
  let w := a / (2 * (k : ℝ))
  have ha : 0 ≤ a := by dsimp only [a, relBandStart]; positivity
  have hw : 0 ≤ w := div_nonneg ha (by positivity)
  have hlow : a ≤ x ↔ a ≤ y := by simpa [relGridPoint, a] using hlo l 0
  have htop : x ≤ a + ((2 * k : ℕ) : ℝ) * w := by
    simpa only [w, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ a (by positivity : 2 * (k : ℝ) ≠ 0)]
      using hxhi
  calc
    |x - y| ≤ w := uniform_grid_close hw hxlo (hlow.1 hxlo) (2 * k) htop
      (fun n hn => hhi l ⟨n, Nat.lt_succ_of_le hn⟩)
    _ ≤ x / (2 * (k : ℝ)) := div_le_div_of_nonneg_right hxlo (by positivity)

/-- Equal labels control the distance relative to *both* endpoints. In fact
only `x` needs the two height bounds, and `k > 0` suffices. -/
theorem relSlot_close_left {J k : ℕ} {x y : ℝ} (hk : 0 < k)
    (hx : 1 / (2 : ℝ) ^ J ≤ x) (hx' : 1 / (2 : ℝ) ^ J ≤ 1 - x)
    (h : relSlot J k x = relSlot J k y) : |x - y| ≤ min x (1 - x) / (2 * (k : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := (relSlot_eq_iff J k x y).1 h
  have h₀ : 0 ≤ 1 / (2 : ℝ) ^ J := by positivity
  have hleft : |x - y| ≤ x / (2 * (k : ℝ)) := close_on_mesh hk hx (by linarith only [hx', h₀])
    (fun l j => hlo (false, l, j)) (fun l j => hhi (false, l, j))
  have hright : |(1 - x) - (1 - y)| ≤ (1 - x) / (2 * (k : ℝ)) := by
    apply close_on_mesh hk hx' (sub_le_self 1 (h₀.trans hx))
    · intro l j
      exact le_sub_comm.trans ((hhi (true, l, j)).trans le_sub_comm)
    · intro l j
      exact sub_le_comm.trans ((hlo (true, l, j)).trans sub_le_comm)
  rw [sub_sub_sub_cancel_left, abs_sub_comm y x] at hright
  rw [← min_div_div_right (by positivity : 0 ≤ 2 * (k : ℝ))]
  exact le_min hleft hright

/-- Relative closeness on `[2⁻ᴶ, 1-2⁻ᴶ]`, in the form used by the wrapped-track lemma. -/
theorem relSlot_close {J k : ℕ} {x y : ℝ} (hk : 2 ≤ k)
    (hx : 1 / (2 : ℝ) ^ J ≤ x) (hx' : 1 / (2 : ℝ) ^ J ≤ 1 - x)
    (_hy : 1 / (2 : ℝ) ^ J ≤ y) (_hy' : 1 / (2 : ℝ) ^ J ≤ 1 - y)
    (h : relSlot J k x = relSlot J k y) : |x - y| ≤ min x (1 - x) / (2 * (k : ℝ)) :=
  relSlot_close_left (by omega) hx hx' h

/-- For `R = 2^s`, this depth gives exactly the height `1/(2*R^D)`. -/
def relDepth (D s : ℕ) : ℕ := D * s + 1

theorem relDepth_height {R s : ℕ} (D : ℕ) (hR : R = 2 ^ s) :
    1 / (2 : ℝ) ^ relDepth D s = 1 / (2 * (R : ℝ) ^ D) := by
  rw [hR, relDepth, pow_succ, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
    Nat.mul_comm D s, mul_comm ((2 : ℝ) ^ (s * D)) 2]

/-- Any larger depth, e.g. `D*s+2`, also works. -/
theorem relCutoff_le_radix {R s J : ℕ} (D : ℕ) (hR : R = 2 ^ s) (hJ : relDepth D s ≤ J) :
    1 / (2 : ℝ) ^ J ≤ 1 / (2 * (R : ℝ) ^ D) := by
  rw [← relDepth_height D hR]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hJ)

/-- The number of levels is logarithmic in the period, including `R^D = 1`. -/
theorem relDepth_eq_log {R s : ℕ} (D : ℕ) (hR : R = 2 ^ s) :
    relDepth D s = Nat.log 2 (R ^ D) + 1 := by
  rw [hR, ← pow_mul, Nat.log_pow (by decide), relDepth, Nat.mul_comm D s]

/-- Linear bound for the Torus parameter choice `R = 2^(G*k/D + 1)`. -/
theorem relDepth_le_linear (G D k : ℕ) : relDepth D (G * k / D + 1) ≤ G * k + D + 1 := by
  rw [relDepth, Nat.mul_add, Nat.mul_one, Nat.mul_comm D (G * k / D)]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.div_mul_le_self (G * k) D) D) 1

/-- Direct use with radix heights, for any depth at least `D*s+1`. -/
theorem relSlot_close_radix {D R s J k : ℕ} {x y : ℝ} (hk : 2 ≤ k) (hR : R = 2 ^ s)
    (hJ : relDepth D s ≤ J)
    (hx : 1 / (2 * (R : ℝ) ^ D) ≤ x) (hx' : 1 / (2 * (R : ℝ) ^ D) ≤ 1 - x)
    (hy : 1 / (2 * (R : ℝ) ^ D) ≤ y) (hy' : 1 / (2 * (R : ℝ) ^ D) ≤ 1 - y)
    (h : relSlot J k x = relSlot J k y) : |x - y| ≤ min x (1 - x) / (2 * (k : ℝ)) := by
  have hη := relCutoff_le_radix D hR hJ
  exact relSlot_close hk (hη.trans hx) (hη.trans hx') (hη.trans hy) (hη.trans hy') h

end

end Torus138
