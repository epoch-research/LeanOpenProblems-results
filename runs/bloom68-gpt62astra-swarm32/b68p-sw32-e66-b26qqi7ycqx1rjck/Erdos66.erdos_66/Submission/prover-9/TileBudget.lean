import Submission.TileData

/-! # Reserving entropy in the rolling chart

The raw curve palette is chosen before the refining entropy. This uniformity lets us
budget a whole table (rather than a single label) at any fixed level.
-/

namespace Erdos66.Roll

/-- The raw palette cap may depend on the accuracy and the guards, but not on the
refinement entropy. This ordering lets one pay for the `K²` entries of a descriptor. -/
def FixedRawSupply : Prop := ∀ (err : ℝ), 0 < err → ∀ s : ℕ, 2 ≤ s →
  ∃ Kcap : ℕ, ∀ (h : ℝ), 0 < h → ∃ W : ℝ, ∀ w : ℝ, W ≤ w →
    ∃ t : Tile, t.s = s ∧ t.K ≤ Kcap ∧ w ≤ Real.log t.p ∧ Real.log t.p ≤ 10*w ∧
      Real.log (t.H+1 : ℕ) ≤ h*w ∧ t.Good err

theorem FixedRawSupply.localSupply (h : FixedRawSupply) : LocalSupply := by
  intro e h' he hh' s hs
  obtain ⟨K, hK⟩ := h e he s hs
  exact ⟨K, hK h' hh'⟩

namespace Tile

/-- Size of the joint descriptor for two active masks, with two raw roots per pair. -/
def descriptorCost (t : Tile) := t.s^2 * (4*t.H^2+1)^(8*t.K^2)

/-- Number of physical whole labels, with two guards and a refined tag. -/
def labelCost (t : Tile) := t.H*t.s^2

/-- The range of the physical whole tag is inside the budgeted palette. -/
theorem wholeTag_lt_labelCost (t : Tile) {d l : ℕ} (hl : t.wholeTag d = some l) :
    l < t.labelCost := by
  simp only [wholeTag, Option.map_eq_some_iff] at hl
  obtain ⟨u, hu, rfl⟩ := hl
  have hu' := t.tag_lt _ _ hu
  have hx : t.guardX d < t.s := Nat.mod_lt _ t.spos
  have hy : t.guardY d < t.s := Nat.mod_lt _ t.spos
  have hux : u*t.s + t.guardX d < t.H*t.s := calc
    _ < (u+1)*t.s := by rw [Nat.add_mul]; omega
    _ ≤ t.H*t.s := Nat.mul_le_mul_right _ hu'
  unfold packLabel labelCost
  calc
    _ < (u*t.s+t.guardX d+1)*t.s := by
      simpa only [Nat.add_mul, Nat.one_mul] using (Nat.add_lt_add_left hy ((u*t.s+t.guardX d)*t.s))
    _ ≤ (t.H*t.s)*t.s := Nat.mul_le_mul_right _ hux
    _ = _ := by ring

end Tile

namespace Budget

private theorem log_nat_mono {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  obtain rfl | ha := a.eq_zero_or_pos
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

/-- Fixed polynomial envelopes in the refined alphabet can always be paid for at
an arbitrarily small fraction of the logarithmic scale. -/
theorem polynomial_absorption (C D : ℕ) (h : ℝ) (hh : 0 < h) :
    ∃ h' : ℝ, 0 < h' ∧ ∃ W : ℝ, 1 ≤ W ∧ ∀ {w : ℝ}, W ≤ w → ∀ {H a : ℕ},
      a ≤ C*(H+1)^D → Real.log (H+1 : ℕ) ≤ h'*w → Real.log a ≤ h*w := by
  refine ⟨h / (2*(D+1)), by positivity, max 1 (2 * Real.log (C+1 : ℕ) / h),
    le_max_left .., ?_⟩
  intro w hw H a ha hh'
  have hw₀ : 0 ≤ w := le_trans zero_le_one (le_trans (le_max_left ..) hw)
  have hC := (div_le_iff₀ hh).mp (le_trans (le_max_right ..) hw)
  have hlog : Real.log a ≤ Real.log (C+1 : ℕ) + (D:ℝ)*Real.log (H+1 : ℕ) := calc
    _ ≤ Real.log ((C+1)*(H+1)^D : ℕ) := log_nat_mono (ha.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    _ = _ := by push_cast; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hD : (D:ℝ) * (h / (2 * (D+1))) ≤ h/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  linarith [le_trans (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg D))
    (by simpa [mul_assoc] using (mul_le_mul_of_nonneg_right hD hw₀))]

private def envConst (s K : ℕ) := (s+1)^2 * 5^(8*K^2)
private def envDeg (K : ℕ) := 16*K^2 + 1

private theorem descriptor_poly (t : Tile) (K : ℕ) (hK : t.K ≤ K) :
    t.descriptorCost ≤ envConst t.s K * (t.H+1)^envDeg K := by
  unfold Tile.descriptorCost envConst envDeg
  have e : 8*t.K^2 ≤ 8*K^2 := by gcongr
  have H : 4*t.H^2+1 ≤ 5*(t.H+1)^2 := by ring_nf; omega
  calc
    _ ≤ (t.s+1)^2 * (5*(t.H+1)^2)^(8*K^2) := by
      gcongr <;> first | exact H | exact e | omega
    _ = (t.s+1)^2 * 5^(8*K^2) * (t.H+1)^(16*K^2) := by
      rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ _ := by gcongr <;> first | omega

private theorem label_poly (t : Tile) (K : ℕ) :
    t.labelCost ≤ envConst t.s K * (t.H+1)^envDeg K := by
  unfold Tile.labelCost envConst envDeg
  rw [mul_comm t.H]
  apply Nat.mul_le_mul
  · calc t.s^2 ≤ (t.s+1)^2 := by gcongr; omega
         _ ≤ (t.s+1)^2 * 5^(8*K^2) := Nat.le_mul_of_pos_right _ (by positivity)
  · calc t.H ≤ (t.H+1)^1 := by simp
         _ ≤ (t.H+1)^(16*K^2+1) := by gcongr <;> omega

/-- The exponent `h'` is chosen *after* the cap K has been fixed. -/
theorem local_controls (s K : ℕ) (h : ℝ) (hh : 0 < h) :
    ∃ h' : ℝ, 0 < h' ∧ ∃ W : ℝ, 1 ≤ W ∧ ∀ {w : ℝ}, W ≤ w → ∀ {t : Tile},
      t.s = s → t.K ≤ K → Real.log (t.H+1 : ℕ) ≤ h'*w →
          Real.log t.descriptorCost ≤ h*w ∧ Real.log t.labelCost ≤ h*w := by
  obtain ⟨h', hh', W, hW, hctrl⟩ := polynomial_absorption (envConst s K) (envDeg K) h hh
  refine ⟨h', hh', W, hW, fun hw t hs hK hH => ?_⟩
  subst s
  exact ⟨hctrl hw (descriptor_poly t K hK) hH, hctrl hw (label_poly t K) hH⟩

end Budget

/-- Supply in all large scale windows with both the *fully expanded* descriptor
and the full physical palette already costed at budget rate `h`. -/
theorem FixedRawSupply.budgeted (supply : FixedRawSupply)
    (err : ℝ) (herr : 0 < err) (s : ℕ) (hs : 2 ≤ s) :
    ∃ K : ℕ, ∀ h : ℝ, 0 < h → ∃ W : ℝ, 1 ≤ W ∧ ∀ w : ℝ, W ≤ w →
      ∃ t : Tile, t.s = s ∧ t.K ≤ K ∧ w ≤ Real.log t.p ∧ Real.log t.p ≤ 10*w ∧
        Real.log t.descriptorCost ≤ h*w ∧ Real.log t.labelCost ≤ h*w ∧ t.Good err := by
  obtain ⟨K,hK⟩ := supply err herr s hs
  refine ⟨K, fun h hh => ?_⟩
  obtain ⟨h',hh',A,hA,hctrl⟩ := Budget.local_controls s K h hh
  obtain ⟨B,hB⟩ := hK h' hh'
  refine ⟨max A B,hA.trans (le_max_left ..),fun w hw => ?_⟩
  obtain ⟨t, rfl, hKt, hwt, htw, htag, hgood⟩ := hB w ((le_max_right ..).trans hw)
  have hboth := hctrl ((le_max_left ..).trans hw) rfl hKt htag
  exact ⟨t,rfl,hKt,hwt,htw,hboth.1,hboth.2,hgood⟩

end Erdos66.Roll
