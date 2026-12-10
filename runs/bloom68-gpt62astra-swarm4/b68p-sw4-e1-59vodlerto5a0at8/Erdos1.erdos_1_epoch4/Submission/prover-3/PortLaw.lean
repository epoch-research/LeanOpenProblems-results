import Submission.PortDefs

/-!
# Port laws for cyclically coupled matrices

A block's charge is the sum of its integer input coordinates. Coupling adds a multiple
of the next block's charge at the port, leaving all non-port outputs unchanged.
-/

namespace Erdos1.Port

open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ} [NeZero g]
variable {R : Matrix ι ι ℚ} {p : ι} {c : ℚ}

private def charge (z : Fin g × ι → ℤ) (j : Fin g) : ℤ := ∑ i, z (j, i)

private noncomputable abbrev portOutput (R : Matrix ι ι ℚ) (p : ι) (c : ℚ) (z : Fin g × ι → ℤ) :=
  portMatrix (g := g) R p c *ᵥ (fun a => (z a : ℚ))

private theorem portOutput_apply (z : Fin g × ι → ℤ) (j : Fin g) (i : ι) :
    portOutput R p c z (j, i) = (R *ᵥ (fun k => (z (j, k) : ℚ))) i +
      (if i = p then c * (charge z (j + 1) : ℚ) else 0) := by
  by_cases hi : i = p <;>
    simp [portOutput, portMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right,
      charge, hi, add_mul, ite_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- The original port law gives a lower bound at the coupled port of a positive block. -/
private theorem block_port (hP : HasPort R p) {z : Fin g × ι → ℤ} {j : Fin g}
    (hj : 0 < charge z j) (h : ∀ i, i ≠ p → portOutput R p c z (j, i) < 1) :
    (charge z j : ℚ) + c * (charge z (j + 1) : ℚ) ≤ portOutput R p c z (j, p) := by
  have hinner := hP (fun i => z (j, i)) hj (by
    intro i hi
    simpa [portOutput_apply, hi] using h i hi)
  rw [portOutput_apply, if_pos rfl]
  exact add_le_add_left (by simpa [charge] using hinner) _

private theorem min_le_coupling (hc : 0 ≤ c) (hc1 : c ≤ 1) (a : ℤ) :
    ((min a 0 : ℤ) : ℚ) ≤ c * (a : ℚ) := by
  rw [Int.cast_min, Int.cast_zero]
  rcases le_total (a : ℚ) 0 with ha | ha
  · simpa only [min_eq_left ha, one_mul] using mul_le_mul_of_nonpos_right hc1 ha
  · simpa only [min_eq_right ha] using mul_nonneg hc ha

/-- A small block output forces its positive charge to be covered by the next block's
negative charge. The strict bound by one is converted to a weak bound by zero in `ℤ`. -/
private theorem block_cancel (hP : HasPort R p) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {z : Fin g × ι → ℤ} {j : Fin g} (h : ∀ i, portOutput R p c z (j, i) < 1) :
    max (charge z j) 0 + min (charge z (j + 1)) 0 ≤ 0 := by
  by_cases hj : 0 < charge z j
  · rw [max_eq_left hj.le]
    have hout := (block_port hP hj (fun i _ => h i)).trans_lt (h p)
    have hlt := (add_le_add_right (min_le_coupling hc hc1 _) (charge z j : ℚ)).trans_lt hout
    have hz : charge z j + min (charge z (j + 1)) 0 < 1 := by exact_mod_cast hlt
    omega
  · rw [max_eq_right (not_lt.mp hj), zero_add]
    exact min_le_right _ _

/-- Shift only the negative parts by one. Their sum is unchanged, and after pairing,
only the term at block zero can make a positive contribution. -/
private theorem sum_le_at_zero (s : Fin g → ℤ)
    (h : ∀ j, j ≠ 0 → max (s j) 0 + min (s (j + 1)) 0 ≤ 0) :
    ∑ j, s j ≤ max (s 0) 0 + min (s (0 + 1)) 0 := by
  let t (j : Fin g) := max (s j) 0 + min (s (j + 1)) 0
  have hrot : (∑ j : Fin g, min (s (j + 1)) 0) = ∑ j, min (s j) 0 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin g)) (fun j => min (s j) 0)
  have hsum : ∑ j, t j = ∑ j, s j := by
    dsimp only [t]
    rw [Finset.sum_add_distrib, hrot, ← Finset.sum_add_distrib]
    simp only [max_add_min, add_zero]
  calc
    ∑ j, s j = ∑ j, t j := hsum.symm
    _ = (∑ j ∈ Finset.univ.erase (0 : Fin g), t j) + t 0 :=
      (Finset.sum_erase_add Finset.univ t (Finset.mem_univ 0)).symm
    _ ≤ t 0 := add_le_of_nonpos_left (Finset.sum_nonpos (fun j hj => h j (Finset.mem_erase.mp hj).1))

/-- The distinguished port of block zero is a port of the coupled matrix. This direction
does not require oddness or admissibility of the original matrix. -/
theorem port_hasPort (hP : HasPort R p) (hc : 0 < c) (hc1 : c ≤ 1) :
    HasPort (portMatrix (g := g) R p c) (0, p) := by
  intro z hsum hother
  have hbound := sum_le_at_zero (charge z) (fun j hj =>
    block_cancel hP hc.le hc1 (fun i => hother (j, i) (fun he => hj (congrArg Prod.fst he))))
  have hpos : 0 < ∑ j, charge z j := by simpa only [Fintype.sum_prod_type, charge] using hsum
  have hzero : 0 < charge z 0 := by
    by_contra! hz
    rw [max_eq_right hz] at hbound
    omega
  have hport := block_port (c := c) hP hzero (fun i hi =>
    hother (0, i) (fun he => hi (congrArg Prod.snd he)))
  rw [max_eq_left hzero.le] at hbound
  calc
    (∑ a, (z a : ℚ)) = ((∑ j, charge z j : ℤ) : ℚ) := by
      simp only [Fintype.sum_prod_type, charge, Int.cast_sum]
    _ ≤ (charge z 0 : ℚ) + ((min (charge z (0 + 1)) 0 : ℤ) : ℚ) := by exact_mod_cast hbound
    _ ≤ (charge z 0 : ℚ) + c * (charge z (0 + 1) : ℚ) :=
      add_le_add_right (min_le_coupling hc.le hc1 _) _
    _ ≤ _ := hport

open scoped Fin.NatCast in
/-- A positive entry stays positive after any even number of steps. One more step
completes the odd cycle and would make that same entry negative. -/
private theorem eq_zero_of_odd_cycle (hg : Odd g) (s : Fin g → ℤ)
    (hp : ∀ j, 0 < s j → s (j + 1) < 0) (hn : ∀ j, s j < 0 → 0 < s (j + 1)) :
    ∀ j, s j = 0 := by
  obtain ⟨k, hk⟩ := hg
  have hnpos (a : Fin g) (ha : 0 < s a) : False := by
    have heven (n : ℕ) : 0 < s (a + ((2 * n : ℕ) : Fin g)) := by
      induction n with
      | zero => simpa using ha
      | succ n ih =>
        simpa only [Nat.mul_succ, Nat.cast_add, Nat.cast_ofNat, add_assoc, one_add_one_eq_two]
          using hn _ (hp _ ih)
    have hlast := hp _ (heven k)
    have hwrap : a + ((2 * k : ℕ) : Fin g) + 1 = a := by
      rw [add_assoc, ← Nat.cast_add_one, ← hk, Fin.natCast_self, add_zero]
    rw [hwrap] at hlast
    exact ha.asymm hlast
  intro j
  rcases lt_trichotomy (s j) 0 with hj | hj | hj
  · exact (hnpos _ (hn j hj)).elim
  · exact hj
  · exact (hnpos j hj).elim

/-- Odd cyclic coupling preserves admissibility. Once all charges vanish, the coupling
term disappears, and inner admissibility applies separately to every block. -/
theorem port_admissible (hP : HasPort R p) (hR : Admissible R) (hc : 0 < c) (hc1 : c ≤ 1)
    (hg : Odd g) : Admissible (portMatrix (g := g) R p c) := by
  intro z hz
  change ∀ a, |portOutput R p c z a| < 1 at hz
  have hstep (v : Fin g × ι → ℤ) (hv : ∀ a, |portOutput R p c v a| < 1)
      (j : Fin g) (hj : 0 < charge v j) : charge v (j + 1) < 0 := by
    have h := block_cancel hP hc.le hc1 (fun i => (abs_lt.mp (hv (j, i))).2)
    omega
  have hnegout : portOutput R p c (-z) = -(portOutput R p c z) := by
    simp only [portOutput, Pi.neg_apply, Int.cast_neg]
    exact Matrix.mulVec_neg (fun a => (z a : ℚ)) _
  have hneg (j : Fin g) : charge (-z) j = -charge z j := by simp [charge]
  have hn := hstep (-z) (fun a => by simpa only [hnegout, Pi.neg_apply, abs_neg] using hz a)
  have hzero := eq_zero_of_odd_cycle hg (charge z) (hstep z hz) (fun j hj => by
    simpa only [hneg, neg_lt_zero] using hn j (by simpa only [hneg, neg_pos] using hj))
  funext ⟨j, i⟩
  have hblock : (fun k => z (j, k)) = 0 := hR _ (by
    intro k
    simpa [portOutput_apply, hzero] using hz (j, k))
  exact congrFun hblock i

end Erdos1.Port
