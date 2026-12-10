import FormalConjecturesUtil

/-!
# Arithmetic bounds for an anchor pair

The essential denominator of an anchor pair is its sum divided by the gcd of
its sum and its natural-number distance.  The main product bound holds for all
natural numbers, without positivity or distinctness assumptions.
-/

namespace Erdos126Anchor

/-- The reduced denominator associated with the sum and distance of a pair. -/
def essentialDenom (c x : ℕ) : ℕ :=
  (c + x) / Nat.gcd (c + x) (Nat.dist c x)

lemma essentialDenom_comm (c x : ℕ) : essentialDenom c x = essentialDenom x c := by
  simp only [essentialDenom, Nat.add_comm c x, Nat.dist_comm c x]

lemma essentialDenom_mul_gcd (c x : ℕ) :
    essentialDenom c x * Nat.gcd (c + x) (Nat.dist c x) = c + x :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left (c + x) (Nat.dist c x))

lemma essentialDenom_dvd_add (c x : ℕ) : essentialDenom c x ∣ c + x :=
  ⟨Nat.gcd (c + x) (Nat.dist c x), (essentialDenom_mul_gcd c x).symm⟩

lemma essentialDenom_le_add (c x : ℕ) : essentialDenom c x ≤ c + x :=
  Nat.div_le_self _ _

lemma essentialDenom_pos {c x : ℕ} (hadd : 0 < c + x) : 0 < essentialDenom c x :=
  Nat.div_gcd_pos_of_pos_left (Nat.dist c x) hadd

lemma one_le_essentialDenom {c x : ℕ} (hadd : 0 < c + x) : 1 ≤ essentialDenom c x :=
  essentialDenom_pos hadd

lemma essentialDenom_pos_of_pos_left {c x : ℕ} (hc : 0 < c) :
    0 < essentialDenom c x :=
  essentialDenom_pos (by omega)

lemma essentialDenom_pos_of_pos_right {c x : ℕ} (hx : 0 < x) :
    0 < essentialDenom c x :=
  essentialDenom_pos (by omega)

/-- A positive, distinct pair has essential denominator at least two. -/
lemma two_le_essentialDenom {c x : ℕ} (hc : 0 < c) (hx : 0 < x) (hcx : c ≠ x) :
    2 ≤ essentialDenom c x := by
  have hdlt : Nat.gcd (c + x) (Nat.dist c x) < c + x := by
    refine lt_of_le_of_lt (Nat.gcd_le_right (c + x) (Nat.dist_pos_of_ne hcx)) ?_
    unfold Nat.dist
    omega
  have hqpos := essentialDenom_pos (by omega : 0 < c + x)
  have hmul := essentialDenom_mul_gcd c x
  by_contra hq
  have hqeq : essentialDenom c x = 1 := by omega
  rw [hqeq, one_mul] at hmul
  omega

/-- The gcd of the sum and distance divides twice the gcd of the inputs. -/
lemma gcd_add_dist_dvd_two_mul_gcd (c x : ℕ) :
    Nat.gcd (c + x) (Nat.dist c x) ∣ 2 * Nat.gcd c x := by
  have hsum := Nat.gcd_dvd_left (c + x) (Nat.dist c x)
  have hdist := Nat.gcd_dvd_right (c + x) (Nat.dist c x)
  have hadd := Nat.dvd_add hsum hdist
  have hsub := Nat.dvd_sub hsum hdist
  rcases le_total c x with h | h
  · have hd : Nat.dist c x = x - c := Nat.dist_eq_sub_of_le h
    have heqadd : c + x + Nat.dist c x = 2 * x := by omega
    have heqsub : c + x - Nat.dist c x = 2 * c := by omega
    rw [heqadd] at hadd
    rw [heqsub] at hsub
    simpa only [Nat.gcd_mul_left] using Nat.dvd_gcd hsub hadd
  · have hd : Nat.dist c x = c - x := Nat.dist_eq_sub_of_le_right h
    have heqadd : c + x + Nat.dist c x = 2 * c := by omega
    have heqsub : c + x - Nat.dist c x = 2 * x := by omega
    rw [heqadd] at hadd
    rw [heqsub] at hsub
    simpa only [Nat.gcd_mul_left] using Nat.dvd_gcd hadd hsub

/-- The sum of the primitive inputs is at most twice the essential denominator. -/
lemma primitive_add_le_two_mul_essentialDenom (c x : ℕ) :
    c / Nat.gcd c x + x / Nat.gcd c x ≤ 2 * essentialDenom c x := by
  by_cases hg : Nat.gcd c x = 0
  · rcases Nat.gcd_eq_zero_iff.mp hg with ⟨rfl, rfl⟩
    simp [essentialDenom]
  have hgpos : 0 < Nat.gcd c x := Nat.pos_of_ne_zero hg
  have hdle : Nat.gcd (c + x) (Nat.dist c x) ≤ 2 * Nat.gcd c x :=
    Nat.le_of_dvd (by omega) (gcd_add_dist_dvd_two_mul_gcd c x)
  apply Nat.le_of_mul_le_mul_right (c := Nat.gcd c x) _ hgpos
  calc
    (c / Nat.gcd c x + x / Nat.gcd c x) * Nat.gcd c x = c + x := by
      rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left c x),
        Nat.div_mul_cancel (Nat.gcd_dvd_right c x)]
    _ = essentialDenom c x * Nat.gcd (c + x) (Nat.dist c x) :=
      (essentialDenom_mul_gcd c x).symm
    _ ≤ essentialDenom c x * (2 * Nat.gcd c x) := Nat.mul_le_mul_left _ hdle
    _ = (2 * essentialDenom c x) * Nat.gcd c x := by ring

/-- The product of the primitive inputs is bounded by the square of the
essential denominator.  Positivity and distinctness are not needed. -/
theorem primitive_mul_le_essentialDenom_sq (c x : ℕ) :
    (c / Nat.gcd c x) * (x / Nat.gcd c x) ≤ essentialDenom c x ^ 2 := by
  have hsq : (c / Nat.gcd c x + x / Nat.gcd c x) ^ 2 ≤
      (2 * essentialDenom c x) ^ 2 := by
    gcongr
    exact primitive_add_le_two_mul_essentialDenom c x
  nlinarith [four_mul_le_sq_add (c / Nat.gcd c x) (x / Nat.gcd c x)]


end Erdos126Anchor

/- A finite gcd-one anchor set controls every member by essential denominators. -/

namespace Erdos126Anchor

lemma div_gcd_finset_dvd_prod (C : Finset ℕ) {x : ℕ} (hx : 0 < x) :
    x / Nat.gcd (C.gcd id) x ∣ ∏ c ∈ C, x / Nat.gcd c x := by
  induction C using Finset.induction_on with
  | empty => simp [Nat.div_self hx]
  | @insert c C hc ih =>
      rw [Finset.gcd_insert, Finset.prod_insert hc]
      change x / Nat.gcd (Nat.gcd c (C.gcd id)) x ∣ _
      have hg : Nat.gcd (Nat.gcd c x) (Nat.gcd (C.gcd id) x) =
          Nat.gcd (Nat.gcd c (C.gcd id)) x := by
        simp only [Nat.gcd_assoc, Nat.gcd_left_comm, Nat.gcd_self]
      rw [← hg, ← Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_right c x)
        (Nat.gcd_dvd_right (C.gcd id) x)]
      apply Nat.lcm_dvd
      · exact Nat.dvd_mul_right _ _
      · exact ih.trans (Nat.dvd_mul_left _ _)

lemma dvd_prod_div_gcd_of_finset_gcd_eq_one (C : Finset ℕ) {x : ℕ}
    (hC : C.gcd id = 1) (hx : 0 < x) :
    x ∣ ∏ c ∈ C, x / Nat.gcd c x := by
  simpa [hC] using div_gcd_finset_dvd_prod C hx

lemma anchor_dvd_primitive_product (C : Finset ℕ) {M x : ℕ}
    (hM : M ∈ C) (hC : C.gcd id = 1) (hx : 0 < x) :
    M ∣ ∏ c ∈ C, (c / Nat.gcd c x) * (x / Nat.gcd c x) := by
  rw [Finset.prod_mul_distrib]
  have hleft : M / Nat.gcd M x ∣ ∏ c ∈ C, c / Nat.gcd c x :=
    Finset.dvd_prod_of_mem _ hM
  have hright : Nat.gcd M x ∣ ∏ c ∈ C, x / Nat.gcd c x :=
    (Nat.gcd_dvd_right M x).trans (dvd_prod_div_gcd_of_finset_gcd_eq_one C hC hx)
  simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left M x)] using
    Nat.mul_dvd_mul hleft hright

lemma anchor_le_primitive_product (C : Finset ℕ) {M x : ℕ}
    (hM : M ∈ C) (hC : C.gcd id = 1) (hpos : ∀ c ∈ C, 0 < c)
    (hx : 0 < x) :
    M ≤ ∏ c ∈ C, (c / Nat.gcd c x) * (x / Nat.gcd c x) := by
  apply Nat.le_of_dvd _ (anchor_dvd_primitive_product C hM hC hx)
  apply Finset.prod_pos
  intro c hc
  exact Nat.mul_pos (Nat.div_gcd_pos_of_pos_left x (hpos c hc))
    (Nat.div_gcd_pos_of_pos_right c hx)

theorem anchor_le_prod_essentialDenom_sq (C : Finset ℕ) {M x : ℕ}
    (hM : M ∈ C) (hC : C.gcd id = 1) (hpos : ∀ c ∈ C, 0 < c)
    (hx : 0 < x) :
    M ≤ ∏ c ∈ C, essentialDenom c x ^ 2 := by
  exact (anchor_le_primitive_product C hM hC hpos hx).trans
    (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun c _ =>
      primitive_mul_le_essentialDenom_sq c x))

#print axioms div_gcd_finset_dvd_prod
#print axioms anchor_dvd_primitive_product
#print axioms anchor_le_prod_essentialDenom_sq

end Erdos126Anchor

