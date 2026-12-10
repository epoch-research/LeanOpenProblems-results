import Submission.Frame
import Submission.SupportCert

/-! A strict supporting linear form for each of the 336 labels.

The integer certificate is at scale `2 * 10^40`. First bound the discrepancy of
both coordinates at that scale, then spend the corresponding projection error
at **both** ends of each comparison. Only the right-wing pins need separate
certificate rows: inverse dihedral motions carry every other pin to one of them.
-/

namespace Polygon97
noncomputable section
namespace SupportCalc

/-- Both coordinates of `k*p` differ from the integer center by at most `e`. -/
private def InBox (k e : ℝ) (p : Pt) (z : IP) : Prop :=
  |k*p.1 - (z.1:ℝ)| ≤ e ∧ |k*p.2 - (z.2:ℝ)| ≤ e

private def Moderate (z : IP) : Prop := |z.1| ≤ 10^21 ∧ |z.2| ≤ 10^21

private theorem moderateG (i : Fin 8) : Moderate (gCode i) := by
  unfold Moderate
  fin_cases i <;> decide +kernel

private theorem moderateQ (j : Fin 7) : Moderate (qCode j) := by
  unfold Moderate
  fin_cases j <;> decide +kernel

private theorem product_error {x y X Y : ℝ} (hx : |x-X| ≤ 2) (hy : |y-Y| ≤ 2)
    (hX : |X| ≤ 10^21) (hY : |Y| ≤ 10^21) : |x*y-X*Y| ≤ 10^22 := by
  have hy' : |y| ≤ 10^21 + 2 := by
    calc |y| = |Y + (y-Y)| := by rw [add_sub_cancel]
         _ ≤ _ := (abs_add_le _ _).trans (add_le_add hY hy)
  calc |x*y-X*Y| = |(x-X)*y + X*(y-Y)| := by congr 1; ring
       _ ≤ |(x-X)*y| + |X*(y-Y)| := abs_add_le _ _
       _ ≤ 2*(10^21+2) + 10^21*2 := by
         simp only [abs_mul]
         exact add_le_add (mul_le_mul hx hy' (abs_nonneg _) (by norm_num))
           (mul_le_mul hX hy (abs_nonneg _) (by norm_num))
       _ ≤ _ := by norm_num

private theorem cmul_box {p q : Pt} {P Q : IP} (hp : Near p P) (hq : Near q Q)
    (hP : Moderate P) (hQ : Moderate Q) : InBox (10^40) (10^23) (cmul p q) (zmul P Q) := by
  have hP₁ : |(P.1:ℝ)| ≤ 10^21 := by exact_mod_cast hP.1
  have hP₂ : |(P.2:ℝ)| ≤ 10^21 := by exact_mod_cast hP.2
  have hQ₁ : |(Q.1:ℝ)| ≤ 10^21 := by exact_mod_cast hQ.1
  have hQ₂ : |(Q.2:ℝ)| ≤ 10^21 := by exact_mod_cast hQ.2
  have h₁₁ := abs_le.mp (product_error hp.1 hq.1 hP₁ hQ₁)
  have h₂₂ := abs_le.mp (product_error hp.2 hq.2 hP₂ hQ₂)
  have h₁₂ := abs_le.mp (product_error hp.1 hq.2 hP₁ hQ₂)
  have h₂₁ := abs_le.mp (product_error hp.2 hq.1 hP₂ hQ₁)
  dsimp [InBox, cmul, zmul]
  push_cast
  constructor
  · rw [abs_le]
    constructor <;> linarith only [h₁₁.1, h₁₁.2, h₂₂.1, h₂₂.2]
  · rw [abs_le]
    constructor <;> linarith only [h₁₂.1, h₁₂.2, h₂₁.1, h₂₁.2]

private theorem reflection_box {k e : ℝ} {p : Pt} {z : IP} (c : Bool) (h : InBox k e p z) :
    InBox k e (if c then cj p else p) (zrefl c z) := by
  cases c
  · exact h
  · refine ⟨h.1,?_⟩
    change |k * (-p.2) - ((-z.2 : ℤ):ℝ)| ≤ e
    rw [Int.cast_neg, show k * (-p.2) - -(z.2:ℝ) = -(k*p.2-z.2) by ring, abs_neg]
    exact h.2

private theorem rotation_box {p : Pt} {z : IP} (r : Fin 3) (h : InBox (10^40) (10^23) p z) :
    InBox (2*10^40) (10^24) (rot r p) (zrot r z) := by
  have hx := abs_le.mp h.1
  have hy := abs_le.mp h.2
  unfold InBox rot zrot
  split_ifs <;> dsimp <;> push_cast <;> constructor <;> rw [abs_le] <;>
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

private theorem site_box (g : Fin 8 → Pt) (q : Fin 7 → Pt)
    (hg : ∀ i, Near (g i) (gCode i)) (hq : ∀ j, Near (q j) (qCode j)) (a : Label) :
    InBox (2*10^40) (10^24) (site g q a) (center a) :=
  rotation_box _ (reflection_box _ (cmul_box (hq _) (hg _) (moderateQ _) (moderateG _)))

private theorem projection_box (v : IP) {p : Pt} {z : IP}
    (h : InBox (2*10^40) (10^24) p z) :
    |(2*10^40)*((v.1:ℝ)*p.1+(v.2:ℝ)*p.2) - (zdot v z : ℝ)| ≤ (allowance v : ℝ) := by
  calc
    _ = |(v.1:ℝ)*((2*10^40)*p.1-z.1) + (v.2:ℝ)*((2*10^40)*p.2-z.2)| := by
      congr 1
      simp only [zdot, Int.cast_add, Int.cast_mul]
      ring
    _ ≤ |(v.1:ℝ)*((2*10^40)*p.1-z.1)| + |(v.2:ℝ)*((2*10^40)*p.2-z.2)| := abs_add_le _ _
    _ ≤ |(v.1:ℝ)| *(10^24) + |(v.2:ℝ)| *(10^24) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))
    _ = _ := by norm_num [allowance, add_mul]

private theorem base_exposed (g : Fin 8 → Pt) (q : Fin 7 → Pt)
    (hg : ∀ i, Near (g i) (gCode i)) (hq : ∀ j, Near (q j) (qCode j)) (j : Fin 7) (i : Fin 8) :
    ∃ s t : ℝ, ∀ b : Label, b ≠ base j i →
      s*(site g q b).1 + t*(site g q b).2 <
        s*(site g q (base j i)).1 + t*(site g q (base j i)).2 := by
  let v := normal j i
  refine ⟨(v.1:ℝ), (v.2:ℝ), ?_⟩
  intro b hb
  have ha := (abs_le.mp (projection_box v (site_box g q hg hq (base j i)))).1
  have hb' := (abs_le.mp (projection_box v (site_box g q hg hq b))).2
  have hgap : (zdot v (center b):ℝ) + 2*(allowance v:ℝ) < (zdot v (center (base j i)):ℝ) := by
    exact_mod_cast gap j i b hb
  apply (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2*10^40)).mp
  linarith only [ha,hb',hgap]

/-- The inverse of the pin's own rotation/reflection. Applying it to the whole
configuration takes that pin back to its unrotated, unreflected label. -/
private def back (c : Bool) (r : Fin 3) (p : Pt) : Pt :=
  let u := rot (-r) p
  if c then cj u else u

private def relative (c : Bool) (r : Fin 3) (b : Label) : Label :=
  (b.1, b.2.1, c.xor b.2.2.1, if c then r - b.2.2.2 else b.2.2.2 - r)

private theorem rot_comp (r t : Fin 3) (p : Pt) : rot r (rot t p) = rot (r+t) p := by
  fin_cases r <;> fin_cases t <;> apply Prod.ext <;> norm_num [rot, Fin.add_def, Fin.ext_iff] <;> ring

private theorem cj_rot (t : Fin 3) (p : Pt) : cj (rot t p) = rot (-t) (cj p) := by
  fin_cases t <;> apply Prod.ext <;> norm_num [rot, cj, Fin.neg_def, Fin.ext_iff] <;> ring

private theorem back_site (c : Bool) (r : Fin 3) (g : Fin 8 → Pt) (q : Fin 7 → Pt) (b : Label) :
    back c r (site g q b) = site g q (relative c r b) := by
  have cc (w : Pt) : cj (cj w) = w := by simp [cj]
  rcases b with ⟨j,i,d,t⟩
  cases c <;> cases d <;>
    simp [back, site, relative, rot_comp, cj_rot, cc, sub_eq_add_neg, add_comm]

private theorem relative_self (a : Label) :
    relative a.2.2.1 a.2.2.2 a = base a.1 a.2.1 := by
  rcases a with ⟨j,i,c,r⟩
  cases c <;> simp [relative, base]

private theorem relative_ne (a b : Label) (h : b ≠ a) :
    relative a.2.2.1 a.2.2.2 b ≠ base a.1 a.2.1 := by
  rcases a with ⟨j,i,c,r⟩
  rcases b with ⟨k,l,d,t⟩
  cases c <;> cases d <;> simp_all [relative, base, sub_eq_zero, eq_comm]

private theorem back_form (c : Bool) (r : Fin 3) (s t : ℝ) :
    ∃ u v : ℝ, ∀ p : Pt, u*p.1 + v*p.2 = s*(back c r p).1 + t*(back c r p).2 := by
  refine ⟨s*(back c r (1,0)).1 + t*(back c r (1,0)).2,
    s*(back c r (0,1)).1 + t*(back c r (0,1)).2, ?_⟩
  intro p
  cases c <;> fin_cases r <;> norm_num [back, cj, rot, Fin.neg_def, Fin.ext_iff] <;> ring

end SupportCalc

open SupportCalc in
/-- Every labelled site is strictly exposed, uniformly for all choices in the given boxes. -/
theorem frameSupports (g : Fin 8 → Pt) (q : Fin 7 → Pt)
    (hg : ∀ i, Near (g i) (gCode i)) (hq : ∀ j, Near (q j) (qCode j)) (a : Label) :
    ∃ s t : ℝ, ∀ b : Label, b ≠ a →
      s*(site g q b).1 + t*(site g q b).2 < s*(site g q a).1 + t*(site g q a).2 := by
  obtain ⟨s,t,hs⟩ := base_exposed g q hg hq a.1 a.2.1
  obtain ⟨u,v,hform⟩ := back_form a.2.2.1 a.2.2.2 s t
  refine ⟨u,v,?_⟩
  intro b hb
  rw [hform, hform, back_site, back_site, relative_self]
  exact hs _ (relative_ne a b hb)

end
end Polygon97
