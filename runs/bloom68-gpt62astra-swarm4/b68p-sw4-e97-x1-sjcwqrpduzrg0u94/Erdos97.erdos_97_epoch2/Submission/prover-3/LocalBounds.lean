import FormalConjecturesUtil

/-!
# Local scalar estimates for a four-slot quadratic

The last two slots are in the same coordinates in which the rotation is applied;
any reflection is performed before assembling the slots. Both estimates allow
arbitrary positive real denominators.
-/

namespace E97Core

/-- The two coordinates of each of two vectors, with any reflection already applied. -/
structure QuadSlots where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

/-- All four slots are bounded in absolute value by one. -/
def quadUnit (B : QuadSlots) : Prop :=
  |B.x| ≤ 1 ∧ |B.y| ≤ 1 ∧ |B.u| ≤ 1 ∧ |B.v| ≤ 1

/-- Coordinatewise bound on the difference of the two sets of slots. -/
def quadNear (X Y : QuadSlots) (r : ℝ) : Prop :=
  |X.x - Y.x| ≤ r ∧ |X.y - Y.y| ≤ r ∧ |X.u - Y.u| ≤ r ∧ |X.v - Y.v| ≤ r

noncomputable section

/-- The local quadratic, with rotation coefficients `c` and `s`. -/
def localQ (c s : ℝ) (X : QuadSlots) : ℝ :=
  X.x ^ 2 + X.y ^ 2 + X.u ^ 2 + X.v ^ 2 - 1 +
    2 * (X.x * (c * X.u - s * X.v) + X.y * (s * X.u + c * X.v))

/-- The gradient at `B`, evaluated on the increment `X - Y`, using the given coefficients. -/
def localQJ (c s : ℝ) (B X Y : QuadSlots) : ℝ :=
  2 * (B.x + c * B.u - s * B.v) * (X.x - Y.x) +
  2 * (B.y + s * B.u + c * B.v) * (X.y - Y.y) +
  2 * (B.u + c * B.x + s * B.y) * (X.u - Y.u) +
  2 * (B.v + c * B.y - s * B.x) * (X.v - Y.v)

private theorem addBound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a + b| ≤ A + B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

private theorem subBound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a - b| ≤ A + B :=
  (abs_sub _ _).trans (add_le_add ha hb)

private theorem mulBound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

/-- The error from replacing both rotation coefficients at the fixed base slots. -/
theorem localQ_coeff_bound {D c s c0 s0 : ℝ} {B : QuadSlots}
    (hD : 0 < D) (hB : quadUnit B) (hec : |c - c0| ≤ 2 / D) (hes : |s - s0| ≤ 2 / D) :
    |localQ c s B - localQ c0 s0 B| ≤ 16 / D := by
  rcases hB with ⟨hbx, hby, hbu, hbv⟩
  have term {k z w : ℝ} (hk : |k| ≤ 2 / D) (hz : |z| ≤ 1) (hw : |w| ≤ 1) :
      |k * z * w| ≤ 2 / D := by
    simpa using mulBound (mulBound hk hz) hw
  rw [show localQ c s B - localQ c0 s0 B = 2 *
    ((c - c0) * B.x * B.u - (s - s0) * B.x * B.v +
      (s - s0) * B.y * B.u + (c - c0) * B.y * B.v) by unfold localQ; ring]
  calc
    _ ≤ _ := mulBound (by norm_num : |(2 : ℝ)| ≤ 2)
      (addBound (addBound (subBound (term hec hbx hbu) (term hes hbx hbv))
        (term hes hby hbu)) (term hec hby hbv))
    _ = _ := by field_simp [hD.ne']; ring

private def halfGrad (c s : ℝ) (B : QuadSlots) : QuadSlots :=
  ⟨B.x + c * B.u - s * B.v, B.y + s * B.u + c * B.v,
   B.u + c * B.x + s * B.y, B.v + c * B.y - s * B.x⟩

private theorem addGap {a a₀ b b₀ p q : ℝ} (ha : |a - a₀| ≤ p) (hb : |b - b₀| ≤ q) :
    |a + b - (a₀ + b₀)| ≤ p + q := by
  rw [show a + b - (a₀ + b₀) = (a - a₀) + (b - b₀) by ring]
  exact addBound ha hb

private theorem subGap {a a₀ b b₀ p q : ℝ} (ha : |a - a₀| ≤ p) (hb : |b - b₀| ≤ q) :
    |a - b - (a₀ - b₀)| ≤ p + q := by
  rw [show a - b - (a₀ - b₀) = (a - a₀) - (b - b₀) by ring]
  exact subBound ha hb

private theorem coeffSlotGap {k k₀ z z₀ r t : ℝ} (hk : |k| ≤ 1) (he : |k - k₀| ≤ t)
    (hz : |z - z₀| ≤ r) (hb : |z₀| ≤ 1) : |k * z - k₀ * z₀| ≤ r + t := by
  rw [show k * z - k₀ * z₀ = k * (z - z₀) + (k - k₀) * z₀ by ring]
  simpa using addBound (mulBound hk hz) (mulBound he hb)

private theorem halfGradNear {r t c s c0 s0 : ℝ} {M B : QuadSlots}
    (hM : quadNear M B r) (hB : quadUnit B) (hc : |c| ≤ 1) (hs : |s| ≤ 1)
    (hec : |c - c0| ≤ t) (hes : |s - s0| ≤ t) :
    quadNear (halfGrad c s M) (halfGrad c0 s0 B) (3 * r + 2 * t) := by
  rcases hM with ⟨hx, hy, hu, hv⟩
  rcases hB with ⟨hbx, hby, hbu, hbv⟩
  rw [show 3 * r + 2 * t = r + (r + t) + (r + t) by ring]
  exact ⟨subGap (addGap hx (coeffSlotGap hc hec hu hbu)) (coeffSlotGap hs hes hv hbv),
         addGap (addGap hy (coeffSlotGap hs hes hu hbu)) (coeffSlotGap hc hec hv hbv),
         addGap (addGap hu (coeffSlotGap hc hec hx hbx)) (coeffSlotGap hs hes hy hby),
         subGap (addGap hv (coeffSlotGap hc hec hy hby)) (coeffSlotGap hs hes hx hbx)⟩

private theorem midSlotNear {x y b r : ℝ} (hx : |x - b| ≤ r) (hy : |y - b| ≤ r) :
    |(x + y) / 2 - b| ≤ r := by
  rcases abs_le.mp hx with ⟨hx₁, hx₂⟩
  rcases abs_le.mp hy with ⟨hy₁, hy₂⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two-point remainder after using the base gradient with approximate coefficients.
The exact quadratic difference uses the exact gradient at the coordinatewise midpoint. -/
theorem localQ_twopoint_bound {D R d c s c0 s0 : ℝ} {B X Y : QuadSlots}
    (hD : 0 < D) (hR : 0 < R) (hd : 0 ≤ d) (hB : quadUnit B) (hc : |c| ≤ 1) (hs : |s| ≤ 1)
    (hec : |c - c0| ≤ 2 / D) (hes : |s - s0| ≤ 2 / D)
    (hX : quadNear X B (1 / R)) (hY : quadNear Y B (1 / R)) (hXY : quadNear X Y d) :
    |(localQ c s X - localQ c s Y) - localQJ c0 s0 B X Y| ≤ (32 / D + 32 / R) * d := by
  let M : QuadSlots := ⟨(X.x + Y.x) / 2, (X.y + Y.y) / 2, (X.u + Y.u) / 2, (X.v + Y.v) / 2⟩
  have hM : quadNear M B (1 / R) :=
    ⟨midSlotNear hX.1 hY.1, midSlotNear hX.2.1 hY.2.1,
     midSlotNear hX.2.2.1 hY.2.2.1, midSlotNear hX.2.2.2 hY.2.2.2⟩
  let G := halfGrad c s M
  let H := halfGrad c0 s0 B
  let T := 3 * (1 / R) + 2 * (2 / D)
  have hG : quadNear G H T := halfGradNear hM hB hc hs hec hes
  rw [show (localQ c s X - localQ c s Y) - localQJ c0 s0 B X Y = 2 *
      ((G.x - H.x) * (X.x - Y.x) + (G.y - H.y) * (X.y - Y.y) +
       (G.u - H.u) * (X.u - Y.u) + (G.v - H.v) * (X.v - Y.v)) by
        dsimp [localQ, localQJ, G, H, halfGrad, M]; ring]
  calc
    _ ≤ _ := mulBound (by norm_num : |(2 : ℝ)| ≤ 2)
      (addBound (addBound (addBound (mulBound hG.1 hXY.1) (mulBound hG.2.1 hXY.2.1))
        (mulBound hG.2.2.1 hXY.2.2.1)) (mulBound hG.2.2.2 hXY.2.2.2))
    _ = (32 / D + 24 / R) * d := by dsimp [T]; field_simp [hD.ne', hR.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_right (by norm_num : (24 : ℝ) ≤ 32) hR.le) _) hd

end

end E97Core

#print axioms E97Core.localQ_coeff_bound
#print axioms E97Core.localQ_twopoint_bound
