import Submission.E66BitCylinder
import Submission.E66NearRow

/-!
# Crude mixed native fiber bound on actual integer pairs

Common physical links impose two *unshifted* native parabolas with their own
reflected tags. Every other bit is free before any shift averaging. Optionally
install disjoint **raw** native slots for a bottom tag or an exceptional wrapper.
There is no condition on a raw slot's parabola or its prospective shift address.
-/

noncomputable section
namespace E66BadFiber
open E66Layout E66NearRow Finset
open scoped E66NearRow

abbrev Index (C : Finset Link) (R : Finset Slot) := C ⊕ (C ⊕ R)

def window {C : Finset Link} {R : Finset Slot} : Index C R → Slot
  | .inl e => e.val.xs
  | .inr (.inl e) => e.val.ys
  | .inr (.inr s) => s.val

/-- The actual congruence for just this link. Unlike `allowedAt`, it does not
require any other (in particular raw/shifted) graph to pass. -/
def Flat (P : SitePlan) (e : Link) (i a : ℕ) : Prop :=
  P.denom e i * P.dat e.ys a ≡ (P.dat e.xs a)^2 [MOD P.prime e.bits]

theorem flat_of_curve {P : SitePlan} {τ : Shift} {e : Link} {t j i a : ℕ}
    (hc : P.curve τ t j i e (P.dat e.xs a) (P.dat e.ys a)) (ho : P.offset τ t j i e = 0) :
    Flat P e i a := by simpa only [SitePlan.curve, Flat, ho, mul_zero, add_zero] using hc

theorem Flat.y_eq {P : SitePlan} {e : Link} {i a : ℕ} (h : Flat P e i a) (hu : slope P e i ≠ 0) :
    actualY P e a = actualX P e a ^ 2 / slope P e i := by
  apply (eq_div_iff hu).mpr
  change (P.dat e.ys a : ZMod (P.prime e.bits)) * (P.denom e i : ZMod (P.prime e.bits)) = (P.dat e.xs a : ZMod (P.prime e.bits))^2
  rw [mul_comm, ← Nat.cast_mul, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr h

/-- The larger physical comparison grid may contain a finer macro as a clip. Only
one top quotient is needed: the second site is uniquely `n-a`. -/
structure Chart (P : SitePlan) where
  T : ℕ
  n : ℕ
  J : ℕ
  leftEra : ℕ
  rightEra : ℕ
  M : ℕ
  posM : 0 < M
  leftDvd : P.tagMod leftEra ∣ M
  rightDvd : P.tagMod rightEra ∣ M
  common : Finset Link
  raw : Finset Slot
  placed : E66BitCylinder.Placed T (@window common raw)

namespace Chart
variable {P : SitePlan} (D : Chart P)

abbrev I := Index D.common D.raw
abbrev slot : D.I → Slot := window
abbrev Q := 2^D.T
abbrev z (x : ℕ × ℕ) := x.1 % D.M
abbrev leftTag (z : ℕ) := z % P.tagMod D.leftEra
abbrev rightTag (z : ℕ) := E66Slot.reflectDigit D.M D.n z % P.tagMod D.rightEra

/-- Physical, before any independent vertical-shift gate or Bernoulli test. -/
structure Primitive (x : ℕ × ℕ) : Prop where
  total : x.1 + x.2 = D.n
  block : x.1 / D.Q = D.J
  left : ∀ e ∈ D.common, Flat P e (P.tag D.leftEra x.1) x.1
  right : ∀ e ∈ D.common, Flat P e (P.tag D.rightEra x.2) x.2

/-- Accessor for the literal host. No equality of the two endpoints' own macro
indices, shifts, tags, eras, or entire layouts is required. -/
theorem primitive_of_allowed {τ : Shift} {a b : ℕ} (hn : a+b = D.n) (hj : a/D.Q = D.J)
    (ha : P.allowedAt τ D.leftEra a) (hb : P.allowedAt τ D.rightEra b)
    (hl : D.common ⊆ (P.layout D.leftEra).links \ P.active D.leftEra)
    (hr : D.common ⊆ (P.layout D.rightEra).links \ P.active D.rightEra) : D.Primitive (a,b) := by
  refine ⟨hn,hj,?_,?_⟩
  · intro e he
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hl he)
    exact flat_of_curve (ha e h₁) (by simp [SitePlan.offset,h₂])
  · intro e he
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hr he)
    exact flat_of_curve (hb e h₁) (by simp [SitePlan.offset,h₂])

/-- Exact reductions of both actual site tags on one wide residue. -/
theorem tags {x : ℕ × ℕ} (hn : x.1+x.2=D.n) :
    P.tag D.leftEra x.1 = D.leftTag (D.z x) ∧ P.tag D.rightEra x.2 = D.rightTag (D.z x) := by
  have hr := E66Slot.partner_pad D.posM hn
  constructor
  · exact (Nat.mod_mod_of_dvd _ D.leftDvd).symm
  · change x.2 % P.tagMod D.rightEra = _
    rw [← Nat.mod_mod_of_dvd x.2 D.rightDvd]
    exact congrArg (· % P.tagMod D.rightEra) hr

/-- Only the two actual reduced tags in the indicated wide cell matter. -/
def Units (z : ℕ) : Prop := ∀ e ∈ D.common,
  slope P e (D.leftTag z) ≠ 0 ∧ slope P e (D.rightTag z) ≠ 0 ∧
  slope P e (D.leftTag z) + slope P e (D.rightTag z) ≠ 0

def roots (e : Link) (z : ℕ) : Finset (ZMod (P.prime e.bits)) :=
  (univ : Finset (Pose × Pose)).biUnion (fun q ↦ row P e (D.leftTag z) (D.rightTag z) D.n q.1 q.2)

theorem card_roots {e : Link} (he : e ∈ D.common) {z : ℕ} (hu : D.Units z) :
    (D.roots e z).card ≤ 32 := by
  obtain ⟨hA,hB,hAB⟩ := hu e he
  calc
    _ ≤ ∑ q : Pose × Pose, (row P e (D.leftTag z) (D.rightTag z) D.n q.1 q.2).card := card_biUnion_le
    _ ≤ ∑ _ : Pose × Pose, 2 := sum_le_sum (fun q _ ↦ card_row_le_two P e _ _ D.n q.1 q.2 hA hB hAB)
    _ = 32 := by decide

theorem Primitive.root_and_y {x : ℕ × ℕ} (h : D.Primitive x) {e : Link} (he : e ∈ D.common)
    {z : ℕ} (hz : D.z x = z) (hu : D.Units z) :
    actualX P e x.1 ∈ D.roots e z ∧ actualY P e x.1 = actualX P e x.1 ^ 2 / slope P e (D.leftTag z) := by
  have ht := D.tags h.total
  rw [hz] at ht
  obtain ⟨hA,hB,_⟩ := hu e he
  have hl := h.left e he; have hr := h.right e he
  rw [ht.1] at hl; rw [ht.2] at hr
  refine ⟨mem_biUnion.mpr ⟨(pose P e.xs x.1 x.2, pose P e.ys x.1 x.2),mem_univ _,?_⟩, hl.y_eq hA⟩
  have hX : actualX P e x.1 + actualX P e x.2 = targetX P e D.n (pose P e.xs x.1 x.2) := actual_add P e.xs h.total
  have hY : actualY P e x.1 + actualY P e x.2 = targetY P e D.n (pose P e.ys x.1 x.2) := actual_add P e.ys h.total
  change _ ∈ E66Parabola.fiber _ _ _ _
  rw [E66Parabola.mem_fiber]
  rw [← hX, add_sub_cancel_left, ← hl.y_eq hA, ← hr.y_eq hB]
  exact hY

/-- One actual source code for pads/repeats and common roots plus *unconstrained*
raw native digits. The entire remainder of the binary word is left unobserved. -/
theorem card_cell {E : Finset (ℕ × ℕ)} {z : ℕ} (U V : D.I → Finset ℕ)
    (prim : ∀ x ∈ E, D.Primitive x) (tag : ∀ x ∈ E, D.z x = z) (hu : D.Units z)
    (mask : ∀ x ∈ E, ∀ i, P.pad (D.slot i) x.1 ∈ U i ∧ P.rep (D.slot i) x.1 ∈ V i) :
    E.card * (∏ i, (D.slot i).radix) ≤
      (∏ i, (U i).card * (V i).card) * (32^D.common.card * ∏ r : D.raw, P.prime r.val.bits) * D.Q := by
  classical
  let B := ((i : D.I) → ↥(U i) × ↥(V i)) ×
    (((e : D.common) → ↥(D.roots e.val z)) × ((r : D.raw) → Fin (P.prime r.val.bits)))
  let enc : E → B := fun x ↦
    (fun i ↦ (⟨_,(mask _ x.property i).1⟩,⟨_,(mask _ x.property i).2⟩),
      (fun e ↦ ⟨_,((prim _ x.property).root_and_y D e.property (tag _ x.property) hu).1⟩,
       fun r ↦ ⟨P.dat r.val x.val.1, Nat.mod_lt _ (P.isPrime _).pos⟩))
  have h := E66BitCylinder.card_code D.placed E enc (fun x hx ↦ (prim x hx).total)
    (fun x hx ↦ (prim x hx).block) (by
      intro x y eq i
      have hw : wrap P (D.slot i) x.val.1 = wrap P (D.slot i) y.val.1 :=
        congrArg (fun c : B ↦ ((c.1 i).1.val,(c.1 i).2.val)) eq
      rw [← packActual_actual P _ x.val.1, ← packActual_actual P _ y.val.1, hw]
      congr 1
      rcases i with e | (e | r)
      · exact congrArg (fun c : B ↦ (c.2.1 e).val) eq
      · have hx := ((prim _ x.property).root_and_y D e.property (tag _ x.property) hu).2
        have hy := ((prim _ y.property).root_and_y D e.property (tag _ y.property) hu).2
        have hr := congrArg (fun c : B ↦ (c.2.1 e).val) eq
        change actualY P e.val x.val.1 = actualY P e.val y.val.1
        rw [hx, hy]; exact congrArg (fun k ↦ k^2 / slope P e.val (D.leftTag z)) hr
      · have hr := congrArg (fun c : B ↦ (c.2.2 r).val) eq
        exact congrArg (fun k : ℕ ↦ (k : ZMod (P.prime r.val.bits))) hr)
  have hr : (∏ e : D.common, (D.roots e.val z).card) ≤ 32^D.common.card := calc
    _ ≤ ∏ _ : D.common, 32 := prod_le_prod (by simp) (fun e _ ↦ D.card_roots e.property hu)
    _ = _ := by simp
  apply h.trans
  simp only [B, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, Fintype.card_fin]
  gcongr

/-- Multiply mass by this common-link price, then compare to one full physical word. -/
def scale : ℝ := (∏ e : D.common, (P.prime e.val.bits : ℝ)^2) / (D.Q : ℝ)

def factor (i : D.I) (U V : Finset ℕ) : ℝ :=
  P.prime (D.slot i).bits * ((U.card : ℝ) * V.card) / ((D.slot i).radix : ℝ)

theorem scale_pos : 0 < D.scale := by
  unfold scale; apply div_pos (prod_pos fun _ _ ↦ pow_pos (Nat.cast_pos.mpr (P.isPrime _).pos) _) (by positivity)

theorem factor_nonneg (i : D.I) (U V : Finset ℕ) : 0 ≤ D.factor i U V := by unfold factor; positivity

private theorem primes_eq : (∏ i, (P.prime (D.slot i).bits : ℝ)) =
    (∏ e : D.common, (P.prime e.val.bits : ℝ)^2) * ∏ r : D.raw, (P.prime r.val.bits : ℝ) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, prod_pow, pow_two, mul_assoc]; rfl

/-- Fixed-tag normalized fiber estimate. No term indexed by the complementary
raw bits appears; raw windows counted on purpose have exactly one free data digit. -/
theorem card_cell_scaled {E : Finset (ℕ × ℕ)} {z : ℕ} (U V : D.I → Finset ℕ)
    (prim : ∀ x ∈ E, D.Primitive x) (tag : ∀ x ∈ E, D.z x = z) (hu : D.Units z)
    (mask : ∀ x ∈ E, ∀ i, P.pad (D.slot i) x.1 ∈ U i ∧ P.rep (D.slot i) x.1 ∈ V i) :
    (E.card : ℝ) * D.scale ≤ 32^D.common.card * ∏ i, D.factor i (U i) (V i) := by
  have h := D.card_cell U V prim tag hu mask
  have hc : (E.card : ℝ) * (∏ i, ((D.slot i).radix : ℝ)) ≤
      (∏ i, (↑(U i).card : ℝ) * (V i).card) * ((32:ℝ)^D.common.card * ∏ r : D.raw, (P.prime r.val.bits : ℝ)) * D.Q := by exact_mod_cast h
  let price := ∏ e : D.common, (P.prime e.val.bits : ℝ)^2
  have hprice : 0 ≤ price := prod_nonneg (fun _ _ ↦ sq_nonneg _)
  have hQ : 0 < (D.Q : ℝ) := by positivity
  have hW : 0 < ∏ i, ((D.slot i).radix : ℝ) := prod_pos (fun i _ ↦ Nat.cast_pos.mpr (D.slot i).radix_pos)
  simp only [scale, factor, prod_div_distrib, prod_mul_distrib, D.primes_eq, ← mul_div_assoc]
  apply (div_le_div_iff₀ hQ hW).2
  change 0 ≤ ∏ e : D.common, (P.prime e.val.bits : ℝ)^2 at hprice
  rw [prod_mul_distrib] at hc
  convert mul_le_mul_of_nonneg_right hc hprice using 1 <;> ring

/-- Weighted bridge on actual pairs, partitioned by their *actual* wide residue.
`E` can be any clip (second macro, original strict order, era/near cuts, etc.).
The majorant is per tag, not an assumed estimate for the mass of any fiber. -/
theorem weighted {E : Finset (ℕ × ℕ)} (Z : Finset ℕ) (U V : ℕ → D.I → Finset ℕ)
    (w : ℕ × ℕ → ℝ) (cap : ℕ → ℝ)
    (prim : ∀ x ∈ E, D.Primitive x) (tag : ∀ x ∈ E, D.z x ∈ Z)
    (hu : ∀ z ∈ Z, D.Units z) (hcap : ∀ z ∈ Z, 0 ≤ cap z) (hw : ∀ x ∈ E, w x ≤ cap (D.z x))
    (mask : ∀ x ∈ E, ∀ i, P.pad (D.slot i) x.1 ∈ U (D.z x) i ∧ P.rep (D.slot i) x.1 ∈ V (D.z x) i) :
    (∑ x ∈ E, w x) * D.scale ≤ 32^D.common.card * ∑ z ∈ Z, cap z * ∏ i, D.factor i (U z i) (V z i) := by
  classical
  rw [← sum_fiberwise_of_maps_to tag w, sum_mul, mul_sum]
  apply sum_le_sum; intro z hz
  let F := E.filter (fun x ↦ D.z x = z)
  have hc := D.card_cell_scaled (E := F) (U z) (V z) (fun x hx ↦ prim x (mem_filter.mp hx).1)
    (fun _ hx ↦ (mem_filter.mp hx).2) (hu z hz) (fun x hx i ↦ by
      obtain ⟨hm,he⟩ := mem_filter.mp hx; simpa only [← he] using mask x hm i)
  have hs : ∑ x ∈ F, w x ≤ F.card * cap z := calc
    _ ≤ ∑ _ ∈ F, cap z := sum_le_sum (fun x hx ↦ (hw x (mem_filter.mp hx).1).trans_eq (congrArg cap (mem_filter.mp hx).2))
    _ = _ := by simp
  calc
    _ ≤ ((F.card : ℝ) * cap z) * D.scale := mul_le_mul_of_nonneg_right hs D.scale_pos.le
    _ = cap z * (F.card * D.scale) := by ring
    _ ≤ cap z * _ := mul_le_mul_of_nonneg_left hc (hcap z hz)
    _ = _ := by ring

end Chart
end E66BadFiber
