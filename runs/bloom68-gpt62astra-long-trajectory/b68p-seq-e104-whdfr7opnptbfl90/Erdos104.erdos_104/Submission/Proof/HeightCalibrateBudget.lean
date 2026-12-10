import Submission.Proof.HeightCalibrateCore

/-! Surviving seed labels and the actual coordinatewise maximum pole divisor.
No bounded-degree pullback or choice of a smaller coordinate subfield. -/
namespace HeightCalibrate
open Finset Slots Reading Audit104.Height
noncomputable section
open scoped Classical
variable {I E F : Type*} [Field F] {T : Slots I E} {S : Finset E} {B : ℕ}

theorem survivors_used (A : Active T S B) (X : Finset I) (hx : X.card ≤ exceptionCap B T.pins.card) :
    used T (A.P.C X) = A.P.V X ∪ (A.P.A.image T.p \ X) := by
  let P := A.P; let C := P.C X
  ext v; constructor
  · intro hv; simp only [used,mem_union,mem_image] at hv
    rcases hv with (⟨e,he,rfl⟩|⟨e,he,rfl⟩)|⟨e,he,rfl⟩
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_filter.mp he).1,(mem_filter.mp he).2.1⟩)
    · exact mem_union_left _ (P.inside he).1
    · exact mem_union_left _ (P.inside he).2
  · intro hv; rcases mem_union.mp hv with hv|hv
    · have h := P.degreeC hv; have room := A.scale.finish
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < (T.star C v).card by change A.scale.d ≤ (T.star C v).card + _ at h; omega)
      obtain ⟨he,eq|eq⟩ := mem_filter.mp he
      · exact eq ▸ (members (T := T) he).2.1
      · exact eq ▸ (members (T := T) he).2.2
    · obtain ⟨hv,ne⟩ := mem_sdiff.mp hv
      have h := P.busy v hv; have drop := T.clean_owner P.A X ne; have room := A.scale.owners
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < (fib C T.p v).card by change _ ≤ (fib C T.p v).card+2*X.card at drop; omega)
      exact (mem_filter.mp he).2 ▸ (members (T := T) (mem_filter.mp he).1).1

/-- Pricing the seed portfolio does not require that its labels occur in the
expensive restriction (or even in the surviving measurement graph). -/
theorem survivor_eq (A : Active T S B) (X : Finset I) (hx : X.card ≤ exceptionCap B T.pins.card) :
    used T (A.P.C X) = used T A.P.A \ X := by
  ext i; constructor
  · intro hi; simp only [used,mem_union,mem_image] at hi
    rcases hi with (⟨e,he,rfl⟩|⟨e,he,rfl⟩)|⟨e,he,rfl⟩ <;> obtain ⟨ha,hp,hq,hr⟩ := mem_filter.mp he
    · exact mem_sdiff.mpr ⟨(members (T := T) ha).1,hp⟩
    · exact mem_sdiff.mpr ⟨(members (T := T) ha).2.1,hq⟩
    · exact mem_sdiff.mpr ⟨(members (T := T) ha).2.2,hr⟩
  · intro hi; obtain ⟨hi,nx⟩ := mem_sdiff.mp hi; rw [survivors_used A X hx]
    simp only [used,mem_union,mem_image] at hi
    rcases hi with (⟨e,he,rfl⟩|⟨e,he,rfl⟩)|⟨e,he,rfl⟩
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ he,nx⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(A.P.internal e he).1,nx⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(A.P.internal e he).2,nx⟩)

variable [Algebra ℂ F]
theorem moving_of_derivative {G : Reading I E F} {C : Finset E} (δ : Derivation ℂ F F)
    {e f : E} (he : e ∈ C) (hf : f ∈ C) (move : δ (D (G.site e) (G.site f)) ≠ 0) : Moving G C := by
  refine ⟨e,he,f,hf,?_⟩; rintro ⟨c,h⟩; exact move (h ▸ δ.map_algebraMap c)

/-- All constants are regular with their indicated specialization, as for an
ordinary ℂ-place. This is needed only to *identify* Cartesian readouts at the
mark, not to bound their heights on the field. -/
def AtConstants (G : Reading I E F) := ∀ c : ℂ, ∃ r : G.reg, (r:F) = algebraMap ℂ F c ∧ G.atMark r = c

theorem cart_read {G : Reading I E F} (const : AtConstants G) (i : I) (axis : Bool) :
    ∃ r : G.reg, (r:F) = cart (G.pin i) axis ∧ G.atMark r =
      ((if axis then (G.pos i).im else (G.pos i).re : ℝ) : ℂ) := by
  cases axis
  · obtain ⟨c,fc,ec⟩ := const (2:ℂ)⁻¹
    refine ⟨((G.pinR i).x+(G.pinR i).y)*c,?_,?_⟩
    · change _ * (c:F) = _; rw [fc,map_inv₀]; simp [cart,pin,div_eq_mul_inv]
    · simp [ec,G.pin_real,pos,Complex.re_eq_add_conj,div_eq_mul_inv]
  · obtain ⟨c,fc,ec⟩ := const (2*Complex.I)⁻¹
    refine ⟨((G.pinR i).x-(G.pinR i).y)*c,?_,?_⟩
    · change _ * (c:F) = _; rw [fc,map_inv₀]; simp [cart,pin,div_eq_mul_inv]
    · simp [ec,G.pin_real,pos,Complex.im_eq_sub_conj,div_eq_mul_inv]

variable [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F]

/-- Lists, so repeated scalar entries are harmless and arity zero is allowed. -/
def polar {b : ℕ} (s : Fin b → F) := ∑ᶠ v : Place ℂ F, univ.sup (fun i => v.pole (s i))

theorem polar_le {b : ℕ} (s : Fin b → F) : polar s ≤ ∑ i, height ℂ (s i) := by
  let V := univ.biUnion (fun i => (finite_pole ℂ (s i)).toFinset)
  have supp : Function.support (fun v : Place ℂ F => univ.sup (fun i => v.pole (s i))) ⊆ ↑V := by
    intro v hv; by_contra hn; apply hv; apply Nat.le_zero.mp; apply Finset.sup_le_iff.mpr; intro i _
    have h : v.pole (s i) = 0 := by by_contra h; exact hn (mem_biUnion.mpr ⟨i,mem_univ _,(finite_pole ℂ (s i)).mem_toFinset.mpr h⟩)
    exact h.le
  unfold polar; rw [finsum_eq_sum_of_support_subset _ supp]
  calc _ ≤ ∑ v ∈ V, ∑ i, v.pole (s i) := sum_le_sum fun v _ => Finset.sup_le_iff.mpr fun i hi => single_le_sum (fun _ _ => Nat.zero_le _) hi
       _ = _ := sum_comm
       _ ≤ _ := sum_le_sum fun i _ => sum_pole_le_height ℂ V (s i)

theorem Calibrated.seed_polar {C : Finset E} {G : Reading I E F} (O : Calibrated B T C G)
    {b : ℕ} (label : Fin b → I) (axis : Fin b → Bool) (survive : ∀ i, label i ∈ used T C) :
    (polar (fun i => cart (G.pin (label i)) (axis i)) : ℝ) ≤ b*(heightCost B*O.J) := by
  apply (Nat.cast_le (α := ℝ)).mpr (polar_le _) |>.trans
  push_cast; simpa using sum_le_sum (s := univ) (fun i _ => O.seed_entries _ (survive i) (axis i))

theorem seed_polar_original (A : Active T S B) (X : Finset I) (hx : X.card ≤ exceptionCap B T.pins.card)
    {G : Reading I E F} (O : Calibrated B T (A.P.C X) G) {b : ℕ} (label : Fin b → I) (axis : Fin b → Bool)
    (old : ∀ i, label i ∈ used T A.P.A) (not_lost : ∀ i, label i ∉ X) :
    (polar (fun i => cart (G.pin (label i)) (axis i)) : ℝ) ≤ b*(heightCost B*O.J) :=
  O.seed_polar label axis fun i => survivor_eq A X hx ▸ mem_sdiff.mpr ⟨old i,not_lost i⟩
end
end HeightCalibrate
