import Submission.DivSpeed104
import Submission.Foundation19.FieldTheory.FunctionField.Divisor.Principal
/-! # Concrete angular-speed palettes over a function field

This wrapper uses the `TauCeti` function-field place API. It has no sampling/evaluation
steps: the entries of the finite palettes are elements of the function field itself.
-/
namespace Erdos104.DivSpeed.Concrete
open TauCeti Finset
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
noncomputable section

def poleDiv (hF : IsFunctionField k F) (f : F) : Divisor k F :=
  by classical exact if h : f = 0 then 0 else Divisor.poles hF (Units.mk0 f h)

theorem poleDiv_apply (hF : IsFunctionField k F) (P : Place k F) (f : F) :
    poleDiv hF f P = max (-P.ord f) 0 := by
  by_cases hf : f=0
  · simp [hf,poleDiv]
  · simp only [poleDiv,dif_neg hf]
    exact Divisor.coeff_poles hF (Units.mk0 f hf) P

/-- If the angular ratio has nonzero order then the squared chord has a pole
of order precisely its absolute value. No coordinate or center regularity required. -/
theorem lens_pole (P : Place k F) {h : F} (hh : h ≠ 0) (hord : P.ord h ≠ 0) :
    P.ord (2 - h - h⁻¹) = -abs (P.ord h) := by
  have hsub : h-1 ≠ 0 := sub_ne_zero.mpr fun e ↦ hord (by simp [e])
  have hs : P.ord (h-1) = min (P.ord h) 0 := by
    simpa [sub_eq_add_neg] using P.ord_add_eq_min_of_ord_ne hh (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0)) (by simpa using hord)
  have hD : 2 - h - h⁻¹ = -((h-1)^2) / h := by field_simp; ring
  rw [hD,P.ord_div (neg_ne_zero.mpr (pow_ne_zero _ hsub)) hh,P.ord_neg,P.ord_pow,hs]
  norm_num
  rcases le_total 0 (P.ord h) with h0|h0
  · simp [min_eq_right h0,abs_of_nonneg h0]
  · rw [min_eq_left h0,abs_of_nonpos h0]; ring

theorem lens_ord_bounds (P : Place k F) {x w y v c : F} (hc : c ≠ 0)
    (eq : (x-y)*(w-v) = 2-c-c⁻¹) :
    abs (P.ord c) ≤ max (-P.ord x) 0 + max (-P.ord w) 0 +
      (max (-P.ord y) 0 + max (-P.ord v) 0) := by
  by_cases h : P.ord c = 0
  · rw [h,abs_zero]; omega
  have hv := lens_pole P hc h
  rw [← eq] at hv
  have hp : (x-y)*(w-v) ≠ 0 := by intro e; simp [e] at hv; omega
  have hx := left_ne_zero_of_mul hp
  have hw := right_ne_zero_of_mul hp
  have hxy : min (P.ord x) (P.ord y) ≤ P.ord (x-y) := by
    simpa [sub_eq_add_neg] using P.min_ord_le_ord_add (f:=x) (g:= -y) (by simpa [sub_eq_add_neg] using hx)
  have hwv : min (P.ord w) (P.ord v) ≤ P.ord (w-v) := by
    simpa [sub_eq_add_neg] using P.min_ord_le_ord_add (f:=w) (g:= -v) (by simpa [sub_eq_add_neg] using hw)
  rw [P.ord_mul hx hw] at hv; omega

/-- A zero divisor kills the logarithmic derivative over algebraically closed constants. -/
lemma delta_eq_zero_of_principal [IsAlgClosed k] (hF : IsFunctionField k F)
    (δ : Derivation k F F) {u : Fˣ} (hu : Divisor.principal hF u = 0) : δ (u : F) = 0 := by
  have hex : IsIntegrallyClosedIn k F := algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
    (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _)
  obtain ⟨a,ha⟩ := (Divisor.principal_eq_zero_iff hF hex u).mp hu
  rw [← ha,δ.map_algebraMap]

lemma cost_eq_degree [IsAlgClosed k] (hF : IsFunctionField k F) (A : Divisor k F) (hA : 0 ≤ A) :
    (cost A : ℤ) = Divisor.degree A := by
  rw [cost,Nat.cast_sum,Divisor.degree_apply_of_isAlgClosed hF]
  exact sum_congr rfl fun P _ ↦ Int.toNat_of_nonneg (hA P)

/-- An endpoint's split height: the sum of the pole degrees of its two scalar coordinates. -/
def height (hF : IsFunctionField k F) (x w : F) : ℕ :=
  (Divisor.degree (poleDiv hF x + poleDiv hF w)).toNat

/-- Bounded-pole-degree endpoint palettes for any indexed planar configuration in a
single fixed function field. The assertion applies to *every* center and pair satisfying
actual unit incidence, not a fixed marking and not under any genus/support restriction. -/
theorem field_palettes [IsAlgClosed k] [CharZero F] {I : Type*} (hF : IsFunctionField k F)
    (δ : Derivation k F F) (z w : I → F) :
    ∃ S : I → Finset F, (∀ i, (S i).card ≤ 3^(height hF (z i) (w i))) ∧
      ∀ i j (c d : F), (z i-c)*(w i-d)=1 → (z j-c)*(w j-d)=1 →
        let D := (z i-z j)*(w i-w j)
        ∃ a ∈ S i, ∃ b ∈ S j, (δ D)^2 = (a+b)^2 * D * (D-4) := by
  let B := fun i ↦ poleDiv hF (z i) + poleDiv hF (w i)
  have hb : ∀ i, 0 ≤ B i := by
    intro i P
    change 0 ≤ poleDiv hF (z i) P + poleDiv hF (w i) P
    simp only [poleDiv_apply]; omega
  obtain ⟨S,hcard,hspeed⟩ := exists_palettes δ (Divisor.principalHom hF)
    (fun u hu ↦ delta_eq_zero_of_principal hF δ hu) B hb
  refine ⟨S,fun i ↦ ?_,fun i j c d hi hj ↦ ?_⟩
  · have := cost_eq_degree hF (B i) (hb i)
    change (S i).card ≤ 3^(Divisor.degree (B i)).toNat
    rw [← this,Int.toNat_natCast]; exact hcard i
  obtain ⟨hne,he⟩ := chord_split hi hj
  let u := Units.mk0 _ hne
  apply hspeed i j u _ he
  all_goals
    intro P
    have ha := lens_ord_bounds P hne he
    change _ ≤ _
    simp only [B,Finsupp.neg_apply,Finsupp.add_apply,poleDiv_apply,Divisor.principalHom_ofMul]
    rw [show (Divisor.principal hF u) P = P.ord ((z i-c)/(z j-c)) from Divisor.coeff_principal hF u P]
    obtain ⟨_,_⟩ := abs_le.mp ha
    omega

end
end Erdos104.DivSpeed.Concrete
