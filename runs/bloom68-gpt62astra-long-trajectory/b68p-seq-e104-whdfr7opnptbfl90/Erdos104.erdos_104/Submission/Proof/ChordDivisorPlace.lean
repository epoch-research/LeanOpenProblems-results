import Submission.Proof.ChordDivisorPole
import Submission.Proof.FF.Place

/-! # Normalized mixed places of the original compositum

The returned place is trivial on *both entire input fields*. Its value group
is all of `ℤ`, witnessed by the difference of two genuine field elements. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField PowerSeries Height
open scoped LaurentSeries PowerSeries WithZero
variable {k Ω K : Type*} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K]
variable {A B : IntermediateField k Ω}

/-- A simple zero or pole on a place dominating both factors. -/
def MixedOdd (A B : IntermediateField k Ω) (f : ↥(A ⊔ B)) : Prop :=
  ∃ P : Place k ↥(A ⊔ B), (∀ x, P.ord (left A B x) = 0) ∧
    (∀ y, P.ord (right A B y) = 0) ∧ (P.ord f = -1 ∨ P.ord f = 1)

/-- Packet client: dividing by an order-zero class cannot cancel a private
simple zero/pole. No assumptions on a square root or its denominators. -/
theorem class_obstruction {F : Type*} [Field F] [Algebra k F] (P : Place k F) {f g : F}
    (hf : P.ord f = -1 ∨ P.ord f = 1) (hg : g ≠ 0) (hu : P.ord g = 0) : ¬ IsSquare (f/g) := by
  have hn : f ≠ 0 := fun e ↦ by rw [e,P.ord_zero] at hf; omega
  rintro ⟨z,hz⟩
  have hn' : z ≠ 0 := fun e ↦ div_ne_zero hn hg (by simpa [e] using hz)
  have he := congrArg P.ord hz
  rw [P.ord_div hn hg,P.ord_mul hn' hn',hu] at he; omega

theorem MixedOdd.not_square {f : ↥(A ⊔ B)} (h : MixedOdd A B f) : ¬ IsSquare f := by
  obtain ⟨P,_,_,h⟩ := h
  simpa using class_obstruction P h one_ne_zero P.ord_one

namespace Chart
variable {a : A →ₐ[k] K} {b : B →ₐ[k] K} {t : B} (S : Chart A B a b t)

theorem uniformizer_image {s : A} (e : a s = b t) :
    S.embed (right A B t-left A B s) = (HahnSeries.single 1 1 : K⸨X⸩) := by
  rw [map_sub,S.onLeft,S.onRight,S.line,e,PowerSeries.coe_add,add_sub_cancel_left,PowerSeries.coe_X]

set_option maxHeartbeats 500000 in
/-- Any matched residue, not necessarily one of the physical coordinates, is
enough to normalize the restriction. -/
def place {z : A} (matchZ : a z = b t) : Place k ↥(A ⊔ B) where
  valuation := Valuation.comap S.embed.toRingHom Valued.v
  valuation_surjective := by
    intro γ
    rcases eq_or_ne γ 0 with rfl | h
    · exact ⟨0,map_zero _⟩
    · refine ⟨(right A B t-left A B z)^(-WithZero.log γ),?_⟩
      change Valued.v (S.embed (_ ^ _)) = _
      rw [map_zpow₀,S.uniformizer_image matchZ,← RatFunc.single_zpow,LaurentSeries.valuation_single_zpow,
        neg_neg,WithZero.exp_log h]
  isTrivialOn := by
    apply _root_.Valuation.IsTrivialOn.of_le_one; intro c
    change Valued.v (S.embed (algebraMap k _ c)) ≤ 1
    rw [← (left A B).commutes c,S.onLeft,a.commutes]
    simpa using (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K (d := 0) (C (algebraMap k K c))).mpr (by simp)

theorem ord_image {z : A} (e : a z = b t) (f : ↥(A ⊔ B)) :
    (S.place e).ord f = (S.embed f).order := by
  rcases eq_or_ne f 0 with rfl | hn
  · simp
  have hn' : S.embed f ≠ 0 := (map_ne_zero S.embed).mpr hn
  have hv := Valued.v.ne_zero_iff.mpr hn'
  rw [Place.ord_def]; change -WithZero.log (Valued.v (S.embed f)) = _
  have eqv (n : ℤ) : n ≤ -WithZero.log (Valued.v (S.embed f)) ↔ n ≤ (S.embed f).order := by
    rw [le_neg,WithZero.log_le_iff_le_exp hv,LaurentSeries.valuation_le_iff_coeff_lt_eq_zero,
      HahnSeries.le_order_iff_forall hn']
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)

theorem ord_left {z : A} (e : a z = b t) (x : A) : (S.place e).ord (left A B x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [S.ord_image e,S.onLeft]
  apply series_order (n := 0) _ (fun i hi ↦ (Nat.not_lt_zero i hi).elim)
  simpa [coeff_zero_eq_constantCoeff] using (map_ne_zero a).mpr hx

theorem ord_right {z : A} (e : a z = b t) (x : B) : (S.place e).ord (right A B x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [S.ord_image e,S.onRight]
  apply series_order (n := 0) _ (fun i hi ↦ (Nat.not_lt_zero i hi).elim)
  rw [coeff_zero_eq_constantCoeff,S.residue]; exact (map_ne_zero b).mpr hx

private theorem ord_contact {z : A} (e : a z = b t) {p q : ↥(A ⊔ B)} {P Q : K⟦X⟧}
    (hp : S.embed p = (P : K⸨X⸩)) (hq : S.embed q = (Q : K⸨X⸩)) {n m : ℕ}
    (hn : coeff n P ≠ 0) (hn' : ∀ i < n, coeff i P = 0)
    (hm : coeff m Q ≠ 0) (hm' : ∀ i < m, coeff i Q = 0) :
    (S.place e).ord (p/q) = (n : ℤ) - m := by
  have nz (x : ↥(A ⊔ B)) (g : K⟦X⟧) (j : ℕ) (hx : S.embed x = (g : K⸨X⸩)) (hj : coeff j g ≠ 0) : x ≠ 0 := by
    intro hh; rw [hh,map_zero] at hx
    exact HahnSeries.ne_zero_of_coeff_ne_zero ((LaurentSeries.coeff_coe_powerSeries g j).trans_ne hj) hx.symm
  rw [Place.ord_div _ (nz _ _ _ hp hn) (nz _ _ _ hq hm),S.ord_image e,S.ord_image e,hp,hq,
    series_order hn hn',series_order hm hm']

theorem ord_mismatch [CharZero K] {s r : A} {w : B} (he : a s = b t) (hm : a r ≠ b w) :
    (S.place he).ord (chord s r t w) = -1 := by
  obtain ⟨hz,hd⟩ := S.mismatch_contact he hm
  apply S.ord_contact he (P := 4-S.D s r w) (Q := S.D s r w) (n := 0) (m := 1)
    (by rw [map_sub,S.distance_image,map_ofNat,map_sub,map_ofNat]) (S.distance_image ..)
  · rw [map_sub,hz,sub_zero,coeff_zero_eq_constantCoeff,map_ofNat]; norm_num
  · exact fun i hi ↦ (Nat.not_lt_zero i hi).elim
  · exact hd
  · exact fun i hi ↦ (Nat.lt_one_iff.mp hi) ▸ hz

include S in
theorem mixed_mismatch [CharZero K] {s r : A} {w : B} (he : a s = b t) (hm : a r ≠ b w) :
    MixedOdd A B (chord s r t w) :=
  ⟨S.place he,S.ord_left he,S.ord_right he,Or.inl (S.ord_mismatch he hm)⟩

theorem mixed_four [CharZero K] {z s r : A} {w : B} (e : a z = b t)
    (h0 : (a s-b t)*(a r-b w) = 4)
    (h1 : -(a r-b w) - b (S.deriv w)*(a s-b t) ≠ 0) : MixedOdd A B (chord s r t w) := by
  obtain ⟨hz,hd⟩ := S.distance_jet s r w
  refine ⟨S.place e,S.ord_left e,S.ord_right e,Or.inr ?_⟩
  apply S.ord_contact e (P := 4-S.D s r w) (Q := S.D s r w) (n := 1) (m := 0)
    (by rw [map_sub,S.distance_image,map_ofNat,map_sub,map_ofNat]) (S.distance_image ..)
  · rw [map_sub,show (4 : K⟦X⟧) = C 4 from (map_ofNat C 4).symm,coeff_C,if_neg one_ne_zero,zero_sub,
      neg_ne_zero,hd]; exact h1
  · intro i hi; obtain rfl := Nat.lt_one_iff.mp hi
    rw [coeff_zero_eq_constantCoeff,map_sub,map_ofNat,hz,h0,sub_self]
  · rw [coeff_zero_eq_constantCoeff,hz,h0]; norm_num
  · exact fun i hi ↦ (Nat.not_lt_zero i hi).elim

/-- Test *other* coordinates on this very same chart; their first coordinate
on the right need not be its distinguished parameter. -/
theorem other_unit {z : A} (e : a z = b t) (s' r' : A) (t' w' : B)
    (h0 : (a s'-b t')*(a r'-b w') ≠ 0) (h4 : (a s'-b t')*(a r'-b w') ≠ 4) :
    chord s' r' t' w' ≠ 0 ∧ (S.place e).ord (chord s' r' t' w') = 0 := by
  let d := (C (a s')-S.germ t')*(C (a r')-S.germ w')
  have hd : S.embed (distance s' r' t' w') = (d : K⸨X⸩) := by
    simp only [distance,d,map_mul,map_sub,S.onLeft,S.onRight]
  have hp : S.embed (4-distance s' r' t' w') = ((4-d : K⟦X⟧) : K⸨X⸩) := by
    rw [map_sub,hd,map_ofNat,map_sub,map_ofNat]
  have hc : coeff 0 d = (a s'-b t')*(a r'-b w') := by simp [d,coeff_zero_eq_constantCoeff,S.residue]
  have hp' : coeff 0 (4-d) ≠ 0 := by
    rw [map_sub,hc,coeff_zero_eq_constantCoeff,map_ofNat]; exact sub_ne_zero.mpr h4.symm
  have nz {v : ↥(A ⊔ B)} {g : K⟦X⟧} (h : S.embed v = (g : K⸨X⸩)) (h' : coeff 0 g ≠ 0) : v ≠ 0 := by
    intro hh; rw [hh,map_zero] at h
    exact HahnSeries.ne_zero_of_coeff_ne_zero ((LaurentSeries.coeff_coe_powerSeries g 0).trans_ne h') h.symm
  exact ⟨div_ne_zero (nz hp hp') (nz hd (hc.trans_ne h0)), S.ord_contact e hp hd (n := 0) (m := 0)
    hp' (by simp) (hc.trans_ne h0) (by simp)⟩

include S in
/-- A private sheet mismatch distinguishes the two actual chord square classes. -/
theorem private_classes [CharZero K] {s r : A} {w : B} (he : a s = b t) (hm : a r ≠ b w)
    {s' r' : A} {t' w' : B} (h0 : (a s'-b t')*(a r'-b w') ≠ 0)
    (h4 : (a s'-b t')*(a r'-b w') ≠ 4) : ¬ IsSquare (chord s r t w / chord s' r' t' w') := by
  obtain ⟨hn,hu⟩ := S.other_unit he _ _ _ _ h0 h4
  exact class_obstruction _ (Or.inl (S.ord_mismatch he hm)) hn hu

end Chart
end
end Audit104.ChordDivisor
