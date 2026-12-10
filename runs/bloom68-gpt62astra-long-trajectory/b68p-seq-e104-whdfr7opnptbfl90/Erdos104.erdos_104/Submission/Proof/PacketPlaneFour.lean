import Submission.Proof.PacketPlaneFingerprint

/-! # A reduced distance-four test on the actual covers
Slice the two planes keeping their minus coordinates in independent spare
slots, then use `u = s-4/(r-w)` only on residues. No pullback multiplicity
or disjointness assertion on the distance-four wall is needed. -/
namespace Audit104.PacketPlane
noncomputable section
set_option maxHeartbeats 1800000
open ChordDivisor IntermediateField Polynomial PowerSeries Height
open scoped PowerSeries LaurentSeries ComplexConjugate
section Order
variable {k Ω K : Type*} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K]
  {A B : IntermediateField k Ω} {a : A →ₐ[k] K} {b : B →ₐ[k] K} {t : B} (S : Chart A B a b t)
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

private theorem order_four [CharZero K] {z s r : A} {w : B} (e : a z = b t)
    (h0 : (a s-b t)*(a r-b w) = 4)
    (h1 : -(a r-b w) - b (S.deriv w)*(a s-b t) ≠ 0) : (S.place e).ord (chord s r t w) = 1 := by
  obtain ⟨hz,hd⟩ := S.distance_jet s r w
  apply ord_contact S e (P := 4-S.D s r w) (Q := S.D s r w) (n := 1) (m := 0)
    (by rw [map_sub,S.distance_image,map_ofNat,map_sub,map_ofNat]) (S.distance_image ..)
  · rw [map_sub,show (4 : K⟦X⟧) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm,PowerSeries.coeff_C,if_neg one_ne_zero,zero_sub,
      neg_ne_zero,hd]; exact h1
  · intro i hi; obtain rfl := Nat.lt_one_iff.mp hi
    rw [coeff_zero_eq_constantCoeff,map_sub,map_ofNat,hz,h0,sub_self]
  · rw [coeff_zero_eq_constantCoeff,hz,h0]; norm_num
  · exact fun i hi ↦ (Nat.not_lt_zero i hi).elim

end Order

def frac {k F : Type*} [Field k] [Field F] [Algebra k F] (A B C D : k) (s : F) :=
  (algebraMap k F A*s+algebraMap k F B)/(algebraMap k F C*s+algebraMap k F D)

theorem generator_fraction {k L M : Type*} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
    {s x : L} {t y : M} (hs : Transcendental k s) (ht : Transcendental k t) (q : RatFunc k)
    (ex : x=ratAt hs q) (ey : y=ratAt ht q) (back : s∈k⟮x⟯) :
    ∃ A B C D : k, (C≠0 ∨ D≠0) ∧ x=frac A B C D s ∧ y=frac A B C D t := by
  have hmap : k⟮q⟯.map (ratAt hs) = k⟮x⟯ := by rw [adjoin_map,Set.image_singleton,← ex]
  have hX : (RatFunc.X : RatFunc k) ∈ k⟮q⟯ := by
    apply (map_mem_map k⟮q⟯ (ratAt hs)).mp; rw [ratAt_X,hmap]; exact back
  have hgen : k⟮q⟯=⊤ := top_unique (RatFunc.adjoin_X (K := k) ▸ adjoin_simple_le_iff.mpr hX)
  have h := q.finrank_eq_max_natDegree
  rw [hgen,IntermediateField.finrank_top] at h
  obtain ⟨A,B,ab⟩ := exists_eq_X_add_C_of_natDegree_le_one ((le_max_left ..).trans h.ge)
  obtain ⟨C,D,cd⟩ := exists_eq_X_add_C_of_natDegree_le_one ((le_max_right ..).trans h.ge)
  refine ⟨A,B,C,D,?_,?_,?_⟩
  · by_contra! hn; exact q.denom_ne_zero (by simp [cd,hn])
  · simpa only [frac,ratAt_formula,ab,cd,map_add,map_mul,aeval_C,aeval_X] using ex
  · simpa only [frac,ratAt_formula,ab,cd,map_add,map_mul,aeval_C,aeval_X] using ey

section Test
variable {k : Subfield ℂ} [IsAlgClosed k] {P Q : IntermediateField k ℂ} {s r x X : P} {t w y Y : Q}

omit [IsAlgClosed k] in
private theorem sliced_ratio (S : Slice s t) (sq : IsSquare (chord s r t w / chord x X y Y)) :
    IsSquare (chord (S.l s) (S.l r) (S.rgt t) (S.rgt w) / chord (S.l x) (S.l X) (S.rgt y) (S.rgt Y)) := by
  obtain ⟨v,h⟩ := sq
  let V : ↥(S.L⊔S.R) := ⟨(v:ℂ),S.joint_le v.2⟩
  refine ⟨V,(S.L⊔S.R).val.injective ?_⟩
  have e := congrArg (P⊔Q).val h
  change (S.L⊔S.R).val (chord _ _ _ _/chord _ _ _ _) = (S.L⊔S.R).val (V*V)
  simp only [map_div₀,chord_value,map_mul] at e ⊢; exact e

omit [IsAlgClosed k] in
/-- Numeric output of the chart, in the coefficient field used for testing.
The mobile scalar is transcendental over *every* coefficient displayed. -/
theorem four_test (S : Slice s t) (rF : (r:ℂ)∈S.F) (wF : (w:ℂ)∈S.F) (rw' : (r:ℂ)≠w)
    (_XF : (X:ℂ)∈S.F) (YF : (Y:ℂ)∈S.F) {A B C D : k}
    (ey : y=frac A B C D t) (sq : IsSquare (chord s r t w / chord x X y Y)) :
    let u := (s:ℂ)-4/((r:ℂ)-w)
    let d := ((x:ℂ)-frac A B C D u)*((X:ℂ)-Y)
    d=0 ∨ d=4 := by
  let _ := S.closed
  let _ := curveField_closed (k := S.F) (s:ℂ)
  let v : S.F := 4/(⟨_,rF⟩-⟨_,wF⟩)
  let u := S.l s-algebraMap S.F S.L v
  have ht := clock_parameter (S.ht.of_tower_top S.F)
  have hu := trans_sub_const (clock_parameter S.hs).trans v
  obtain ⟨b,hb⟩ := exists_sheet ht hu
  obtain ⟨H⟩ := chart S.L S.R ht (separate_closures S.ht) (AlgHom.id S.F S.L) b
  have bt : b (S.rgt t) = u := hb
  have ww : S.rgt w=algebraMap S.F S.R (⟨_,wF⟩ : S.F) := rfl
  have bw : (b (S.rgt w):ℂ) = w := congrArg Subtype.val (b.commutes (⟨_,wF⟩ : S.F))
  have hq := order_four H (r := S.l r) (z := u) (s := S.l s) (w := S.rgt w) bt.symm (by
    apply S.L.val.injective; simp only [AlgHom.id_apply,map_mul,map_sub,map_ofNat,hb]
    change ((s:ℂ)-((s:ℂ)-v))*((r:ℂ)- (b (S.rgt w):ℂ))=4
    rw [bw,sub_sub_cancel]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr rw')) (by
    rw [ww,Derivation.map_algebraMap,map_zero,zero_mul,sub_zero,neg_ne_zero,sub_ne_zero]
    exact fun e ↦ rw' ((congrArg Subtype.val e).trans (b.commutes (⟨_,wF⟩ : S.F) |> congrArg Subtype.val)))
  have by' : (b (S.rgt y):ℂ) = frac A B C D (u:ℂ) := by
    rw [ey]; change (b (frac (algebraMap k S.F A) (algebraMap k S.F B) (algebraMap k S.F C) (algebraMap k S.F D) (S.rgt t)):ℂ) = _
    simp only [frac,map_div₀,map_add,map_mul,AlgHom.commutes,bt]; rfl
  have bY := congrArg Subtype.val (b.commutes (⟨_,YF⟩ : S.F))
  dsimp only; by_contra! no
  let d := (S.l x - b (S.rgt y))*(S.l X - b (S.rgt Y))
  have de : (d:ℂ) = ((x:ℂ)-frac A B C D (u:ℂ))*((X:ℂ)-Y) := by
    change (_-(b (S.rgt y):ℂ))*(_-(b (S.rgt Y):ℂ)) = _; rw [by',show (b (S.rgt Y):ℂ)=(Y:ℂ) from bY]
  obtain ⟨ng,og⟩ := H.other_unit (z := u) bt.symm (S.l x) (S.l X) (S.rgt y) (S.rgt Y)
    (fun e ↦ no.1 (de.symm.trans (congrArg Subtype.val e))) (fun e ↦ no.2 (de.symm.trans (congrArg Subtype.val e)))
  exact class_obstruction _ (Or.inr hq) ng og (sliced_ratio S sq)
end Test
end
end Audit104.PacketPlane
