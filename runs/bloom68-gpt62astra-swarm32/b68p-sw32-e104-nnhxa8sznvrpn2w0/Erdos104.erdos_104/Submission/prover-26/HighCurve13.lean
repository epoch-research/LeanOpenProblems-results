import Submission.CurveRect26
import Submission.HighSMT13

/-! # No rectangular stars of any height in a function field

Fixed pin rows and genuine moving proper triples in two growing endpoint windows. The
split coordinates of every tested endpoint have equal pole degree. There is no bound on
those degrees, on the genus, or on a constant-curve intersection count.
-/

namespace Erdos104.HighCurve13
open Filter Finset TauCeti
open CurveRect26 HighLowEnd13 HighArith13 Wronskian FixedPalette26 ColGeneric25 RectCircle25 DivSpeed.Concrete

variable {F k : Type*} [Field F] [Field k] [Algebra k F]

/-- The total pole-divisor conventions, including zero, agree in the two arithmetic
libraries. Equal scalar heights therefore give a uniform degree bound for the palette
on every bounded-height subwindow. -/
theorem height_eq_twice (H : IsFunctionField k F) {x y : F} (hh : height0 H x = height0 H y) :
    height H x y = 2*(height0 H x).toNat := by
  have h (z : F) : poleDiv H z = poles0 H z := by
    ext P
    exact (poleDiv_apply H P z).trans (poles0_apply H z P).symm
  rw [height, h, h, Divisor.degree_add]
  change (height0 H x + height0 H y).toNat = _
  rw [← hh]
  have := height0_nonneg H x
  omega

section Data
variable {I R A : Type*} [Field A] (φ : F →+* A)
    (H : IsFunctionField k F) (δ : Derivation k F F) (U : Ultrafilter R) (N : R → ℕ)
    (a : I → F×F) (Q : I → R → Finset (F×F)) (win : R → Finset (F×F))
    (sel : I → R → (F×F) → F×F) (pal : F×F → Finset F)
    [IsAlgClosed k] [CharZero k] [CharZero F]

/-- The direct role uses the genuine downstairs speed both for the low-palette jet
upstairs and for the arithmetic square in the *working* field downstairs. -/
theorem roleData {W : ℕ} (az : Function.Injective (fun i ↦ (a i).1))
    (aw : Function.Injective (fun i ↦ (a i).2)) (upper : ∀ᶠ r in U, (win r).card ≤ W*N r)
    (equal : ∀ᶠ r in U, ∀ p ∈ win r, height0 H p.1 = height0 H p.2)
    (count : ∀ p, (pal p).card ≤ 3^(height H p.1 p.2))
    (move : ∀ i, ∀ᶠ r in U, ∀ q ∈ Q i r, δ (Dpair (a i) (sel i r q)) ≠ 0)
    (speed : ∀ i, ∀ᶠ r in U, ∀ q ∈ Q i r, let p := sel i r q
      ∃ s ∈ pal (a i), ∃ t ∈ pal p,
        (δ (Dpair (a i) p)) ^ 2 = (s+t)^2 * Dpair (a i) p * (Dpair (a i) p - 4)) :
    Data U N (makeRole φ δ Q win sel pal) (fun i ↦ jet φ δ (a i))
      (fun i ↦ liftSet φ (pal (a i))) (fun s ↦ height H s.2.1 s.2.2)
      unitPinThreshold (sharedMatchThreshold 1) W := by
  classical
  refine ⟨upper,Eventually.of_forall fun _ ↦ (tup_inj φ).injOn,?_,?_,?_⟩
  · intro D
    refine ⟨3^D,Eventually.of_forall fun r b _ hb ↦ ?_⟩
    simpa [makeRole,liftSet] using (count b).trans (Nat.pow_le_pow_right (by decide : 0 < 3) hb)
  · intro i
    filter_upwards [move i,speed i] with r hm hs
    rintro b _ ⟨q,hq,e⟩
    change sel i r q = b at e; subst b
    exact embed_speed φ δ _ _ _ _ (hm q hq) (hs q hq)
  · refine highTest_of_finiteClassifier φ U _ a Prod.snd _ (fun _ ↦ rfl) (height0 H) _ _ _
      (field_classifier H) az aw (Eventually.of_forall (fun _ _ _ ↦ rfl)) ?_ equal ?_
    · apply twice_cut (U := U) (V := win) (tag := fun s ↦ height H s.2.1 s.2.2) (v := fun s ↦ height0 H s.2.1)
      exact equal.mono fun r hr p hp ↦ (height_eq_twice H (hr p hp)).le
    · intro i
      filter_upwards [move i, speed i] with r hm hs
      rintro b _ ⟨q,hq,e⟩
      change sel i r q = b at e
      subst b
      obtain ⟨s,_,t,_,hid⟩ := hs q hq
      exact (show LensWitness _ _ (s+t) from ⟨hm q hq, by simpa only [Dpair,←mul_assoc] using hid⟩).isSquare
end Data

/-- **Unbounded-height function-field endpoint.** An infinite supply of genuine fixed
pin rows with uniformly rich, properly marked and moving stars is impossible. The only
condition on the heights is equality of the two pole degrees on the partner windows. -/
theorem unbounded_height_rectangle_false {I R : Type*} [Infinite I] [IsAlgClosed k] [CharZero F]
    [CharZero k] (hF : IsFunctionField k F) (δ : Derivation k F F) (W : Windows I R F)
    (U : Ultrafilter R) (N : R → ℕ) (grow : Tendsto N U atTop)
    (W₀ K : ℕ) (hK : K > 0)
    (az : Function.Injective (fun i ↦ (W.anchor i).1))
    (aw : Function.Injective (fun i ↦ (W.anchor i).2)) (hv : W.Valid U δ)
    (cap : ∀ᶠ r in U, (W.B r).card ≤ W₀*N r ∧ (W.C r).card ≤ W₀*N r)
    (equal : ∀ᶠ r in U, ∀ p, p∈W.B r ∨ p∈W.C r → height0 hF p.1 = height0 hF p.2)
    (rich : ∀ i, ∀ᶠ r in U, N r ≤ K*(W.marks i r).card) : False := by
  classical
  let φ := algebraMap F (AlgebraicClosure F)
  obtain ⟨pal,counts,speeds⟩ := field_palettes hF δ (I := F×F) Prod.fst Prod.snd
  have hs (a b q : F×F) (ha : a∈splitUnit q) (hb : b∈splitUnit q) :
      ∃ x∈pal a, ∃ y∈pal b, (δ (Dpair a b))^2 = (x+y)^2 * Dpair a b * (Dpair a b-4) := by
    have he : (a.1-b.1)*(a.2-b.2)=Dpair a b := by unfold Dpair; ring
    simpa only [he] using speeds a b q.1 q.2 ha hb
  let Q := fun i r ↦ mapped φ (W.marks i r)
  let E := makeRole φ δ W.marks W.B W.b pal
  let G := makeRole φ δ W.marks W.C W.c pal
  refine impossible (a := fun i ↦ jet φ δ (W.anchor i)) (A₀ := fun i ↦ liftSet φ (pal (W.anchor i)))
    (U := U) (N := N) (Wb := W₀) (Wc := W₀) (hb := fun s ↦ height hF s.2.1 s.2.2)
    (hc := fun s ↦ height hF s.2.1 s.2.2) (qb := unitPinThreshold) (qc := unitPinThreshold)
    (tb := sharedMatchThreshold 1) (tc := sharedMatchThreshold 1) E G Q ?_ ?_ (φ.injective.comp az) (φ.injective.comp aw)
    ?_ ?_ threeUnique ?_ grow hK ?_
  · apply roleData φ hF δ U N W.anchor W.marks W.B W.b pal az aw (cap.mono fun _ e ↦ e.1)
      (equal.mono fun _ h p hp ↦ h p (.inl hp)) counts
      (fun i ↦ (hv.moving i).mono fun _ h q hq ↦ (h q hq).1)
    exact fun i ↦ (hv.trueAt i).mono fun _ h q hq ↦ hs _ _ _ (h q hq).hits.1 (h q hq).hits.2.1
  · apply roleData φ hF δ U N W.anchor W.marks W.C W.c pal az aw (cap.mono fun _ e ↦ e.2)
      (equal.mono fun _ h p hp ↦ h p (.inr hp)) counts
      (fun i ↦ (hv.moving i).mono fun _ h q hq ↦ (h q hq).2)
    exact fun i ↦ (hv.trueAt i).mono fun _ h q hq ↦ hs _ _ _ (h q hq).hits.1 (h q hq).hits.2.2
  · apply roleValid (a := W.anchor); intro i
    filter_upwards [hv.inWindow i,hv.trueAt i] with r hw ht
    exact fun q hq ↦ ⟨(hw q hq).1,(ht q hq).ab.symm,(ht q hq).hits.1,(ht q hq).hits.2.1⟩
  · apply roleValid (a := W.anchor); intro i
    filter_upwards [hv.inWindow i,hv.trueAt i] with r hw ht
    exact fun q hq ↦ ⟨(hw q hq).2,(ht q hq).ac.symm,(ht q hq).hits.1,(ht q hq).hits.2.2⟩
  · intro i; filter_upwards [hv.trueAt i] with r ht
    intro y hy; obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
    change TrueStar splitUnit (tup φ q) (tup φ (W.anchor i))
      ((makeRole φ δ W.marks W.B W.b pal).endpoint.atMark i r (tup φ q))
      ((makeRole φ δ W.marks W.C W.c pal).endpoint.atMark i r (tup φ q))
    rw [atMark_map,atMark_map]; exact push_star φ (ht q hq)
  · intro i; simpa [Q,mapped] using rich i

end Erdos104.HighCurve13
