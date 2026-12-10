import Submission.SMT21.MobileSupport104
import Submission.SMT21.ShiftedPinObstruction104

/-! # High points with many square lenses to a fixed set of moving pins -/

open scoped WithZero BigOperators
open TauCeti Finset
namespace Erdos104.Wronskian
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [IsAlgClosed K] [CharZero K] [CharZero F]
variable (H : IsFunctionField K F)

/-- Injectively index some `N` elements of a sufficiently large finite set. -/
noncomputable def pickEmbedding {ι : Type*} (A : Finset ι) {N : ℕ} (h : N ≤ A.card) : Fin N ↪ ι :=
  ((Fin.castLEEmb (m := Fintype.card A) (by simpa using h)).trans
    (Fintype.equivFin A).symm.toEmbedding).trans (Function.Embedding.subtype _)

lemma pickEmbedding_mem {ι : Type*} (A : Finset ι) {N : ℕ} (h : N ≤ A.card) (j) :
    pickEmbedding A h j ∈ A := ((Fintype.equivFin A).symm ((Fin.castLEEmb (m := Fintype.card A)
      (by simpa using h)) j)).property

def unitPinThreshold : ℕ := sharedMatchThreshold shiftThreshold

/-- Sequence-length-independent square-test classification threshold. -/
theorem unit_pins_of_many {q : ℕ} (hq : unitPinThreshold ≤ q)
    (a b : Fin q → F) (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ C : ℤ, ∀ x y : F, C < height0 H x → height0 H x = height0 H y →
      (∀ i, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) →
      ∃ (p : Fin 3 ↪ Fin q) (o u : F), throughPins a b ha hb p = .circle o u 1 ∧ (x-o)*(y-u)=1 := by
  classical
  obtain ⟨C0,hC0⟩ := many_pins_support H (M := shiftThreshold) (by decide) hq a b ha hb
  let W := throughPins a b ha hb
  let A (p : Fin 3 ↪ Fin q) := univ.filter (fun i => (W p).fn (a i) (b i)=0)
  have bound (p : Fin 3 ↪ Fin q) : ∃ C : ℤ, ∀ x y : F, C < height0 H x →
      (∀ i, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) →
      (W p).fn x y = 0 → shiftThreshold ≤ (A p).card →
      ∃ o u : F, W p = .circle o u 1 ∧ (x-o)*(y-u)=1 := by
    by_cases hp : shiftThreshold ≤ (A p).card
    · let j := pickEmbedding _ hp
      have hrs (i : Fin shiftThreshold) : (W p).fn (a (j i)) (b (j i)) = 0 :=
        (mem_filter.mp (pickEmbedding_mem _ hp i)).2
      have hpro : (W p).Proper := (throughPins_spec a b ha hb p).1
      cases he : W p with
      | line m c =>
        obtain ⟨C,hC⟩ := line_height_bounded H (a ∘ j) (b ∘ j) (ha.comp j.injective) le_rfl m c
          (by simpa only [he,ChartSupport.Proper] using hpro)
          (fun i => sub_eq_zero.mp (by simpa only [he,ChartSupport.fn,Function.comp_apply] using hrs i))
        exact ⟨C,fun x y hxy hsq hw _ => (not_le.mpr hxy (hC x y (sub_eq_zero.mp hw) (fun i => hsq (j i)))).elim⟩
      | circle o u ρ =>
        by_cases hρ : ρ=1
        · subst ρ; exact ⟨0,fun x y _ _ hw _ => ⟨o,u,rfl,sub_eq_zero.mp hw⟩⟩
        obtain ⟨C,hC⟩ := nonunit_circle_height_bounded H (a ∘ j) (b ∘ j) (ha.comp j.injective)
          le_rfl o u ρ (by simpa only [he,ChartSupport.Proper] using hpro) hρ
          (fun i => sub_eq_zero.mp (by simpa only [he,ChartSupport.fn,Function.comp_apply] using hrs i))
        exact ⟨C,fun x y hxy hsq hw _ => (not_le.mpr hxy (hC x y (sub_eq_zero.mp hw) (fun i => hsq (j i)))).elim⟩
    · exact ⟨0,fun _ _ _ _ _ h => (hp h).elim⟩
  choose C hC using bound
  let B := ∑ p, max 0 (C p)
  refine ⟨max C0 B,?_⟩
  intro x y hh heq hsq
  obtain ⟨p,hw,hsize⟩ := hC0 x y ((le_max_left ..).trans_lt hh) heq hsq
  have hCp : C p ≤ B := (le_max_right 0 _).trans (single_le_sum (f := fun p => max 0 (C p))
    (fun _ _ => le_max_left ..) (mem_univ _))
  exact ⟨p,hC p x y (hCp.trans_lt ((le_max_right ..).trans_lt hh)) hsq hw hsize⟩

/-- A fixed proper (1,1) relation through a high point cannot miss *all* of a large
finite family of its lens-neighbor pins. Coefficient heights and cutoff need not be uniform. -/
theorem off_support_bound {q : ℕ} (hq : sharedMatchThreshold 1 ≤ q) (W : ChartSupport F)
    (a b : Fin q → F) (ha : Function.Injective a) (hout : ∀ i, W.fn (a i) (b i) ≠ 0) :
    ∃ C : ℤ, ∀ x y : F, W.fn x y = 0 → height0 H x = height0 H y →
      (∀ i, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) → height0 H x ≤ C := by
  classical
  let S0 := allOrderSupport H W.coeff ∪ allOrderSupport H (fun i => W.fn (a i) (b i))
  let S := pinExclusions H a b S0
  obtain ⟨C,hc,hC⟩ := many_commonHits_of_threshold H 1 hq a b ha S
  refine ⟨C,?_⟩
  intro x y hW hxy hsq
  by_contra! h
  obtain ⟨I,hI,hits⟩ := hC x y h hxy hsq
  obtain ⟨i,hi⟩ := card_pos.mp hI
  have ww := hits i hi
  obtain ⟨P,hP⟩ := card_pos.mp (show 0 < (commonHits H x y (a i) (b i) S).card by omega)
  obtain ⟨hS,hsx,hsy⟩ := (mem_commonHits H ..).1 hP
  obtain ⟨hS0,hai,hbi,_⟩ := outside_pinExclusions H hS
  have hcoe (j) : P.valuation (W.coeff j) ≤ 1 := P.mem_integers_iff.1 (P.mem_integers_iff_ord_nonneg.2
    ((ord_eq_zero_outside H (fun h => hS0 (mem_union_left _ h)) j).ge))
  have hn : x-a i ≠ 0 := by intro h; simp [h] at hsx
  have hv := W.congruent P.valuation hcoe (P.mem_integers_iff.1 (hai i)) (P.mem_integers_iff.1 (hbi i))
    ((P.valuation_lt_one_iff_ord_pos hn).2 (by omega)) hsy
  rw [hW,zero_sub,P.valuation.map_neg] at hv
  exact (P.valuation_lt_one_iff_ord_pos (hout i)).1 hv |>.ne'
    (ord_eq_zero_outside H (fun h => hS0 (mem_union_right _ h)) i)

private lemma exists_finite_bound {ι : Type*} [Finite ι] (b : ι → ℤ) : ∃ C : ℤ, ∀ i, b i ≤ C := by
  classical
  let := Fintype.ofFinite ι
  exact ⟨∑ i, max 0 (b i),fun i => (le_max_right ..).trans
    (single_le_sum (f := fun j => max 0 (b j)) (fun _ _ => le_max_left ..) (mem_univ i))⟩

open Classical in
/-- Fixed finite family of moving pins. Above one height bound, *every* test pair having
enough square spokes has a unit support through it and all but a uniformly bounded number
of these neighbors. The uniform numbers `unitPinThreshold` and `sharedMatchThreshold 1`
do not depend on the function field, genus, finite pin set, or pin heights. -/
theorem classify_high_fixed_pins {ι : Type*} [Fintype ι] (a b : ι → F) (ha : Function.Injective a)
    (hb : Function.Injective b) : ∃ C : ℤ, ∀ (x y : F) (I : Finset ι),
      C < height0 H x → height0 H x = height0 H y → unitPinThreshold ≤ I.card →
      (∀ i ∈ I, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) →
      ∃ o u : F, (x-o)*(y-u)=1 ∧
        (I.filter fun i => (a i-o)*(b i-u) ≠ 1).card < sharedMatchThreshold 1 := by
  classical
  let M := unitPinThreshold
  let Q := Fin M ↪ ι
  have h (e : Q) := unit_pins_of_many H (q := M) le_rfl (a ∘ e) (b ∘ e) (ha.comp e.injective) (hb.comp e.injective)
  choose B hB using h
  let W := fun (e : Q) (p : Fin 3 ↪ Fin M) => throughPins (a ∘ e) (b ∘ e) (ha.comp e.injective) (hb.comp e.injective) p
  let N := sharedMatchThreshold 1
  let Q' := Fin N ↪ ι
  have l (e : Q) (p : Fin 3 ↪ Fin M) (g : Q') : ∃ C : ℤ, ∀ x y : F, (W e p).fn x y = 0 →
      (∀ i, (W e p).fn (a (g i)) (b (g i)) ≠ 0) → height0 H x = height0 H y →
      (∀ i, IsSquare ((x-a (g i))*(y-b (g i)) * ((x-a (g i))*(y-b (g i))-4))) → height0 H x ≤ C := by
    by_cases hall : ∀ i, (W e p).fn (a (g i)) (b (g i)) ≠ 0
    · obtain ⟨C,hC⟩ := off_support_bound H (q := N) le_rfl (W e p) (a ∘ g) (b ∘ g) (ha.comp g.injective) hall
      exact ⟨C,fun x y hw _ => hC x y hw⟩
    · exact ⟨0,fun _ _ _ hh => (hall hh).elim⟩
  choose B' hB' using l
  obtain ⟨S,hS⟩ := exists_finite_bound B
  obtain ⟨S',hS'⟩ := exists_finite_bound (fun t : Q × (Fin 3 ↪ Fin M) × Q' => B' t.1 t.2.1 t.2.2)
  refine ⟨max S S',?_⟩
  intro x y I hh heq hI hs
  let e : Q := pickEmbedding I hI
  have hbe := hS e
  obtain ⟨p,o,u,hW,hxy⟩ := hB e x y (hbe.trans_lt ((le_max_left ..).trans_lt hh)) heq
    (fun i => hs _ (pickEmbedding_mem I hI i))
  refine ⟨o,u,hxy,?_⟩
  let Bad := I.filter fun i => (a i-o)*(b i-u) ≠ 1
  change Bad.card < N
  by_contra! hn
  let g : Q' := pickEmbedding Bad hn
  have hbg (i : Fin N) : g i ∈ Bad := pickEmbedding_mem Bad hn i
  have hout (i) : (W e p).fn (a (g i)) (b (g i)) ≠ 0 := by
    have := (mem_filter.1 (hbg i)).2
    simpa only [W, hW, ChartSupport.fn, Ne, sub_eq_zero] using this
  have hw' : (W e p).fn x y=0 := by rw [show W e p = _ from hW]; exact sub_eq_zero.mpr hxy
  have hub := hB' e p g x y hw' hout heq (fun i => hs _ (mem_filter.mp (hbg i)).1)
  have hBge : B' e p g ≤ S' := hS' (e,p,g)
  exact (le_max_right .. |>.trans_lt hh).not_ge (hub.trans hBge)

end Erdos104.Wronskian
