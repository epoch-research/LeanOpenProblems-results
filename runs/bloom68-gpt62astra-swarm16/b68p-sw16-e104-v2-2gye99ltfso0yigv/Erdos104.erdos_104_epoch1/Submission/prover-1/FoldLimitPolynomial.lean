import Submission.FoldLimitCore
noncomputable section
open Filter Polynomial
namespace Erdos104.FoldLimit
variable {I : Type*} {k : Type*}
abbrev Tri (R : Type*) [Semiring R] := R[X][X][X]
abbrev triMap {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) : Tri R →+* Tri S :=
  mapRingHom (mapRingHom (mapRingHom f))
abbrev coeff3 {R : Type*} [Semiring R] (p : Tri R) (r s t : ℕ) :=
  (((p.coeff r).coeff s).coeff t)
lemma coeff3_triMap {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p : Tri R)
    (r s t : ℕ) : coeff3 (triMap f p) r s t = f (coeff3 p r s t) := by
  simp only [coeff3, triMap, coe_mapRingHom, coeff_map]
def Bounded {R : Type*} [Semiring R] (d : ℕ) (p : Tri R) : Prop :=
  p.natDegree ≤ d ∧ (∀ r, (p.coeff r).natDegree ≤ d) ∧
    ∀ r s, ((p.coeff r).coeff s).natDegree ≤ d
section Box
variable [CommSemiring k]
def box (d : ℕ) (H : I → Tri k) : Tri (I → k) := by
  classical
  exact ofFn (d+1) fun r => ofFn (d+1) fun s => ofFn (d+1) fun t i => coeff3 (H i) r s t
lemma coeff3_box (d : ℕ) (H : I → Tri k) (r s t : ℕ) :
    coeff3 (box d H) r s t = if r ≤ d ∧ s ≤ d ∧ t ≤ d then fun i => coeff3 (H i) r s t else 0 := by
  classical
  have he : (r ≤ d ∧ s ≤ d ∧ t ≤ d) ↔ (r < d+1 ∧ s < d+1 ∧ t < d+1) := by omega
  simp only [he]
  by_cases hr : r < d+1 <;> by_cases hs : s < d+1 <;> by_cases ht : t < d+1 <;>
    simp [coeff3, box, *, Nat.not_lt.mp]
lemma coeff3_outside {d : ℕ} {p : Tri k} (h : Bounded d p) {r s t : ℕ}
    (hbad : ¬(r ≤ d ∧ s ≤ d ∧ t ≤ d)) : coeff3 p r s t = 0 := by
  by_cases hr : r ≤ d
  · by_cases hs : s ≤ d
    · exact coeff_eq_zero_of_natDegree_lt ((h.2.2 r s).trans_lt
        (lt_of_not_ge fun ht => hbad ⟨hr, hs, ht⟩))
    · simp [coeff3, coeff_eq_zero_of_natDegree_lt ((h.2.1 r).trans_lt (lt_of_not_ge hs))]
  · simp [coeff3, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt (lt_of_not_ge hr))]
lemma specialize_box {d : ℕ} {H : I → Tri k} (i : I) (h : Bounded d (H i)) :
    triMap (Pi.evalRingHom _ i) (box d H) = H i := by
  ext r s t
  change coeff3 (triMap _ _) r s t = coeff3 _ r s t
  rw [coeff3_triMap, coeff3_box]
  split_ifs with hg
  · rfl
  · simpa only [map_zero] using (coeff3_outside h hg).symm
def limitPoly (u : Ultrafilter I) (d : ℕ) (H : I → Tri k) : Tri (Base u k) :=
  triMap (Germ.coeRingHom (u : Filter I)) (box d H)
theorem eventually_degrees_limitPoly {d : ℕ} {H : I → Tri k} (u : Ultrafilter I)
    (h : ∀ᶠ i in u, Bounded d (H i)) :
    ∀ᶠ i in u, (H i).natDegree = (limitPoly u d H).natDegree ∧
      (∀ r, ((H i).coeff r).natDegree = ((limitPoly u d H).coeff r).natDegree) ∧
      ∀ r s, (((H i).coeff r).coeff s).natDegree = (((limitPoly u d H).coeff r).coeff s).natDegree := by
  let P := germPresentation (u : Filter I) k
  let p := box d H
  have hC := P.poly.poly.eventually_natDegree p
  have hB := P.poly.poly.eventually_coeff_all p (test := fun _ a b => a.natDegree = b.natDegree)
    P.poly.eventually_natDegree
  have hA := P.poly.poly.eventually_coeff_all p
    (test := fun _ a b => ∀ s, (a.coeff s).natDegree = (b.coeff s).natDegree)
    (fun q => P.poly.eventually_coeff_all q (test := fun _ a b => a.natDegree = b.natDegree)
      P.eventually_natDegree)
  filter_upwards [h, hC, hB, hA] with i hi hc hb ha
  rw [← specialize_box i hi]
  exact ⟨hc, hb, ha⟩
theorem bounded_limitPoly {d : ℕ} {H : I → Tri k} (u : Ultrafilter I)
    (h : ∀ᶠ i in u, Bounded d (H i)) : Bounded d (limitPoly u d H) := by
  obtain ⟨i, hi, hc, hb, ha⟩ := (h.and (eventually_degrees_limitPoly u h)).exists
  exact ⟨hc ▸ hi.1, fun r => hb r ▸ hi.2.1 r, fun r s => ha r s ▸ hi.2.2 r s⟩
theorem natDegree_pos_limitPoly {d : ℕ} {H : I → Tri k} (u : Ultrafilter I)
    (h : ∀ᶠ i in u, Bounded d (H i)) :
    0 < (limitPoly u d H).natDegree ↔ ∀ᶠ i in u, 0 < (H i).natDegree := by
  refine (eventually_const (f := (u : Filter I))).symm.trans (eventually_congr ?_)
  exact (eventually_degrees_limitPoly u h).mono fun _ hi => by rw [hi.1]
end Box
theorem irreducible_limitPoly [Field k] {d : ℕ} {H : I → Tri k} (u : Ultrafilter I)
    (h : ∀ᶠ i in u, Bounded d (H i)) (hir : ∀ᶠ i in u, Irreducible (H i)) :
    Irreducible (limitPoly u d H) := by
  let P := germPresentation (u : Filter I) k
  have h₁ : P.poly.UnitsMatch := P.poly_unitsMatch (germ_unitsMatch u k)
  have h₂ : P.poly.poly.UnitsMatch := P.poly.poly_unitsMatch h₁
  have h₃ : P.poly.poly.poly.UnitsMatch := P.poly.poly.poly_unitsMatch h₂
  apply P.poly.poly.poly.irreducible_of_eventually (p := box d H) h₃
  refine (h.and hir).mono fun i hi => ?_
  dsimp only [P, Presentation.poly, germPresentation]
  exact (specialize_box i hi.1).symm ▸ hi.2
end Erdos104.FoldLimit
