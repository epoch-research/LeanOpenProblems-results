import Mathlib
noncomputable section
open Filter Polynomial
namespace Erdos104.FoldLimit
variable {I : Type*}
abbrev Base (u : Ultrafilter I) (k : Type*) := Germ (u : Filter I) k
structure Presentation (l : Filter I) (D S : Type*) (R : I → Type*)
    [CommSemiring D] [CommSemiring S] [∀ i, CommSemiring (R i)] where
  quotient : D →+* S
  slice : ∀ i, D →+* R i
  onto : Function.Surjective quotient
  eq_iff : ∀ p q, quotient p = quotient q ↔ ∀ᶠ i in l, slice i p = slice i q
def germPresentation (l : Filter I) (k : Type*) [CommSemiring k] :
    Presentation l (I → k) (Germ l k) (fun _ => k) where
  quotient := Germ.coeRingHom l
  slice := Pi.evalRingHom _
  onto x := Germ.inductionOn x (fun f => ⟨f, rfl⟩)
  eq_iff _ _ := Germ.coe_eq
namespace Presentation
variable {l : Filter I} {D S : Type*} {R : I → Type*}
variable [CommSemiring D] [CommSemiring S] [∀ i, CommSemiring (R i)]
private theorem map_eq_iff_on {T : Type*} [CommSemiring T] (f : D →+* T) (p q : D[X]) :
    p.map f = q.map f ↔ ∀ n ∈ p.support ∪ q.support, f (p.coeff n) = f (q.coeff n) := by
  constructor
  · intro h n _
    simpa using congrArg (fun z : T[X] => z.coeff n) h
  · intro h
    ext n
    by_cases hn : n ∈ p.support ∪ q.support
    · simpa using h n hn
    · simp only [Finset.mem_union, not_or] at hn
      simp [notMem_support_iff.mp hn.1, notMem_support_iff.mp hn.2]
def poly (P : Presentation l D S R) : Presentation l D[X] S[X] (fun i => (R i)[X]) where
  quotient := mapRingHom P.quotient
  slice i := mapRingHom (P.slice i)
  onto := map_surjective _ P.onto
  eq_iff p q := by
    simp only [coe_mapRingHom, map_eq_iff_on, Finset.eventually_all, P.eq_iff]
variable {u : Ultrafilter I} (P : Presentation (u : Filter I) D S R)
lemma ne_iff (p q : D) : P.quotient p ≠ P.quotient q ↔ ∀ᶠ i in u, P.slice i p ≠ P.slice i q :=
  (P.eq_iff p q).not.trans Ultrafilter.eventually_not.symm
lemma eventually_eq_test (p q : D) :
    ∀ᶠ i in u, (P.slice i p = P.slice i q ↔ P.quotient p = P.quotient q) := by
  by_cases h : P.quotient p = P.quotient q
  · exact ((P.eq_iff p q).mp h).mono fun _ hi => iff_of_true hi h
  · exact ((P.ne_iff p q).mp h).mono fun _ hi => iff_of_false hi h
lemma eventually_coeff_all (p : D[X]) {test : ∀ i, R i → S → Prop}
    (h : ∀ a : D, ∀ᶠ i in u, test i (P.slice i a) (P.quotient a)) :
    ∀ᶠ i in u, ∀ n, test i ((p.map (P.slice i)).coeff n) ((p.map P.quotient).coeff n) := by
  filter_upwards [p.support.eventually_all.mpr (fun n _ => h (p.coeff n)), h 0] with i hi h0 n
  rw [coeff_map, coeff_map]
  by_cases hn : n ∈ p.support
  · exact hi n hn
  · simpa only [notMem_support_iff.mp hn] using h0
lemma eventually_support (p : D[X]) :
    ∀ᶠ i in u, (p.map (P.slice i)).support = (p.map P.quotient).support := by
  have h := P.eventually_coeff_all p (test := fun _ a b => (a = 0 ↔ b = 0))
    (fun a => by simpa only [map_zero] using P.eventually_eq_test a 0)
  exact h.mono fun i hi => Finset.ext fun n => by simpa only [mem_support_iff] using (hi n).not
lemma eventually_natDegree (p : D[X]) :
    ∀ᶠ i in u, (p.map (P.slice i)).natDegree = (p.map P.quotient).natDegree :=
  (P.eventually_support p).mono fun _ h => natDegree_eq_of_degree_eq (congrArg Finset.max h)
def UnitsMatch : Prop := ∀ p : D, IsUnit (P.quotient p) ↔ ∀ᶠ i in u, IsUnit (P.slice i p)
private lemma unit_iff_coeff {A : Type*} [CommSemiring A] [NoZeroDivisors A] (p : A[X]) :
    IsUnit p ↔ IsUnit (p.coeff 0) ∧ C (p.coeff 0) = p := by
  rw [Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · rintro ⟨hr, hp⟩
    exact ⟨_, hr, hp⟩
theorem poly_unitsMatch [NoZeroDivisors S] [∀ i, NoZeroDivisors (R i)] (h : P.UnitsMatch) :
    P.poly.UnitsMatch := by
  intro p
  have he := P.poly.eq_iff (C (p.coeff 0)) p
  change (C (p.coeff 0)).map P.quotient = p.map P.quotient ↔
    ∀ᶠ i in (u : Filter I), (C (p.coeff 0)).map (P.slice i) = p.map (P.slice i) at he
  change IsUnit (p.map P.quotient) ↔ ∀ᶠ i in (u : Filter I), IsUnit (p.map (P.slice i))
  simp only [map_C] at he
  simp only [unit_iff_coeff, coeff_map, eventually_and, he, h (p.coeff 0)]
theorem irreducible_of_eventually (hu : P.UnitsMatch) {p : D}
    (hi : ∀ᶠ i in u, Irreducible (P.slice i p)) : Irreducible (P.quotient p) := by
  constructor
  · intro h
    exact (hi.and ((hu p).mp h)).exists.elim fun _ ⟨ha, hb⟩ => ha.not_isUnit hb
  · intro a b hab
    obtain ⟨a, rfl⟩ := P.onto a
    obtain ⟨b, rfl⟩ := P.onto b
    have he := (P.eq_iff p (a * b)).mp (by simpa using hab)
    rw [hu a, hu b, ← Ultrafilter.eventually_or]
    filter_upwards [hi, he] with i hir hiab
    exact hir.isUnit_or_isUnit (by simpa using hiab)
end Presentation
lemma germ_unitsMatch (u : Ultrafilter I) (k : Type*) [Field k] :
    (germPresentation (u : Filter I) k).UnitsMatch := by
  intro p
  simpa only [isUnit_iff_ne_zero, map_zero] using
    (germPresentation (u : Filter I) k).ne_iff p 0
end Erdos104.FoldLimit
