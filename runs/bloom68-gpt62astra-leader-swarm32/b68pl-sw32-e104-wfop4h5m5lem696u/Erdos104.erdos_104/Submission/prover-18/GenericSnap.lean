import Mathlib

/-! Selecting minimal components under filter-generic points while retaining actual ordinary
specializations. No analytic continuation, model completeness, or Bertini theorem is needed. -/
namespace Erdos104.GenericSnap
open Filter MvPolynomial
noncomputable section

section
variable {R S T : Type*} [CommRing R] [CommRing S] (l : Filter T) (φ : T → R →+* S)

def germHom : R →+* Germ l S := (Germ.coeRingHom l).comp (RingHom.pi φ)

lemma mem_ker {r : R} : r ∈ RingHom.ker (germHom l φ) ↔ ∀ᶠ t in l, (φ t) r = 0 :=
  Germ.coe_eq

/-- The generic vanishing ideal vanishes *in full* at filter-many actual points. Finiteness
is on generators and not on the permitted degree of specialized identities. -/
theorem eventually_specializes [IsNoetherianRing R] :
    ∀ᶠ t in l, RingHom.ker (germHom l φ) ≤ RingHom.ker (φ t) := by
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (RingHom.ker (germHom l φ))
  have H (p) (hp : p ∈ s) := (mem_ker l φ).1 ((show p ∈ RingHom.ker (germHom l φ) by
    rw [← hs]; exact Submodule.subset_span hp))
  filter_upwards [s.eventually_all.mpr H] with t ht
  rw [← hs]; exact Ideal.span_le.mpr ht

end

section
variable {k T σ : Type*} [Field k] (u : Ultrafilter T) (x : T → σ → k)

abbrev vanishing : Ideal (MvPolynomial σ k) := RingHom.ker (germHom u (fun t => eval (x t)))

/-- Rationals are represented by numerator/denominator so one may also evaluate them at a
prime below the generic vanishing ideal. -/
def ratio (x : σ → k) (p q : MvPolynomial σ k) : k := eval x p / eval x q

theorem component [Finite σ] {J : Ideal (MvPolynomial σ k)} (hJ : J ≤ vanishing u x) :
    ∃ P ∈ J.minimalPrimes, P ≤ vanishing u x ∧ ∀ᶠ t in u, P ≤ RingHom.ker (eval (x t)) := by
  have hv : (vanishing u x).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p,hp,hpg⟩ := Ideal.exists_minimalPrimes_le hJ
  exact ⟨p,hp,hpg,(eventually_specializes (u : Filter T) (fun t => eval (x t))).mono (fun _ ht => hpg.trans ht)⟩

variable (P : Ideal (MvPolynomial σ k)) [P.IsPrime]

abbrev Carrier := FractionRing ((MvPolynomial σ k)⧸P)

def image : MvPolynomial σ k →+* Carrier P :=
  (algebraMap _ (Carrier P)).comp (Ideal.Quotient.mk P)

def point (i : σ) := image P (X i)

omit [P.IsPrime] in
@[simp] lemma image_C (c : k) : image P (C c) = algebraMap k (Carrier P) c := by
  change (algebraMap (MvPolynomial σ k ⧸ P) _) (algebraMap k _ c) = _
  exact (IsScalarTower.algebraMap_apply k _ _ c).symm

theorem image_eq : image P = eval₂Hom (algebraMap k (Carrier P)) (point P) := by
  ext a
  · simp
  · simp [point]

omit [P.IsPrime] in
lemma image_eq_zero (z : MvPolynomial σ k) : image P z = 0 ↔ z ∈ P := by
  change (algebraMap _ (Carrier P)) ((Ideal.Quotient.mk P) z) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

/-- The generic coordinates generate the residue function field as a field over `k`. -/
theorem generates : IntermediateField.adjoin k (Set.range (point P)) = ⊤ := by
  let L := IntermediateField.adjoin k (Set.range (point P))
  have hp (z : MvPolynomial σ k) : image P z ∈ L := by
    induction z using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simpa using L.add_mem hp hq
    | mul_X q j h => rw [map_mul]; exact L.mul_mem h (IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩)
  apply top_unique; intro z _
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (MvPolynomial σ k ⧸P) z
  rw [← he]
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact L.div_mem (hp a) (hp b)

/-- A denominator nonzero on filter-many snapshots is nonzero on their minimal component. -/
theorem denominator {P : Ideal (MvPolynomial σ k)} [P.IsPrime] (hle : P ≤ vanishing u x)
    {q : MvPolynomial σ k} (hq : ∀ᶠ t in u, eval (x t) q ≠ 0) : image P q ≠ 0 := by
  intro h
  obtain ⟨t,ht,ht'⟩ := (((mem_ker (u : Filter T) (fun t => eval (x t))).mp (hle ((image_eq_zero P q).mp h))).and hq).exists
  exact ht' ht

/-- Equality of generic rational functions transfers to every actual specialization in their
domains. The specializing set of snapshots is uniform for all rational expressions over k. -/
theorem rational_specializes {t : T} {P : Ideal (MvPolynomial σ k)} [P.IsPrime]
    (ht : P ≤ RingHom.ker (eval (x t))) (p q a b : MvPolynomial σ k)
    (hq : eval (x t) q ≠ 0) (hb : eval (x t) b ≠ 0)
    (he : image P p / image P q = image P a / image P b) : ratio (x t) p q = ratio (x t) a b := by
  have hq' := fun h => hq (ht ((image_eq_zero P q).mp h)); have hb' := fun h => hb (ht ((image_eq_zero P b).mp h))
  apply (div_eq_div_iff hq hb).mpr
  have h := (div_eq_div_iff hq' hb').mp he
  have hmem := (image_eq_zero P (p*b-a*q)).mp (by simp [h])
  exact sub_eq_zero.mp (by simpa [RingHom.mem_ker] using ht hmem)

/-- Nonconstancy of a rational expression survives moving from the point with values in the
germ field to any irreducible component above its specialization. -/
theorem ratio_nonconstant {P : Ideal (MvPolynomial σ k)} [P.IsPrime] [Finite σ]
    (hle : P ≤ vanishing u x) (p q : MvPolynomial σ k) (hq : ∀ᶠ t in u, eval (x t) q ≠ 0)
    (hvar : ∀ c : k, ∃ᶠ t in u, ratio (x t) p q ≠ c) (c : k) :
    image P p / image P q ≠ algebraMap k (Carrier P) c := by
  intro he
  obtain ⟨t,ht,hdt,htc⟩ := ((hvar c).and_eventually ((eventually_specializes (u : Filter T) (fun t => eval (x t))).and hq)).exists
  have h := rational_specializes x (hle.trans hdt) p q (C c) 1 htc (by simp) (by simpa using he)
  exact ht (by simpa [ratio] using h)

end
end
end Erdos104.GenericSnap
