import Submission.FieldSpread

/-!
# Redraws of a finite diagram in an ultrafilter field

Polynomial tests, including disequalities, are realized simultaneously at ordinary indices.
-/

namespace Erdos104.UltraSpread

open Filter
open scoped Polynomial Classical

variable {ι K : Type*} (u : Ultrafilter ι)

/-- Constants in a field of germs. -/
def incl [Semiring K] : K →+* Germ (u : Filter ι) K :=
  (Germ.coeRingHom _).comp (Pi.constRingHom ι K)

theorem germ_charZero [Field K] [CharZero K] : CharZero (Germ (u : Filter ι) K) :=
  charZero_of_injective_ringHom (incl u : K →+* _).injective

/-- Every ordinary test of equality has one definite eventual value. -/
theorem eventually_eq_iff {X : Type*} (v w : ι → X) :
    ∀ᶠ k in u, v k = w k ↔ (v : Germ (u : Filter ι) X) = w := by
  by_cases h : (v : Germ (u : Filter ι) X) = w
  · filter_upwards [Germ.coe_eq.mp h] with k hk
    exact ⟨fun _ ↦ h, fun _ ↦ hk⟩
  · have hn : ∀ᶠ k in u, v k ≠ w k := Ultrafilter.eventually_not.mpr (Germ.coe_eq.not.mp h)
    filter_upwards [hn] with k hk
    simp only [hk, h]

/-- Algebraic closure of a constant-field ultraproduct, directly from polynomial
coefficient lifting. -/
theorem germ_isAlgClosed [Field K] [IsAlgClosed K] : IsAlgClosed (Germ (u : Filter ι) K) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hmon hirr
  let c : (ι → K) →+* Germ (u : Filter ι) K := Germ.coeRingHom _
  have sc : Function.Surjective c := fun z ↦ Germ.inductionOn z fun y ↦ ⟨y,rfl⟩
  obtain ⟨q,hq⟩ := Polynomial.map_surjective c sc p
  let d := p.natDegree
  have hd : 0 < d := Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)
  let Q (k : ι) := q.map (Pi.evalRingHom (fun _ : ι ↦ K) k)
  have hd1 : c (q.coeff d) = 1 := by
    rw [← Polynomial.coeff_map, hq]
    exact hmon.coeff_natDegree
  have hd1' : ∀ᶠ k in u, q.coeff d k = 1 := Germ.coe_eq.mp hd1
  let r (k : ι) := if h : ∃ z : K, (Q k).eval z = 0 then h.choose else 0
  have hr : ∀ᶠ k in u, (Q k).eval (r k) = 0 := by
    filter_upwards [hd1'] with k hk
    have hdQ : d ≤ (Q k).natDegree := Polynomial.le_natDegree_of_ne_zero (by simp [Q, Polynomial.coeff_map, hk])
    have hdeg : (Q k).degree ≠ 0 := Polynomial.degree_ne_of_natDegree_ne (by omega : (Q k).natDegree ≠ 0)
    have hrk : ∃ z, (Q k).eval z = 0 := IsAlgClosed.exists_root (Q k) hdeg
    dsimp only [r]
    rw [dif_pos hrk]
    exact hrk.choose_spec
  refine ⟨c r, ?_⟩
  rw [←hq, Polynomial.eval_map_apply]
  apply Germ.coe_eq.mpr
  filter_upwards [hr] with k hk
  exact (Polynomial.eval_map_apply (p := q) (Pi.evalRingHom (fun _ : ι ↦ K) k) r).symm.trans hk

section Diagram

variable {V R S : Type*} [CommRing R] [CommRing S]

/-- Evaluate integral-coefficient tests, without placing algebra structures on the germs. -/
noncomputable def atZ (x : V → R) (p : MvPolynomial V ℤ) : R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) x p

lemma map_atZ (f : R →+* S) (x : V → R) (p : MvPolynomial V ℤ) :
    f (atZ x p) = atZ (fun j ↦ f (x j)) p := by
  simp only [atZ, MvPolynomial.map_eval₂Hom]
  congr 2
  exact RingHom.ext_int _ _

/-- Eventual truth of an atomic polynomial test agrees with truth in the field of germs. -/
lemma eventually_test (x : V → ι → R) (p : MvPolynomial V ℤ) :
    ∀ᶠ m in u, atZ (fun j ↦ x j m) p = 0 ↔ atZ (fun j ↦ Germ.ofFun (l := (u : Filter ι)) (x j)) p = 0 := by
  let c : (ι → R) →+* Germ (u : Filter ι) R := Germ.coeRingHom _
  have hv : (fun m ↦ atZ (fun j ↦ x j m) p) = atZ x p := by
    funext m
    exact (map_atZ (Pi.evalRingHom (fun _ : ι ↦ R) m) x p).symm
  have h := eventually_eq_iff u (fun m ↦ atZ (fun j ↦ x j m) p) (0 : ι → R)
  simp only [Pi.zero_apply] at h
  change (∀ᶠ m in u, atZ (fun j ↦ x j m) p = 0 ↔ c _ = c 0) at h
  change ∀ᶠ m in u, atZ (fun j ↦ x j m) p = 0 ↔ atZ (fun j ↦ c (x j)) p = 0
  simpa only [hv, map_atZ, map_zero] using h

/-- Test sets are finite but do not have a prescribed degree, number of variables or cardinal cap. -/
def Matches (T : Finset (MvPolynomial V ℤ)) (x y : V → R) : Prop :=
  ∀ p ∈ T, atZ x p = 0 ↔ atZ y p = 0

lemma eventually_matches (x y : V → ι → R) (T : Finset (MvPolynomial V ℤ))
    (h : Matches T (fun j ↦ Germ.ofFun (l := (u : Filter ι)) (x j))
      (fun j ↦ Germ.ofFun (l := (u : Filter ι)) (y j))) :
    ∀ᶠ m in u, Matches T (fun j ↦ x j m) (fun j ↦ y j m) := by
  apply (T.eventually_all).mpr
  intro p hp
  filter_upwards [eventually_test u x p, eventually_test u y p] with m hx hy
  exact hx.trans ((h p hp).trans hy.symm)

end Diagram

section Redraw

variable {V : Type*} [Finite V] [Field K]

/-- Realization of a finite piece of an automorphism of a field of germs. Matches all the
selected integer-polynomial zero/nonzero tests, as well as all fixed/moved coordinate decisions. -/
theorem eventual_redraw (x : V → ι → K) (T : Finset (MvPolynomial V ℤ)) {F : Type*} [Field F]
    [Algebra F (Germ (u : Filter ι) K)] (g : Germ (u : Filter ι) K ≃ₐ[F] Germ (u : Filter ι) K) :
    ∃ y : V → ι → K, (∀ᶠ m in u,
        Matches T (fun j ↦ x j m) (fun j ↦ y j m) ∧
        ∀ j, y j m = x j m ↔ g (x j : Germ (u : Filter ι) K) = x j) := by
  have sur (j : V) : ∃ w : ι → K, (w : Germ (u : Filter ι) K) = g (x j : Germ (u : Filter ι) K) :=
    Germ.inductionOn (g (x j : Germ (u : Filter ι) K)) fun w ↦ ⟨w,rfl⟩
  choose y hy using sur
  refine ⟨y, ?_⟩
  refine Filter.Eventually.and (eventually_matches u x y T ?_) (Filter.eventually_all.mpr ?_)
  · intro p _
    simp only [hy]
    change _ ↔ atZ (fun j ↦ g.toRingHom (x j : Germ (u : Filter ι) K)) p = 0
    rw [← map_atZ, map_eq_zero]
  · intro j
    exact (eventually_eq_iff u (y j) (x j)).mono fun m hm ↦ by simpa only [hy] using hm

/-- Transport an ordinary pinned redraw bound on a finite patch to **any** subfield
`F` of the ultraproduct. The first (real, for the application) drawing is given at
every index by `x`; an upper bound need only hold eventually for these drawings.
The mask `T` can encode all nondegeneracies and unit incidences needed of the second
(complex) snapshot; its size and degree are unrestricted for this finite patch. -/
theorem card_mixed_base_le [CharZero K] [IsAlgClosed K] {I J : Type*} (x : V → ι → K)
    (F : Subfield (Germ (u : Filter ι) K)) (T : Finset (MvPolynomial V ℤ))
    (s : Finset I) (a : I → J → V × V) (B : ℕ)
    (h : ∀ᶠ m in u, ∀ y : V → K, Matches T (fun j ↦ x j m) y →
      (s.filter fun i ↦ FieldSpread.Mixed
        (fun t : V × V ↦ y t.1 = x t.1 m ∧ y t.2 = x t.2 m) (a i)).card ≤ B) :
    (s.filter fun i ↦ FieldSpread.Mixed
      (fun t : V × V ↦ (x t.1 : Germ (u : Filter ι) K) ∈ F ∧ (x t.2 : Germ (u : Filter ι) K) ∈ F)
      (a i)).card ≤ 2 * B := by
  have : CharZero (Germ (u : Filter ι) K) := germ_charZero u
  have : IsAlgClosed (Germ (u : Filter ι) K) := germ_isAlgClosed u
  let pts (i : I) (j : J) : Germ (u : Filter ι) K × Germ (u : Filter ι) K :=
    (↑(x (a i j).1), ↑(x (a i j).2))
  have hh (g : Germ (u : Filter ι) K ≃ₐ[F] Germ (u : Filter ι) K) :
      (s.filter fun i ↦ FieldSpread.Mixed (fun p ↦ g • p = p) (pts i)).card ≤ B := by
    obtain ⟨y, hy⟩ := eventual_redraw u x T g
    obtain ⟨m, hm, hmT, hf⟩ := (h.and hy).exists
    refine (Finset.card_le_card ?_).trans (hm _ hmT)
    intro i hi
    obtain ⟨his, hmix⟩ := Finset.mem_filter.mp hi
    have he (j : J) : g • pts i j = pts i j ↔
        y (a i j).1 m = x (a i j).1 m ∧ y (a i j).2 m = x (a i j).2 m := by
      rw [hf, hf]
      exact Prod.ext_iff
    apply Finset.mem_filter.mpr
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hmix
    exact ⟨his, ⟨j, (he _).mp hj⟩, ⟨k, (he _).not.mp hk⟩⟩
  have hb := FieldSpread.card_mixed_over_le s pts B hh
  refine le_trans (Finset.card_le_card ?_) hb
  intro i hi
  obtain ⟨his, ⟨j, hj⟩, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hi
  have hbase (w : Germ (u : Filter ι) K) : w ∈ Set.range (algebraMap F (Germ (u : Filter ι) K)) ↔ w ∈ F := by
    constructor
    · rintro ⟨z, rfl⟩
      exact z.2
    · intro hz
      exact ⟨⟨w,hz⟩, rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨his, ⟨j, (hbase _).mpr hj.1, (hbase _).mpr hj.2⟩, k, ?_⟩
  exact fun bad ↦ hk ⟨(hbase _).mp bad.1, (hbase _).mp bad.2⟩

end Redraw

end Erdos104.UltraSpread
