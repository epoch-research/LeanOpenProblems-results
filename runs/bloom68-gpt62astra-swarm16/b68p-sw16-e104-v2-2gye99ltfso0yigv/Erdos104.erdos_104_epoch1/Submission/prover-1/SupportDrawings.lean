import Submission.GermGaussianSupport

/-! Finite designated-star incidence assertions lift from the real plane to any
(iterated) real ultrapower, for nonzero bounded-degree supported labels. -/

open Filter MvPolynomial
namespace Erdos104.StarSupport

variable {V E R ι : Type*}

def dsq [CommRing R] (p q : R × R) : R := (p.1-q.1)^2 + (p.2-q.2)^2

/-- A labelled collection of genuine occurrences at *distinct* unit centers, with three
different sites at every occurrence. No nonedges are asserted. -/
structure Drawing (R V E : Type*) [CommRing R] (slots : E → Fin 3 → V) where
  site : V → R × R
  center : E → R × R
  injSite : Function.Injective site
  injCenter : Function.Injective center
  diffSlots : ∀ e, Function.Injective (slots e)
  unit : ∀ e j, dsq (site (slots e j)) (center e) = 1

open GermSupport
variable (u : Ultrafilter ι) [Field R]
local notation "U" => Germ (u : Filter ι) R

noncomputable def pointRep (p : U × U) (i : ι) : R × R := (rep u p.1 i, rep u p.2 i)

omit [Field R] in
lemma point_eq_iff (p q : U × U) : p = q ↔ ∀ᶠ i in u, pointRep u p i = pointRep u q i := by
  constructor
  · rintro rfl; exact .of_forall (fun _ ↦ rfl)
  · intro H; apply Prod.ext
    · rw [← ofFun_rep u p.1,← ofFun_rep u q.1]; exact Germ.coe_eq.mpr <| H.mono fun _ h ↦ congrArg Prod.fst h
    · rw [← ofFun_rep u p.2,← ofFun_rep u q.2]; exact Germ.coe_eq.mpr <| H.mono fun _ h ↦ congrArg Prod.snd h

omit [Field R] in
lemma eventually_point_injective [Finite V] (x : V → U × U) (h : Function.Injective x) :
    ∀ᶠ i in u, Function.Injective (fun v ↦ pointRep u (x v) i) := by
  change ∀ᶠ i in u, ∀ a b : V, pointRep u (x a) i = pointRep u (x b) i → a = b
  apply eventually_all.mpr; intro a
  apply eventually_all.mpr; intro b
  by_cases he : a = b
  · exact .of_forall fun _ _ ↦ he
  · have H := mt (point_eq_iff u (x a) (x b)).mpr (fun h' ↦ he (h h'))
    exact (u.frequently_iff_eventually.mp (Filter.not_eventually.mp H)).mono fun _ hn hi ↦ (hn hi).elim

lemma eventually_unit (p q : U × U) (h : dsq p q = 1) :
    ∀ᶠ i in u, dsq (pointRep u p i) (pointRep u q i) = 1 := by
  apply Germ.coe_eq.mp
  let π := Germ.coeRingHom (R := R) (u:Filter ι)
  change π ((rep u p.1 - rep u q.1)^2 + (rep u p.2 - rep u q.2)^2) = π 1
  simpa only [dsq,map_add,map_pow,map_sub,map_one,show ∀ x, π (rep u x) = x from ofFun_rep u] using h

lemma eventually_test (p : Cartesian.P U) (x : U × U) :
    ∀ᶠ i in u, eval ![(pointRep u x i).1,(pointRep u x i).2] (slice u p i) = 0 ↔
      eval ![x.1,x.2] p = 0 := by
  let g := fun (j : Fin 2) (i : ι) ↦ ![(pointRep u x i).1,(pointRep u x i).2] j
  have h := eval_zero_iff u p g
  have hg : (fun j ↦ Germ.ofFun (l := (u:Filter ι)) (g j)) = ![x.1,x.2] := by
    funext j; fin_cases j <;> exact ofFun_rep u _
  rw [hg] at h
  by_cases hx : eval ![x.1,x.2] p = 0
  · exact (h.mp hx).mono fun _ hi ↦ iff_of_true hi hx
  · exact (u.frequently_iff_eventually.mp (Filter.not_eventually.mp (mt h.mpr hx))).mono
      fun _ hi ↦ iff_of_false hi hx

variable {s : E → Fin 3 → V}

/-- The tested vertices, all three unit incidences, and both injectivities are transferred
*simultaneously*. This works with no cardinal bound on the degree or number of stars as long
as the drawing supplied here is ordinary finite. -/
theorem drawing_slices [Finite V] [Finite E] (D : Drawing U V E s)
    (p : Cartesian.P U) (hp : p ≠ 0) :
    ∀ᶠ i in u, ∃ d : Drawing R V E s, (∀ v, d.site v = pointRep u (D.site v) i) ∧
      (∀ e, d.center e = pointRep u (D.center e) i) ∧ slice u p i ≠ 0 ∧
      (slice u p i).totalDegree ≤ p.totalDegree ∧ ∀ v,
        eval ![(d.site v).1,(d.site v).2] (slice u p i) = 0 ↔ eval ![(D.site v).1,(D.site v).2] p = 0 := by
  have hu := eventually_all.mpr (fun e ↦ eventually_all.mpr
    (fun j ↦ eventually_unit u _ _ (D.unit e j)))
  have ht := eventually_all.mpr (fun v ↦ eventually_test u p (D.site v))
  filter_upwards [eventually_point_injective u _ D.injSite,eventually_point_injective u _ D.injCenter,
    hu,ht,eventually_ne_zero u hp] with i hs hc he htest hn
  exact ⟨⟨_,_,hs,hc,D.diffSlots,he⟩,fun _ ↦ rfl,fun _ ↦ rfl,hn,degree_slice_le ..,htest⟩

/-- Ordinary one-role support bound in an interface that is independent of any enumeration
of finsets in the application. -/
def OneRole (R : Type*) [CommRing R] (D n m : ℕ) : Prop :=
  ∀ (r : ℕ) (slots : Fin r → Fin 3 → Fin n) (a : Drawing R (Fin n) (Fin r) slots)
    (p : Cartesian.P R), p ≠ 0 → p.totalDegree ≤ D →
    (∀ e, let b := a.site (slots e 0); eval ![b.1,b.2] p = 0) → r ≤ m

theorem oneRole_germ {D n m : ℕ} (h : OneRole R D n m) : OneRole U D n m := by
  intro r s a p hp hd hall
  obtain ⟨i,d,_,_,hi,hd',hdf⟩ := (drawing_slices u a p hp).exists
  exact h r s d _ hi (hd'.trans hd) (fun e ↦ (hdf (s e 0)).mpr (hall e))

section Split
open Erdos104.Gaussian
open scoped Erdos104.Gaussian
variable [LinearOrder R] [IsStrictOrderedRing R]

set_option maxHeartbeats 600000 in
/-- The uniform *real* plane bound applies to a single finite real-germ drawing with an
arbitrary complex polynomial obstruction in the two split coordinates. -/
theorem card_le_of_split_support {D n m r : ℕ} (h : OneRole R D n m)
    (s : Fin r → Fin 3 → Fin n) (a : Drawing U (Fin n) (Fin r) s)
    (p : Cartesian.P (G U)) (hp : p ≠ 0) (hd : p.totalDegree ≤ D)
    (hall : ∀ e, let b := a.site (s e 0); let z : G U := ⟨b.1,b.2⟩; eval ![z,bar U z] p = 0) :
    r ≤ m := by
  obtain ⟨q,hq,hqd,H⟩ := Cartesian.exists_real_support (R := U) p hp
  have hh : OneRole U D n m := oneRole_germ u h
  apply hh r s a q hq (hqd.trans hd)
  intro e
  let b := a.site (s e 0)
  let z : G U := ⟨b.1,b.2⟩
  exact H z (hall e)

end Split
end Erdos104.StarSupport
