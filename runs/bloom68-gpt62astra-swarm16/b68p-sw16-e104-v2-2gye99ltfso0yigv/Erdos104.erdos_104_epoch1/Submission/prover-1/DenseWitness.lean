import Submission.AsymptoticBridge
import Submission.MobileTrim
import Submission.GenericRotation
import Submission.MobileGerm

/-! # Euclidean input to a dense, mobile finite circle diagram

This module is independent of both target declarations. Its `Limit` unfolds
to the limit in `Submission.Spec`; its `count` unfolds to `unitCircleCount`.
-/

open Finset Filter Asymptotics EuclideanGeometry
open scoped EuclideanGeometry Classical

noncomputable section
namespace Erdos104.DenseWitness

open Cartesian

def count (P : Finset ℝ²) : ℕ :=
  Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

def Limit : Prop :=
  (fun n : ℕ => ((sSup {v : ℕ | ∃ P : Finset ℝ², P.card = n ∧ count P = v} : ℕ) : ℝ))
    =o[atTop] (fun n : ℕ => (n : ℝ)^2)

private def centers (P : Finset ℝ²) : Set ℝ² := {t | 3 ≤ (P.filter fun p => dist t p = 1).card}

private def sphereAt (t : ℝ²) : Sphere ℝ² := ⟨t,1⟩

private lemma count_eq (P : Finset ℝ²) : count P = (centers P).ncard := by
  rw [count, ← Set.ncard_image_of_injective (f := sphereAt) (centers P)
    (fun p q h => congrArg Sphere.center h)]
  congr 1
  ext s
  have hs (t : ℝ²) : {p ∈ (P : Set ℝ²) | p ∈ sphereAt t}.ncard =
      (P.filter fun p => dist t p = 1).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp [sphereAt, mem_sphere']
  constructor
  · rintro ⟨hr,h3⟩
    have he : sphereAt s.center = s := Sphere.ext rfl hr.symm
    refine ⟨s.center, ?_, he⟩
    change 3 ≤ (P.filter fun p => dist s.center p = 1).card
    rwa [← hs s.center, he]
  · rintro ⟨t,ht,rfl⟩
    exact ⟨rfl, (hs t).symm ▸ ht⟩

private def twoCenters (p q : ℝ²) : Set ℝ² := {t | dist t p = 1 ∧ dist t q = 1}

private lemma two_finite (p q : ℝ²) (hpq : p ≠ q) : (twoCenters p q).Finite := by
  by_contra h
  obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq h 3
  have ht : T.filter (fun t => dist t p = 1 ∧ dist t q = 1) = T :=
    Finset.filter_eq_self.mpr fun t h => hT h
  have hi := MobileTrim.pairCenters_le T (p,q) hpq
  change (T.filter (fun t => dist t p = 1 ∧ dist t q = 1)).card ≤ 2 at hi
  rw [ht,hc] at hi
  omega

private lemma centers_finite (P : Finset ℝ²) : (centers P).Finite := by
  let U := fun e : ℝ² × ℝ² => twoCenters e.1 e.2
  refine (P.offDiag.finite_toSet.biUnion (t := U) fun e he =>
    two_finite _ _ (Finset.mem_offDiag.mp he).2.2).subset ?_
  intro t ht
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (by
    change 3 ≤ (P.filter fun p => dist t p = 1).card at ht; omega :
    1 < (P.filter fun p => dist t p = 1).card)
  obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
  exact Set.mem_iUnion.mpr ⟨(p,q),Set.mem_iUnion.mpr ⟨(Finset.mem_offDiag.mpr ⟨hp,hq,hpq⟩),hp',hq'⟩⟩

/-- The precise (finite) set of qualifying centers. -/
def centerSet (P : Finset ℝ²) : Finset ℝ² := (centers_finite P).toFinset

@[simp] theorem centerSet_card (P : Finset ℝ²) : (centerSet P).card = count P := by
  rw [count_eq, ← Set.ncard_coe_finset, centerSet, Set.Finite.coe_toFinset]

@[simp] theorem mem_centerSet {P : Finset ℝ²} {t : ℝ²} : t ∈ centerSet P ↔
    3 ≤ (P.filter fun p => dist t p = 1).card := Set.Finite.mem_toFinset _

private theorem count_le (P : Finset ℝ²) : count P ≤ 2 * P.card ^ 2 := by
  let U (e : ℝ² × ℝ²) := (centerSet P).filter fun t => dist t e.1 = 1 ∧ dist t e.2 = 1
  rw [← centerSet_card]
  calc
    _ ≤ (P.offDiag.biUnion U).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (by
        have := mem_centerSet.mp ht; omega : 1 < (P.filter fun p => dist t p = 1).card)
      obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_biUnion.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,hpq⟩,Finset.mem_filter.mpr ⟨ht,hp',hq'⟩⟩
    _ ≤ P.offDiag.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun e he =>
      MobileTrim.pairCenters_le _ _ (Finset.mem_offDiag.mp he).2.2
    _ ≤ _ := by simp [Finset.offDiag_card, sq]; omega

private lemma exists_slots (P : Finset ℝ²) {t : ℝ²} (ht : t ∈ centerSet P) :
    ∃ v : Fin 3 → ℝ², Function.Injective v ∧ ∀ i, v i ∈ P ∧ dist t (v i) = 1 := by
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card_iff.mp (mem_centerSet.mp ht)
  refine ⟨![p,q,r], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hpq,Ne.symm hpr,Ne.symm hqr]
  · intro i
    fin_cases i <;> simp_all

/-- All finite data before homogeneous rank-bin selection, in actual Cartesian coordinates. -/
structure Packet (K : ℕ) (D : Finset ℝ) where
  P : Finset Point
  T : Finset Point
  w : Point → Fin 3 → Point
  dense : P.card ^ 2 ≤ K * T.card
  xsep : Set.InjOn Prod.fst ((P ∪ T : Finset Point) : Set Point)
  ysep : Set.InjOn Prod.snd ((P ∪ T : Finset Point) : Set Point)
  inj : ∀ e ∈ T, Function.Injective (w e)
  sites : ∀ e ∈ T, ∀ i, w e i ∈ P
  bars : ∀ e ∈ T, ∀ i, sqDist e (w e i) = 1
  avoid : ∀ e ∈ T, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → sqDist e p = 1 → sqDist e q = 1 → sqDist p q ∉ D

private lemma image_union_injOn {P Q : Finset ℝ²} {t : ℝ} {f : Point → ℝ}
    (hf : Set.InjOn (fun p => f (rot t p)) ((P ∪ Q : Finset ℝ²) : Set ℝ²)) :
    Set.InjOn f (((P.image (rot t)) ∪ Q.image (rot t) : Finset Point) : Set Point) := by
  rw [← Finset.image_union, Finset.coe_image]
  intro _ ha _ hb he
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  exact congrArg _ (hf ha hb he)

/-- Geometric and metric part of the initial reduction, without an asymptotic premise. -/
theorem packet (P : Finset ℝ²) (D : Finset ℝ) (K : ℕ) (hd : P.card ^ 2 ≤ K * count P)
    (hn : 48 * (K * D.card)^2 ≤ P.card) : ∃ R : Packet (2*K) D, R.P.card = P.card := by
  rw [← centerSet_card] at hd
  obtain ⟨T,hT,hd,havoid⟩ := MobileTrim.trim P (centerSet P) D K hd hn
  obtain ⟨t,hx,hy⟩ := exists_axes (P ∪ T)
  have hi := rot_injective t
  let v (e : ℝ²) := if h : e ∈ T then (exists_slots P (hT h)).choose else (fun _ : Fin 3 => e)
  have hv (e : ℝ²) (he : e ∈ T) : Function.Injective (v e) ∧ ∀ i, v e i ∈ P ∧ dist e (v e i) = 1 := by
    simpa only [v,dif_pos he] using (exists_slots P (hT he)).choose_spec
  let w (e : Point) (i : Fin 3) := rot t (v (Function.invFun (rot t) e) i)
  have hw (e : ℝ²) (i : Fin 3) : w (rot t e) i = rot t (v e i) := by
    simp only [w, Function.leftInverse_invFun hi _]
  have hdist (e p : ℝ²) : sqDist (rot t e) (rot t p) = 1 ↔ dist e p = 1 := by
    rw [sqDist_rot, ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)]; simp
  refine ⟨⟨P.image (rot t),T.image (rot t),w,?_,image_union_injOn hx,image_union_injOn hy,?_,?_,?_,?_⟩,
    Finset.card_image_of_injOn hi.injOn⟩
  · simpa only [Finset.card_image_of_injOn hi.injOn] using hd
  · rintro _ he i j h
    obtain ⟨e,heT,rfl⟩ := Finset.mem_image.mp he
    rw [hw,hw] at h
    exact (hv e heT).1 (hi h)
  · rintro _ he i
    obtain ⟨e,heT,rfl⟩ := Finset.mem_image.mp he
    rw [hw]
    exact Finset.mem_image_of_mem _ ((hv e heT).2 i).1
  · rintro _ he i
    obtain ⟨e,heT,rfl⟩ := Finset.mem_image.mp he
    rw [hw,hdist]
    exact ((hv e heT).2 i).2
  · rintro _ he _ hp _ hq hpq h1 h2
    obtain ⟨e,heT,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨p,hpP,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,hqP,rfl⟩ := Finset.mem_image.mp hq
    rw [sqDist_rot]
    exact havoid e heT p hpP q hqP (fun h => hpq (congrArg _ h)) ((hdist e p).mp h1) ((hdist e q).mp h2)

/-- If the original limit fails, one density works for arbitrary growing sizes
and an arbitrary sequence of finite menus. -/
theorem packets_of_not_limit (h : ¬ Limit) : ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, ∀ D : Finset ℝ,
    ∃ R : Packet K D, N ≤ R.P.card := by
  have hb (n : ℕ) : BddAbove {v : ℕ | ∃ P : Finset ℝ², P.card = n ∧ count P = v} := by
    refine ⟨2*n^2,?_⟩; rintro _ ⟨P,rfl,rfl⟩; exact count_le P
  rw [Limit, config_littleO_iff count hb] at h
  push Not at h
  obtain ⟨k,hk⟩ := h
  have hk' : k ≠ 0 := by rintro rfl; obtain ⟨P,_,hp⟩ := hk 0; simp at hp
  refine ⟨2*k,by omega,?_⟩
  intro N D
  obtain ⟨P,hP,hd⟩ := hk (max N (48*(k*D.card)^2))
  obtain ⟨R,hR⟩ := packet P D k hd.le ((le_max_right ..).trans hP)
  exact ⟨R,hR ▸ (le_max_left ..).trans hP⟩

end Erdos104.DenseWitness
