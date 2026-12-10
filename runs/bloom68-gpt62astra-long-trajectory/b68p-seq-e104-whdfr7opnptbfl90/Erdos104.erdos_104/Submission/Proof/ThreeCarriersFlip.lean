import Submission.Proof.ChordDivisorGenuine
import Submission.Proof.CarrierLift

/-! # Center conjugates in the two-clock closure
The two isotropic coordinates are independent field entries in this module;
no automorphism is required to respect a real structure. -/
namespace Audit104.ThreeCarriers
noncomputable section
open IntermediateField ChordDivisor CarrierLift RectangleIncidence
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Rational decoder for three different marks in isotropic coordinates. -/
def decode (a b c A B C : L) := a+((a-b)/(A-B)-(a-c)/(A-C))/(b-c)

private theorem pair_ratio {a b A B h l : L} (ne : A ≠ B) (qa : (a-h)*(A-l)=1) (qb : (b-h)*(B-l)=1) :
    (a-b)/(A-B) = -(h-a)*(h-b) := by
  apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
  linear_combination (h-a)*qb - (h-b)*qa

theorem decode_eq {a b c A B C h l : L} (ab : A ≠ B) (ac : A ≠ C) (bc : b ≠ c)
    (qa : (a-h)*(A-l)=1) (qb : (b-h)*(B-l)=1) (qc : (c-h)*(C-l)=1) : decode a b c A B C = h := by
  rw [decode,pair_ratio ab qa qb,pair_ratio ac qa qc]; field_simp; ring

/-- A genuine independent frame, with the center-rank condition stated only as
noncontainment in each unary field. `back` in the real readings proves it. -/
structure Frame (k : Type*) [Field k] [Algebra k L] (u s r : Fin 3 → L) (h l : L) : Prop where
  trio : Trio k u
  pureS : ∀ i, s i ∈ Pure k (u i)
  pureR : ∀ i, r i ∈ Pure k (u i)
  transS : ∀ i, Transcendental k (s i)
  transR : ∀ i, Transcendental k (r i)
  distinctS : Function.Injective s
  distinctR : Function.Injective r
  unit : ∀ i, (s i-h)*(r i-l)=1
  rank : ∀ i, ¬ (h ∈ Pure k (u i) ∧ l ∈ Pure k (u i))

def Shared (k : Type*) [Field k] [Algebra k L] (s r : Fin 3 → L) (i j : Fin 3) :=
  ∃ a b : k, OnUnit (s i) (r i) a b ∧ OnUnit (s j) (r j) a b

variable {u s r : Fin 3 → L} {h l : L}

private theorem Shared.symm {i j : Fin 3} (H : Shared k s r i j) : Shared k s r j i := by
  obtain ⟨a,b,ha,hb⟩ := H; exact ⟨a,b,hb,ha⟩

/-- If two pairs share constant unit graphs they share the *same* one. The
center decoded from the three pins would then have rank zero. -/
theorem Frame.not_two (F : Frame k u s r h l) {i j t : Fin 3} (d : Distinct i j t)
    (A : Shared k s r i j) (B : Shared k s r i t) : False := by
  obtain ⟨a,b,ai,aj⟩ := A; obtain ⟨c,e,ci,ct⟩ := B
  obtain ⟨rfl,rfl⟩ := center_unique (F.transS i) ai ci
  have eq₁ {v w : L} := decode_eq (h := v) (l := w) (a := s i) (F.distinctR.ne d.1) (F.distinctR.ne d.2.1) (F.distinctS.ne d.2.2)
  have eq₂ {v w : L} := decode_eq (h := v) (l := w) (a := r i) (F.distinctS.ne d.1) (F.distinctS.ne d.2.1) (F.distinctR.ne d.2.2)
  have ha : h=algebraMap k L a := (eq₁ (F.unit i) (F.unit j) (F.unit t)).symm.trans (eq₁ ai aj ct)
  have swap {x y : L} (H : x*y=1) : y*x=1 := (mul_comm ..).trans H
  have hb : l=algebraMap k L b := (eq₂ (swap (F.unit i)) (swap (F.unit j)) (swap (F.unit t))).symm.trans
    (eq₂ (swap ai) (swap aj) (swap ct))
  exact F.rank i ⟨ha ▸ (Pure k (u i)).algebraMap_mem a,hb ▸ (Pure k (u i)).algebraMap_mem b⟩

/-- Relabel just the two flipping pairs, not the scalar rectangle or its lists. -/
theorem Frame.pivot (F : Frame k u s r h l) : ∃ i j t, Distinct i j t ∧ ¬Shared k s r i j ∧ ¬Shared k s r i t := by
  by_cases a : Shared k s r 0 1
  · exact ⟨2,0,1,by unfold Distinct; decide,fun e ↦ F.not_two (i := 0) (j := 1) (t := 2) (by unfold Distinct; decide) a e.symm,
      fun e ↦ F.not_two (i := 1) (j := 0) (t := 2) (by unfold Distinct; decide) a.symm e.symm⟩
  · by_cases b : Shared k s r 0 2
    · exact ⟨1,0,2,by unfold Distinct; decide,fun e ↦ a e.symm,fun e ↦ F.not_two (i := 2) (j := 0) (t := 1) (by unfold Distinct; decide) b.symm e.symm⟩
    · exact ⟨0,1,2,by unfold Distinct; decide,a,b⟩

private theorem root_of_center {a A b B h l I : L} (ii : I^2=-1) (ab : a ≠ b) (AB : A ≠ B)
    (qa : (a-h)*(A-l)=1) (qb : (b-h)*(B-l)=1) :
    (I*((2*h-a-b)/(a-b)))^2 = (4-(a-b)*(A-B))/((a-b)*(A-B)) := by
  have e := (div_eq_iff (sub_ne_zero.mpr AB)).mp (pair_ratio AB qa qb)
  rw [mul_pow,ii,div_pow]
  field_simp [sub_ne_zero.mpr ab,sub_ne_zero.mpr AB]
  linear_combination -4*e

structure Flip (k : Type*) [Field k] [Algebra k L] (u s r : Fin 3 → L) (h l : L) (i j t : Fin 3) where
  e : L ≃ₐ[k] L
  fixI : ∀ v ∈ Pure k (u i), e v = v
  fixJ : ∀ v ∈ Pure k (u j), e v = v
  keep : ∀ v, e v ∈ Pure k (u t) ↔ v ∈ Pure k (u t)
  moveS : e h = s i+s j-h
  moveR : e l = r i+r j-l

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed L]
set_option maxHeartbeats 1000000 in
/-- Nonmembership in the *actual* compositum gives a moving automorphism of
the pair closure; the second coordinate flips with the first. -/
theorem Frame.flip (F : Frame k u s r h l) (st : AllStable k u) {i j t : Fin 3} (d : Distinct i j t)
    (n : ¬ Shared k s r i j) : Nonempty (Flip k u s r h l i j t) := by
  let A := Pure k (u i); let B := Pure k (u j); let H := A ⊔ B
  let a : A := ⟨_,F.pureS i⟩; let b : B := ⟨_,F.pureS j⟩
  let a' : A := ⟨_,F.pureR i⟩; let b' : B := ⟨_,F.pureR j⟩
  have hA : A ≤ H := le_sup_left; have hB : B ≤ H := le_sup_right
  have ns : ¬ IsSquare (chord a a' b b') := by
    intro sq
    obtain ⟨c,e,ha,hb⟩ := (closures_iff ((F.trio.independent j i d.1.symm).of_tower_top k) (F.trio.independent i j d.1)
      (fun H ↦ F.transS i (H.algHom A.val)) (fun H ↦ F.transR i (H.algHom A.val))
      (fun H ↦ F.transS j (H.algHom B.val)) (fun H ↦ F.transR j (H.algHom B.val))).mp sq
    exact n ⟨c,e,congrArg Subtype.val ha,congrArg Subtype.val hb⟩
  have nh : h ∉ H := by
    intro hm; apply ns
    obtain ⟨I,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:k) (n := 2) (by decide)
    let w : H := algebraMap k H I * ((2*(⟨h,hm⟩ : H)-⟨s i,hA a.2⟩-⟨s j,hB b.2⟩)/(⟨s i,hA a.2⟩-⟨s j,hB b.2⟩))
    refine ⟨w,Subtype.ext ?_⟩
    have ii : (algebraMap k L I)^2=-1 := by rw [← map_pow,hi,map_neg,map_one]
    exact (root_of_center ii (F.distinctS.ne d.1) (F.distinctR.ne d.1) (F.unit i) (F.unit j)).symm.trans (pow_two _)
  have le : adjoin k {u i,u j} ≤ H := adjoin_le_iff.mpr (Set.insert_subset (hA (pureClock k _).2) (Set.singleton_subset_iff.mpr (hB (pureClock k _).2)))
  have : Algebra.IsAlgebraic H L := ⟨fun v ↦ IsAlgebraic.tower_top_of_subalgebra_le
    (show (adjoin k {u i,u j}).toSubalgebra ≤ H.toSubalgebra from le) ((F.trio.pair i j d.1).isAlgebraic v)⟩
  have : IsAlgClosure H L := ⟨inferInstance,inferInstance⟩
  have : IsGalois H L := ⟨⟩
  obtain ⟨e,move⟩ : ∃ e : L ≃ₐ[H] L, e h ≠ h := by
    by_contra! all
    obtain ⟨v,hv⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed h).mpr all
    exact nh (hv ▸ v.2)
  have fx (v : L) (hv : v ∈ H) : e v = v := e.commutes ⟨v,hv⟩
  have eq {s r : L} (hs : s ∈ H) (hr : r ∈ H) (q : (s-h)*(r-l)=1) : (s-e h)*(r-e l)=1 := by
    simpa only [map_mul,map_sub,map_one,fx _ hs,fx _ hr] using congrArg e q
  have alt := centers_from_zero (s := s i-h) (t := s j-h) (r := r i-l) (w := r j-l) (h := e h-h) (l := e l-l)
    (by simpa using F.distinctS.ne d.1) (F.unit i) (F.unit j)
    (by simpa only [sub_sub_sub_cancel_right] using eq (hA a.2) (hA a'.2) (F.unit i))
    (by simpa only [sub_sub_sub_cancel_right] using eq (hB b.2) (hB b'.2) (F.unit j))
  obtain ⟨hs,hr⟩ := alt.resolve_left (fun he ↦ move (sub_eq_zero.mp he.1))
  have keep (f : L ≃ₐ[H] L) {v} (hv : v ∈ Pure k (u t)) : f v ∈ Pure k (u t) := st i j t d f ▸ ⟨v,hv,rfl⟩
  exact ⟨⟨e.restrictScalars k,fun v hv ↦ fx v (hA hv),fun v hv ↦ fx v (hB hv),fun v ↦ ⟨fun he ↦ by simpa using keep e.symm he,keep e⟩,
    by change e h=_; linear_combination hs,by change e l=_; linear_combination hr⟩⟩
end
end Audit104.ThreeCarriers
