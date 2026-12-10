import Submission.ComplexModel
import Submission.AnnularRoster

/-! Rational-score tiles over arbitrary characteristic-zero fields. A single complex
model preserves *all* finite comparisons, rational identities, and equality classes
of the control labels, even when there is no embedding of the whole ambient field. -/
namespace Erdos104.FieldRoster
open Finset Polynomial AnnularPhase
noncomputable section

structure Record (F : Type*) [Field F] where
  P : F[X]
  Q : F[X]
  Q_ne : Q ≠ 0

namespace Record
variable {F K : Type*} [Field F] [Field K]
def atPt (s : Record F) (x : F) := s.P.eval x / s.Q.eval x
def num (s t : Record F) := s.P*t.Q - t.P*s.Q
def bounded (s : Record F) (d : ℕ) := s.P.natDegree ≤ d ∧ s.Q.natDegree ≤ d

def map (s : Record F) (φ : F →+* K) : Record K :=
  ⟨s.P.map φ,s.Q.map φ,fun h => s.Q_ne ((Polynomial.map_eq_zero_iff φ.injective).mp h)⟩

theorem map_atPt (s : Record F) (φ : F →+* K) (x : F) : (s.map φ).atPt (φ x) = φ (s.atPt x) := by
  simp [atPt,map]
theorem map_num (s t : Record F) (φ : F →+* K) : (s.map φ).num (t.map φ) = (s.num t).map φ := by
  simp [num,map]
@[simp] theorem bounded_map (s : Record F) (φ : F →+* K) (d : ℕ) : (s.map φ).bounded d ↔ s.bounded d := by
  simp [bounded,map,Polynomial.natDegree_map]

open Classical in
def scalars (s : Record F) := s.P.coeffs ∪ s.Q.coeffs

private lemma descends (s : Record F) (K₀ : Subfield F) (h : (s.scalars : Set F) ⊆ K₀) :
    ∃ t : Record K₀, t.map K₀.subtype = s := by
  classical
  have hp : (s.P.coeffs : Set F) ⊆ K₀.toSubring := fun x hx => h (mem_union_left _ hx)
  have hq : (s.Q.coeffs : Set F) ⊆ K₀.toSubring := fun x hx => h (mem_union_right _ hx)
  let P : K₀[X] := s.P.toSubring _ hp
  let Q : K₀[X] := s.Q.toSubring _ hq
  have hP : P.map K₀.subtype = s.P := s.P.map_toSubring _ hp
  have hQ : Q.map K₀.subtype = s.Q := s.Q.map_toSubring _ hq
  have hQ' : Q ≠ 0 := fun h => s.Q_ne (by simpa only [h,Polynomial.map_zero] using hQ.symm)
  refine ⟨⟨P,Q,hQ'⟩,?_⟩
  cases s
  simp only [map,Record.mk.injEq]
  exact ⟨hP,hQ⟩
end Record

private def toScore (f : Record ℂ) : Score := ⟨f.P,f.Q,f.Q_ne⟩

/-- Complex specialization of a finite rational table. It preserves *and reflects*
control-label equalities, identities of rational functions, and the equality at every
listed control level. Both numerators and denominators keep their degrees. -/
theorem specialize {I C F : Type*} [Field F] [CharZero F] [Fintype I] [Fintype C]
    (f : I → Record F) (x : C → F) : ∃ (g : I → Score) (y : C → ℂ),
    (∀ c c', y c = y c' ↔ x c = x c') ∧
    (∀ i j, (g i).N (g j) = 0 ↔ (f i).num (f j) = 0) ∧
    (∀ i j c, (g i).eval (y c) = (g j).eval (y c) ↔ (f i).atPt (x c) = (f j).atPt (x c)) ∧
    ∀ i d, (g i).complexity d ↔ (f i).bounded d := by
  classical
  let S := univ.image x ∪ univ.biUnion (fun i => (f i).scalars)
  obtain ⟨K,hK,φ⟩ := ComplexModel.finite_embed S
  obtain ⟨φ⟩ := φ
  let xc : C → K := fun c => ⟨x c,hK (mem_union_left _ (mem_image_of_mem _ (mem_univ c)))⟩
  have hco (i : I) : ((f i).scalars : Set F) ⊆ K := fun a ha => hK (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,ha⟩))
  choose f' hf' using fun i => (f i).descends K (hco i)
  refine ⟨fun i => toScore ((f' i).map φ),fun c => φ (xc c),?_,?_,?_,?_⟩
  · intro c c'; exact φ.injective.eq_iff.trans Subtype.ext_iff
  · intro i j
    change ((f' i).map φ).num ((f' j).map φ)=0 ↔ _
    rw [←hf' i,←hf' j,Record.map_num,Record.map_num]
    simp only [Polynomial.map_eq_zero_iff φ.injective,Polynomial.map_eq_zero_iff K.subtype_injective]
  · intro i j c
    change ((f' i).map φ).atPt (φ (xc c)) = ((f' j).map φ).atPt (φ (xc c)) ↔ _
    change _ ↔ (f i).atPt (K.subtype (xc c)) = (f j).atPt (K.subtype (xc c))
    rw [←hf' i,←hf' j,Record.map_atPt,Record.map_atPt,Record.map_atPt,Record.map_atPt]
    exact φ.injective.eq_iff.trans K.subtype_injective.eq_iff.symm
  · intro i d
    change ((f' i).map φ).bounded d ↔ _
    rw [←hf' i]; simp

private lemma joint {A C E : Type*} [DecidableEq A] [DecidableEq C] [Fintype C]
    (X : Finset E) (a : E → A) (c : E → C) (y : C → ℂ) (i : A) (z : ℂ) {μ t : ℕ}
    (am : ∀ j, (X.filter fun e => a e=i ∧ c e=j).card ≤ μ)
    (dup : (univ.filter fun j => y j=z).card ≤ t) : (X.filter fun e => a e=i ∧ y (c e)=z).card ≤ μ*t := by
  classical
  refine (card_le_mul_card_image_of_maps_to (f:=c) (t:=univ.filter fun j=> y j=z)
    (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.2⟩) μ (fun j _ => ?_)).trans
    (Nat.mul_le_mul_left μ dup)
  exact (card_le_card (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,
    (mem_filter.mp (mem_filter.mp he).1).2.1,(mem_filter.mp he).2⟩)).trans (am j)

open AnnularTiles in
/-- Original-label repeated tiles for scores and controls over **any** characteristic-zero
field. Control values need not be injective: at most `t` original labels share a value.
The returned common roster consists of original `C` labels rather than complex values. -/
theorem field_tiles {F A B C E : Type*} [Field F] [CharZero F] [DecidableEq F]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
    {d s q μ t J k n : ℕ} (geom : Provides d s) (hk : 0 < k) (X : Finset E)
    (a : E → A) (b : E → B) (c : E → C) (x : C → F) (f : A → Record F) (g : B → Record F)
    (df : ∀ i, (f i).bounded d) (dg : ∀ i, (g i).bounded d)
    (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n) (hc : Fintype.card C ≤ n)
    (am : ∀ i j, (X.filter fun e => a e=i ∧ c e=j).card ≤ μ) (bm : ∀ i j, (X.filter fun e => b e=i ∧ c e=j).card ≤ μ)
    (dup : ∀ z, (univ.filter fun i => x i=z).card ≤ t)
    (hits : ∀ e∈X, (f (a e)).num (g (b e)) ≠ 0 ∧ (f (a e)).atPt (x (c e))=(g (b e)).atPt (x (c e)))
    (mass : n^2 ≤ q*X.card)
    (size : let L := level_bound d s q (μ*t); (threshold L J+2*q*(μ*t)*s*grain L)*k ≤ n) :
    let L := level_bound d s q (μ*t)
    ∃ roster : Finset C, roster.card ≤ t*(s*grain L*k) ∧ ∃ T : Finset (Finset E), T.card=J ∧
      (∀ V∈T, V ⊆ X ∧ V.image c ⊆ roster ∧ k^2 ≤ V.card ∧ (V.image a).card ≤ width L*k ∧ (V.image b).card ≤ width L*k) ∧
      ∀ V∈T, ∀ V'∈T, V ≠ V' → Disjoint (V.image a) (V'.image a) ∧ Disjoint (V.image b) (V'.image b) := by
  classical
  obtain ⟨sg,y,xy,idn,ev,deg⟩ := specialize (Sum.elim f g) x
  have hy (z : ℂ) : (univ.filter fun i => y i=z).card ≤ t := by
    by_cases h : ∃ i, y i=z
    · obtain ⟨i,rfl⟩ := h
      simpa only [xy] using dup (x i)
    · simp only [not_exists] at h
      simp [h]
  obtain ⟨Z,_,hZ,T,hJ,good,dis⟩ := rational_tiles geom hk X a b (y ∘ c) (univ.image y)
    (sg ∘ Sum.inl) (sg ∘ Sum.inr) (fun i => (deg (.inl i) d).mpr (df i)) (fun i => (deg (.inr i) d).mpr (dg i))
    ha hb (card_image_le.trans hc) (fun i z => joint X a c y i z (am i) (hy z)) (fun i z => joint X b c y i z (bm i) (hy z))
    (fun e _ => mem_image_of_mem _ (mem_univ _))
    (fun e he => ⟨(idn (.inl (a e)) (.inr (b e))).not.mpr (hits _ he).1,
      (ev (.inl (a e)) (.inr (b e)) (c e)).mpr (hits _ he).2⟩) mass size
  let R := univ.filter fun i => y i∈Z
  have hr : R.card ≤ t*Z.card := by
    have H := sum_le_sum (s:=Z) (fun i _ => hy i)
    rw [sum_card_fiberwise_eq_card_filter] at H
    simpa [R,mul_comm] using H
  refine ⟨R,hr.trans (Nat.mul_le_mul_left _ hZ),T,hJ,?_,dis⟩
  intro V hV
  obtain ⟨sub,img,rest⟩ := good V hV
  refine ⟨sub,?_,rest⟩
  intro i hi; obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,img (mem_image_of_mem _ he)⟩

end
end Erdos104.FieldRoster
