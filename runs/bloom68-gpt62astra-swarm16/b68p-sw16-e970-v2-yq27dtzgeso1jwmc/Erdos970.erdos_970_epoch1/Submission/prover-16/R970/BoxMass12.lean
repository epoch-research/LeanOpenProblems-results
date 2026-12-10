import Submission.R970.BoxDecode12

/-! # Exact factorization and source-to-family reciprocal mass
The argument only charges the original vertices, each at ALL terminals in its
box. It does not require one distinct tag per source prefix. -/
namespace MarkedBox12
open Finset Real Forced12 PhysicalRosser
open scoped Classical
noncomputable section

def harmonic (D : Finset ℕ) : ℝ := ∑ d ∈ D, 1/(d:ℝ)
lemma harmonic_mono {D E : Finset ℕ} (h : D ⊆ E) : harmonic D ≤ harmonic E :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

/-- Sum on the FULL small grid is a literal product of whole-cell harmonic sums. -/
theorem harmonic_grid (η : ℝ) (j : List ℕ) : (∑ u∈grid η j, 1/(u.prod:ℝ)) =
    (j.map (fun k => harmonic (cell η k))).prod := by
  induction j with
  | nil => simp [grid]
  | cons k js ih =>
    simp only [grid,LowerFlow12.sum_consUnion,List.prod_cons,Nat.cast_mul,one_div,mul_inv_rev,← sum_mul,List.map_cons]
    simpa only [harmonic,← mul_sum,← sum_mul,one_div,mul_comm] using congrArg (· * harmonic (cell η k)) ih

namespace Config
variable (C : Config)

theorem harmonic_box {S : Finset (List ℕ)} (hS : ∀v∈S, C.Seed v) {T : Tag} (hT : T∈C.tags S) :
    harmonic (C.parents T) = (1/(T.m:ℝ))*harmonic (C.terms T)*(T.axes.map (fun k => harmonic (cell C.η k))).prod := by
  rw [← harmonic_grid,harmonic,parents,sum_image (C.leaf_injective hS hT),sum_product]
  simp only [Tag.parent,Nat.cast_mul,one_div,mul_inv_rev,harmonic,← sum_mul,← mul_sum]; ring

/-- The products made from each original word, before filling out its small coordinates. -/
def fibres (v : List ℕ) := (C.terms (C.reader v)).image (fun P => v.prod*P)

lemma Seed.fibre_mem {v} (h : C.Seed v) {P : ℕ} (hp : P∈C.terms (C.reader v)) : v.prod*P∈C.parents (C.reader v) := by
  apply (C.mem_parents).mpr; refine ⟨P,hp,C.own v,h.own_mem C,?_⟩
  rw [← Tag.prod_word,C.rebuild,List.prod_append,List.prod_singleton]

lemma Seed.fibre_factors {v} (h : C.Seed v) {P : ℕ} (hp : P∈C.terms (C.reader v)) : (v.prod*P).primeFactorsList=v++[P] := by
  have hf := h.factors C (h.own_mem C) hp
  rwa [← Tag.prod_word,C.rebuild,List.prod_append,List.prod_singleton] at hf

lemma fibre_apart {v w} (hv : C.Seed v) (hw : C.Seed w) (hne : v≠w) : Disjoint (C.fibres v) (C.fibres w) := by
  apply disjoint_left.mpr; intro d hd he
  obtain ⟨P,hP,h1⟩ := mem_image.mp hd; obtain ⟨Q,hQ,h2⟩ := mem_image.mp he
  have hf := ((hv.fibre_factors C hP).symm.trans ((congrArg Nat.primeFactorsList (h1.trans h2.symm)).trans (hw.fibre_factors C hQ)))
  exact hne (by simpa only [List.dropLast_concat] using congrArg List.dropLast hf)

lemma fibre_mass {v} (h : C.Seed v) : harmonic (C.fibres v) = (1/(v.prod:ℝ))*harmonic (C.terms (C.reader v)) := by
  rw [harmonic,fibres,sum_image]
  · simp only [Nat.cast_mul,one_div,mul_inv_rev,←sum_mul,harmonic]; ring
  · intro P _ Q _ h'
    exact Nat.eq_of_mul_eq_mul_left (List.prod_pos fun p hp => (h.prime p hp).pos) h'

lemma source_sum {S : Finset (List ℕ)} (hS : ∀v∈S, C.Seed v) : harmonic (S.image List.prod) = ∑ v∈S, 1/(v.prod:ℝ) := by
  rw [harmonic,sum_image]; intro v hv w hw he
  exact ((Nat.primeFactorsList_unique he (hS v hv).prime).trans (Nat.primeFactorsList_unique rfl (hS w hw).prime).symm).eq_of_pairwise'
    ((hS v hv).sorted.imp (fun h => h.le)) ((hS w hw).sorted.imp (fun h => h.le))

/-- Distinct old prefixes are charged once, even if ANY number of them filled the same box. -/
theorem weighted_transfer {S : Finset (List ℕ)} (hS : ∀v∈S, C.Seed v) :
    (∑ v ∈ S, (1/(v.prod:ℝ))*harmonic (C.terms (C.reader v))) ≤ harmonic (C.family S) := by
  have hsub : S.biUnion C.fibres ⊆ C.family S := by
    intro d hd; obtain ⟨v,hv,h⟩ := mem_biUnion.mp hd; obtain ⟨P,hP,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨C.reader v,mem_image_of_mem _ hv,(hS v hv).fibre_mem C hP⟩
  have hh := harmonic_mono hsub
  unfold harmonic at hh; rw [sum_biUnion (fun v hv w hw hne => C.fibre_apart (hS v hv) (hS w hw) hne)] at hh
  exact (le_of_eq (sum_congr rfl fun v hv => ((C.fibre_mass (hS v hv)).symm))).trans hh

/-- If the marked prefix-product mass is `M` and each terminal interval has harmonic
mass `β`, the family mass is at least `M*β` with coefficient ONE, independent of `s`.
The hypothesis concerns full intervals; no PNT in a shrinking terminal mesh cell. -/
theorem transfer {S : Finset (List ℕ)} (hS : ∀v∈S, C.Seed v) {M β : ℝ} (hM : M ≤ harmonic (S.image List.prod))
    (hβ : 0≤β) (hterm : ∀ T∈C.tags S, β ≤ harmonic (C.terms T)) : M*β ≤ harmonic (C.family S) := by
  calc M*β ≤ harmonic (S.image List.prod)*β := mul_le_mul_of_nonneg_right hM hβ
       _ = ∑ v∈S, (1/(v.prod:ℝ))*β := by rw [C.source_sum hS,sum_mul]
       _ ≤ _ := (sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (hterm _ (mem_image_of_mem C.reader hv)) (by positivity))).trans (C.weighted_transfer hS)

/-- Integrating a finset of DISTINCT input products rather than supplying word-indexed
weights: `primeFactorsList` canonically recovers the complete input prefix. -/
theorem transfer_products (I : Finset ℕ) (hpos : ∀ d∈I, 0<d) (hS : ∀ d∈I, C.Seed d.primeFactorsList)
    {M β : ℝ} (hM : M≤harmonic I) (hβ : 0≤β)
    (hterm : ∀ T∈C.tags (I.image Nat.primeFactorsList), β≤harmonic (C.terms T)) :
    M*β ≤ harmonic (C.family (I.image Nat.primeFactorsList)) := by
  let S := I.image Nat.primeFactorsList
  have hs : ∀v∈S, C.Seed v := by intro v hv; obtain ⟨d,hd,rfl⟩ := mem_image.mp hv; exact hS _ hd
  apply C.transfer hs _ hβ hterm
  apply hM.trans (harmonic_mono _)
  intro d hd; exact mem_image.mpr ⟨d.primeFactorsList,mem_image_of_mem _ hd,Nat.prod_primeFactorsList (hpos _ hd).ne'⟩

end Config
end
end MarkedBox12
