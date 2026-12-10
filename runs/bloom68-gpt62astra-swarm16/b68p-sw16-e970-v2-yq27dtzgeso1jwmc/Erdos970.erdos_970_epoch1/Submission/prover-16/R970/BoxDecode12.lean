import Submission.R970.BoxComplete12

/-! # A product-to-box decoder, with no multiplicity or phase dependence -/
namespace MarkedBox12
open Finset Real Forced12 PhysicalRosser Erdos970.Rosser
open scoped Classical
noncomputable section
namespace Config
variable (C : Config)

/-- Decode using the full prime factorization. Dropping the terminal FIRST is important. -/
def owner (d : ℕ) := C.reader d.primeFactorsList.dropLast

theorem Seed.factors {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) {P} (hP : P∈C.terms (C.reader v)) :
    ((C.reader v).parent P u).primeFactorsList = (C.reader v).lower u++[P] := by
  have ho := h.order_full C hu hP
  exact (Nat.primeFactorsList_unique ((C.reader v).prod_word P u) (h.full_primes C hu hP)).symm.eq_of_pairwise'
    (Nat.primeFactorsList_sorted _).pairwise (ho.imp (fun hp => hp.le))

theorem Seed.squarefree {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) {P} (hP : P∈C.terms (C.reader v)) :
    Squarefree ((C.reader v).parent P u) := by
  apply (Nat.squarefree_iff_nodup_primeFactorsList _).mpr
  · rw [h.factors C hu hP]; exact (h.order_full C hu hP).nodup
  · rw [← Tag.prod_word]; exact (List.prod_pos fun p hp => (h.full_primes C hu hP p hp).pos).ne'

theorem Seed.owner_eq {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) {P} (hP : P∈C.terms (C.reader v)) :
    C.owner ((C.reader v).parent P u) = C.reader v := by
  rw [owner,h.factors C hu hP,List.dropLast_concat]; exact tag_replay h.mark ((mem_grid C.hη).mp hu).2

lemma mem_parents {d T} : d∈C.parents T ↔ ∃P∈C.terms T, ∃u∈grid C.η T.axes, T.parent P u=d := by
  constructor
  · rintro hm; obtain ⟨⟨P,u⟩,hl,rfl⟩ := mem_image.mp hm; exact ⟨P,(mem_product.mp hl).1,u,(mem_product.mp hl).2,rfl⟩
  · rintro ⟨P,hP,u,hu,rfl⟩; exact mem_image.mpr ⟨(P,u),mem_product.mpr ⟨hP,hu⟩,rfl⟩

/-- No collisions between DISTINCT tags, including tags originating from source prefixes
of different lengths. No primorial, smooth-factor, or partial-factor uniqueness assumptions. -/
theorem apart {S : Finset (List ℕ)} (hS : ∀v∈S, C.Seed v) {T U : Tag} (hT : T∈C.tags S) (hU : U∈C.tags S)
    (hne : T≠U) : Disjoint (C.parents T) (C.parents U) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hT; obtain ⟨w,hw,rfl⟩ := mem_image.mp hU
  apply disjoint_left.mpr; intro d hd he
  obtain ⟨P,hP,u,hu,h₁⟩ := (C.mem_parents).mp hd
  obtain ⟨Q,hQ,z,hz,h₂⟩ := (C.mem_parents).mp he
  have h1 := (hS v hv).owner_eq C hu hP; have h2 := (hS w hw).owner_eq C hz hQ
  rw [h₁] at h1; rw [h₂] at h2; exact hne (h1.symm.trans h2)

/-- AND no multiplicity within a tag; returns both terminal and all ordered small coordinates. -/
theorem leaf_injective {S : Finset (List ℕ)} (hS : ∀v∈S, C.Seed v) {T : Tag} (hT : T∈C.tags S) :
    Set.InjOn (fun l : ℕ × List ℕ => T.parent l.1 l.2) ↑(C.terms T ×ˢ grid C.η T.axes) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hT
  intro ⟨P,u⟩ hl ⟨Q,z⟩ hk he
  obtain ⟨hP,hu⟩ := mem_product.mp hl; obtain ⟨hQ,hz⟩ := mem_product.mp hk
  have key := ((hS _ hv).factors C hu hP).symm.trans ((congrArg Nat.primeFactorsList he).trans ((hS _ hv).factors C hz hQ))
  obtain ⟨he',hPQ⟩ := (show (C.reader v).lower u=(C.reader v).lower z ∧ P=Q by simpa using key)
  exact Prod.ext hPQ (List.append_cancel_right (List.append_cancel_left he'))

/-- No count conversion is needed: exact sum over the literal distinct parent integers. -/
theorem sum_family {S : Finset (List ℕ)} (hS : ∀v∈S, C.Seed v) (f : ℕ → ℝ) :
    (∑ d ∈ C.family S, f d) = ∑ T ∈ C.tags S, ∑ P ∈ C.terms T, ∑ u ∈ grid C.η T.axes, f (T.parent P u) := by
  rw [family,sum_biUnion (fun _ hT _ hU hne => C.apart hS hT hU hne)]
  apply sum_congr rfl; intro T hT; rw [parents,sum_image (C.leaf_injective hS hT),sum_product]

end Config
end
end MarkedBox12
