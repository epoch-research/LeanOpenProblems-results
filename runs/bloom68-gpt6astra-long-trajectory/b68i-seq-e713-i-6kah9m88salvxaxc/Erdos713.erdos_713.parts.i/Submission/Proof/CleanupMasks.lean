import Submission.Proof.CleanupDisjointize
import Submission.Proof.CleanupBlocks
import Submission.Proof.CleanupForest

/-! # Finite actual labeled masks and globally injective product lifting
The mask records available labels on both shores AND the actual positive edge
entries. Thus isolated source labels cannot be conjured from an empty row.
The product graph requests only the mask's ones, never a completed block.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype
namespace Cleanup
universe u v w
noncomputable section
open scoped Classical

/-- Consistent injective labels for every actual support. -/
abbrev SupportLabels {α : Type u} {ι : Type v} (S : ι → Finset α) (K : ℕ) :=
  ∀ i, (S i) ↪ Fin K

/-- Actual finite label data follows from the support-size bound. -/
def supportLabels {α : Type u} {ι : Type v} (S : ι → Finset α) (K : ℕ)
    (hK : ∀ i, (S i).card ≤ K) : SupportLabels S K := fun i =>
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hK i))

def available {α : Type u} {ι : Type v} {S : ι → Finset α} {K : ℕ}
    (L : SupportLabels S K) (i : ι) : Finset (Fin K) := univ.image (L i)

/-- Inverse realization of an available label as an actual support vertex. -/
def realize {α : Type u} {ι : Type v} {S : ι → Finset α} {K : ℕ}
    (L : SupportLabels S K) (i : ι) (a : available L i) : S i :=
  Classical.choose (mem_image.mp a.property)

lemma realize_label {α : Type u} {ι : Type v} {S : ι → Finset α} {K : ℕ}
    (L : SupportLabels S K) (i : ι) (a : available L i) : L i (realize L i a) = a.val :=
  (Classical.choose_spec (mem_image.mp a.property)).2

/-- Actual cross-edge entries in consistently labeled supports. -/
def actualEntries {α : Type u} {ι : Type v} (J : SimpleGraph α)
    {S : ι → Finset α} {K : ℕ} (L : SupportLabels S K) (i j : ι) :
    Finset (Fin K × Fin K) :=
  univ.filter (fun p => ∃ x : S i, ∃ y : S j,
    L i x = p.1 ∧ L j y = p.2 ∧ J.Adj x.val y.val)

lemma actualEntries_transpose {α : Type u} {ι : Type v} (J : SimpleGraph α)
    {S : ι → Finset α} {K : ℕ} (L : SupportLabels S K) (i j : ι) (a b : Fin K) :
    (a,b) ∈ actualEntries J L i j ↔ (b,a) ∈ actualEntries J L j i := by
  simp only [actualEntries, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩; exact ⟨y,x,hy,hx,hxy.symm⟩
  · rintro ⟨y,x,hy,hx,hyx⟩; exact ⟨x,y,hx,hy,hyx.symm⟩

lemma actualEntries_realize {α : Type u} {ι : Type v} (J : SimpleGraph α)
    {S : ι → Finset α} {K : ℕ} (L : SupportLabels S K) (i j : ι)
    (a : available L i) (b : available L j) :
    (a.val,b.val) ∈ actualEntries J L i j ↔ J.Adj (realize L i a).val (realize L j b).val := by
  simp only [actualEntries, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩
    have hx' : x = realize L i a := (L i).injective (hx.trans (realize_label L i a).symm)
    have hy' : y = realize L j b := (L j).injective (hy.trans (realize_label L j b).symm)
    simpa [hx',hy'] using hxy
  · intro h
    exact ⟨realize L i a, realize L j b, realize_label L i a, realize_label L j b, h⟩

/-- All possible finite labeled masks, with explicit label availability. -/
abbrev LabeledMask (K : ℕ) :=
  Finset (Fin K) × Finset (Fin K) × Finset (Fin K × Fin K)

/-- Literal finite classification bound; invalid triples merely overcount. -/
lemma card_labeledMask (K : ℕ) : Fintype.card (LabeledMask K) = 2 ^ (K + K + K*K) := by
  simp only [LabeledMask, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, pow_add]
  ac_rfl

def actualMask {α : Type u} {ι : Type v} (J : SimpleGraph α)
    {S : ι → Finset α} {K : ℕ} (L : SupportLabels S K) (i j : ι) : LabeledMask K :=
  (available L i, available L j, actualEntries J L i j)

/-- Every actual pair family has a single finite labeled mask class of the
claimed size. Its entries and availability are literal equality, not a local
homomorphism or induced-containment assumption. -/
theorem exists_mask_class {α : Type u} {ι : Type v} (J : SimpleGraph α)
    {S : ι → Finset α} {K : ℕ} (L : SupportLabels S K) (E : Finset (ι × ι)) :
    ∃ M : LabeledMask K, E.card ≤ 2 ^ (K+K+K*K) *
      (E.filter (fun p => actualMask J L p.1 p.2 = M)).card := by
  have hR : ∀ p ∈ E, Fintype.card (LabeledMask K) ≤ 2 ^ (K+K+K*K) *
      (univ.filter (fun M => actualMask J L p.1 p.2 = M)).card := by
    intro p _
    have heq : (univ.filter (fun M => actualMask J L p.1 p.2 = M)) = {actualMask J L p.1 p.2} := by
      ext M
      simp [eq_comm]
    rw [card_labeledMask, heq, card_singleton, Nat.mul_one]
  obtain ⟨M,hM⟩ := exists_dense_filter E
    (fun p M => actualMask J L p.1 p.2 = M) (2 ^ (K+K+K*K)) (by
      intro p hp
      convert hR p hp using 1; congr 3)
  refine ⟨M,?_⟩
  convert hM using 1; congr 3

/-- Global support disjointness plus actual label injectivity recovers BOTH
coordinates from one physical image. -/
lemma realize_equal_codes {α : Type u} {ι : Type v} {S : ι → Finset α} {K : ℕ}
    (L : SupportLabels S K) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (i j : ι) (a b : Fin K) (ha : a ∈ available L i) (hb : b ∈ available L j)
    (he : (realize L i ⟨a,ha⟩).val = (realize L j ⟨b,hb⟩).val) : i = j ∧ a = b := by
  have hi : i = j := by
    by_contra hne
    have hy : (realize L i ⟨a,ha⟩).val ∈ S j := he.symm ▸ (realize L j ⟨b,hb⟩).property
    exact disjoint_left.mp (hS hne) (realize L i ⟨a,ha⟩).property hy
  subst j
  refine ⟨rfl, ?_⟩
  have he' : realize L i ⟨a,ha⟩ = realize L i ⟨b,hb⟩ := Subtype.ext he
  have hl := congrArg (L i) he'
  simpa only [realize_label] using hl

/-- Generic finite source lift from globally injective `(support,label)` codes.
The code is one injection on the WHOLE source carrier, across source shores. -/
def labeledSupportCopy {α : Type u} {ι : Type v} {γ : Type w}
    (J : SimpleGraph α) (F : SimpleGraph γ) {S : ι → Finset α} {K : ℕ}
    (L : SupportLabels S K) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (code : γ ↪ ι × Fin K)
    (havailable : ∀ x, (code x).2 ∈ available L (code x).1)
    (hedge : ∀ x y, F.Adj x y →
      ((code x).2,(code y).2) ∈ actualEntries J L (code x).1 (code y).1) : F.Copy J where
  toHom := {
    toFun := fun x => (realize L (code x).1 ⟨(code x).2,havailable x⟩).val
    map_rel' := by
      intro x y h
      exact (actualEntries_realize J L _ _ _ _).mp (hedge x y h) }
  injective' := by
    intro x y hxy
    change (realize L (code x).1 ⟨(code x).2,havailable x⟩).val =
      (realize L (code y).1 ⟨(code y).2,havailable y⟩).val at hxy
    obtain ⟨hi,hl⟩ := realize_equal_codes L hS _ _ _ _ (havailable x) (havailable y) hxy
    exact code.injective (Prod.ext hi hl)

/-- Available labels above each base vertex, on its stated shore. -/
def ProductVertex {β : Type u} (side : β → Bool) {K : ℕ} (M : LabeledMask K) :=
  {p : β × Fin K // p.2 ∈ if side p.1 then M.1 else M.2.1}

/-- Genuine ordinary quotient-product mask. Only base edges and mask ones
are requested; same-shore or missing entries never become product edges. -/
def maskProduct {β : Type u} (Q : SimpleGraph β) (side : β → Bool)
    {K : ℕ} (M : LabeledMask K) : SimpleGraph (ProductVertex side M) where
  Adj x y := Q.Adj x.val.1 y.val.1 ∧
    ((side x.val.1 = true ∧ side y.val.1 = false ∧ (x.val.2,y.val.2) ∈ M.2.2) ∨
     (side x.val.1 = false ∧ side y.val.1 = true ∧ (y.val.2,x.val.2) ∈ M.2.2))
  symm := ⟨by
    rintro x y ⟨hxy, h | h⟩
    · exact ⟨hxy.symm, Or.inr ⟨h.2.1,h.1,h.2.2⟩⟩
    · exact ⟨hxy.symm, Or.inl ⟨h.2.1,h.1,h.2.2⟩⟩⟩
  loopless := ⟨by intro x h; exact h.1.ne rfl⟩

/-- Actual globally injective realization of a uniform POSITIVE product mask.
Availability is checked separately, so isolated product vertices are genuine.
The support family must be globally disjoint, not just separately disjoint in
the two shores. -/
def maskProductCopy {α : Type u} {ι : Type v} {β : Type w}
    (J : SimpleGraph α) (Q : SimpleGraph β) (side : β → Bool)
    {S : ι → Finset α} {K : ℕ} (L : SupportLabels S K) (M : LabeledMask K)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (base : β ↪ ι)
    (hav : ∀ b, (if side b then M.1 else M.2.1) ⊆ available L (base b))
    (hpos : ∀ b c, Q.Adj b c → side b = true → side c = false →
      M.2.2 ⊆ actualEntries J L (base b) (base c)) : (maskProduct Q side M).Copy J :=
  labeledSupportCopy J (maskProduct Q side M) L hS
    { toFun := fun x => (base x.val.1,x.val.2)
      inj' := by
        intro x y h
        apply Subtype.ext
        exact Prod.ext (base.injective (congrArg (fun z : ι × Fin K => z.1) h))
          (congrArg (fun z : ι × Fin K => z.2) h) }
    (fun x => hav x.val.1 x.property)
    (by
      intro x y h
      rcases h.2 with hp | hp
      · exact hpos _ _ h.1 hp.1 hp.2.1 hp.2.2
      · exact (actualEntries_transpose J L _ _ _ _).mpr
          (hpos _ _ h.1.symm hp.2.1 hp.1 hp.2.2))

/-- Compose an exact-source product certificate with the actual physical lift.
Neither injection may be weakened to separate source-shore injections. -/
def sourceMaskCopy {α : Type u} {ι : Type v} {β : Type w} {γ : Type*}
    (J : SimpleGraph α) (Q : SimpleGraph β) (side : β → Bool) (F : SimpleGraph γ)
    {S : ι → Finset α} {K : ℕ} (L : SupportLabels S K) (M : LabeledMask K)
    (q : F.Copy (maskProduct Q side M))
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (base : β ↪ ι)
    (hav : ∀ b, (if side b then M.1 else M.2.1) ⊆ available L (base b))
    (hpos : ∀ b c, Q.Adj b c → side b = true → side c = false →
      M.2.2 ⊆ actualEntries J L (base b) (base c)) : F.Copy J :=
  (maskProductCopy J Q side L M hS base hav hpos).comp q

end
end Cleanup
