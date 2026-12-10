import Submission.RowField

/-! # A type of genuinely observed marks detecting positive density in the original rows

The observation filter here lives on *sections* of a varying roster, not on the disjoint
union of its rows. Unary assignments on these sections can be entirely external.
-/
open Filter
namespace Erdos104.MarkSections

variable {I : Type*} (U : Ultrafilter I) {J : I → Type*}

/-- Ordinary sections that land in the indicated finite row sets almost everywhere. -/
def trace (B : ∀ i, Finset (J i)) : Set (∀ i,J i) := {e | ∀ᶠ i in U,e i ∈ B i}

/-- Relative density negligible compared to the observed mark count along the row filter. -/
def Tiny (A B : ∀ i, Finset (J i)) : Prop :=
  ∀ m : ℕ, ∀ᶠ i in U, m * (B i).card < (A i).card

lemma tiny_empty (A : ∀ i, Finset (J i)) (ha : ∀ᶠ i in U, 0 < (A i).card) :
    Tiny U A (fun _ ↦ ∅) := fun _ ↦ by simpa using ha

lemma tiny_union [∀ i, DecidableEq (J i)] {A B C : ∀ i,Finset (J i)}
    (hb : Tiny U A B) (hc : Tiny U A C) : Tiny U A (fun i ↦ B i ∪ C i) := by
  intro m
  filter_upwards [hb (2*m),hc (2*m)] with i hi hj
  apply (Nat.mul_le_mul_left m (Finset.card_union_le (B i) (C i))).trans_lt
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at hi hj
  omega

/-- A single ultrafilter on hypermark sections. `mass` retains positive actual density,
not merely nonemptiness in some distinct, independent product of the role labels. -/
structure Law (A : ∀ i,Finset (J i)) where
  V : Ultrafilter (∀ i,J i)
  observed : trace U A ∈ V
  mass {B : ∀ i,Finset (J i)} : trace U B ∈ V → ∃ d : ℕ, ∀ᶠ i in U, (A i).card ≤ d*(B i).card

/-- Existence from actual finite rosters alone; no measure extension or measurability of
coordinate feature functions is needed. -/
noncomputable def law [∀ i,Nonempty (J i)] (A : ∀ i, Finset (J i))
    (ha : ∀ᶠ i in U, 0 < (A i).card) : Law U A := by
  classical
  let base (B : ∀ i,Finset (J i)) := trace U (fun i ↦ A i \ B i)
  have b : IsBasis (Tiny U A) base := by
    refine ⟨⟨_,tiny_empty U A ha⟩,?_⟩
    intro B C hB hC
    refine ⟨_, tiny_union U hB hC, fun e h ↦ ?_⟩
    have h' : ∀ᶠ i in U, e i ∈ A i \ (B i ∪ C i) := h
    exact ⟨h'.mono (fun i hi ↦ by aesop),h'.mono (fun i hi ↦ by aesop)⟩
  have basis : b.filter.HasBasis (Tiny U A) base := ⟨fun _ ↦ b.mem_filter_iff⟩
  have : b.filter.NeBot := basis.neBot_iff.mpr (by
    intro B hb
    have h1 : ∀ᶠ i in U, (A i \ B i).Nonempty :=
      (hb 1).mono (fun i hi ↦ Finset.sdiff_nonempty_of_card_lt_card (by simpa using hi))
    let e (i) := if h : (A i \ B i).Nonempty then h.choose else Classical.ofNonempty
    exact ⟨e,h1.mono (fun i hi ↦ by simp [e,hi,hi.choose_spec])⟩)
  let V := Ultrafilter.of b.filter
  have basic {B : ∀ i,Finset (J i)} (hB : Tiny U A B) : base B ∈ V :=
    Ultrafilter.of_le b.filter (basis.mem_iff.mpr ⟨B,hB,Set.Subset.rfl⟩)
  refine ⟨V,?_,?_⟩
  · simpa [base] using basic (tiny_empty U A ha)
  · intro B hB
    by_contra! hn
    have tb : Tiny U A B := hn
    obtain ⟨e,he,he'⟩ := Filter.nonempty_of_mem (inter_mem (basic tb) hB)
    obtain ⟨i,hi,hj⟩ := Filter.nonempty_of_mem (inter_mem he he')
    exact (Finset.mem_sdiff.mp hi).2 hj

variable {U} {A : ∀ i,Finset (J i)} (M : Law U A)

open Classical in
/-- No constant in ANY external field can capture a large set of tags, provided each
single internal tag fiber has negligible size on the original roster. -/
theorem escapes {K : I → Type*} [∀ i,Field (K i)] {L : Type*} [Field L]
    (ι : RowField.Ring U K →+* L) (z : ∀ i,J i → K i)
    (hz : ∀ t : ∀ i,K i, Tiny U A (fun i ↦ (A i).filter (fun j ↦ z i j=t i)))
    (c : L) : ¬∀ᶠ (e : ∀ i,J i) in (M.V : Filter (∀ i,J i)), ι (RowField.mk U (fun i ↦ z i (e i))) = c := by
  intro hc
  obtain ⟨q,hq⟩ := hc.exists
  have obs : ∀ᶠ (e : ∀ i,J i) in (M.V : Filter (∀ i,J i)), ∀ᶠ i in U, e i ∈ A i := M.observed
  have h : trace U (fun i ↦ (A i).filter (fun j ↦ z i j=z i (q i))) ∈ M.V := (obs.and hc).mono (fun e ⟨he,hh⟩ ↦ by
    obtain eq := (RowField.mk_eq U).mp (ι.injective (hh.trans hq.symm))
    exact (he.and eq).mono (fun i ⟨hi,hi'⟩ ↦ Finset.mem_filter.mpr ⟨hi,hi'⟩))
  obtain ⟨d,hd⟩ := M.mass (B:=fun i ↦ (A i).filter (fun j ↦ z i j=z i (q i))) h
  obtain ⟨i,hi,hi'⟩ := (hd.and (hz _ d)).exists
  exact (not_lt_of_ge hi) hi'

open Classical in
/-- External forms on a marked type descend to positive-density rowwise supports. A fixed
finite family of tag feature rows per mark is supported *simultaneously*, using the same
nonzero form on all retained marks of each source row. -/
theorem support {K : I → Type*} [∀ i,Field (K i)] {L : Type*} [Field L]
    (ι : RowField.Ring U K →+* L) {d T : Type*} [Fintype d] [Finite T]
    (v : ∀ i,J i → T → d → K i) {c : d → L} (hc : c ≠ 0)
    (hc' : ∀ᶠ (e : ∀ i,J i) in (M.V : Filter (∀ i,J i)),
        ∀ t, ∑ a, ι (RowField.mk U (fun i ↦ v i (e i) t a))*c a = 0) :
    ∃ C : ∀ i,d → K i, ∃ m : ℕ, ∀ᶠ i in U, C i ≠ 0 ∧
       (A i).card ≤ m*((A i).filter (fun j ↦ ∀ t, ∑ a, v i j t a*C i a=0)).card := by
  classical
  let : Algebra (RowField.Ring U K) L := ι.toAlgebra
  obtain ⟨a,ha⟩ : ∃ a,c a ≠ 0 := by by_contra! h; exact hc (funext h)
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_ne_zero (RowField.Ring U K) ha
  choose C hC using fun a ↦ Ideal.Quotient.mk_surjective (ℓ (c a))
  have h0 : ∀ᶠ i in U, C a i ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun hh ↦ hℓ ((hC a).symm.trans ((RowField.mk_zero_iff U).mpr hh)))
  have obs : ∀ᶠ (e : ∀ i,J i) in (M.V : Filter (∀ i,J i)), ∀ᶠ i in U,e i ∈ A i := M.observed
  let B i := (A i).filter (fun j ↦ ∀ t, ∑ a, v i j t a*C a i=0)
  have hit : trace U B ∈ M.V := (obs.and hc').mono (fun e ⟨he,hh⟩ ↦ by
    have heq : ∀ᶠ i in U, ∀ t, ∑ a, v i (e i) t a*C a i=0 := by
      apply eventually_all.mpr
      intro t
      have hz : ∑ a, RowField.mk U (fun i ↦ v i (e i) t a)*ℓ (c a) = 0 := by
        have hh' : ∑ a, RowField.mk U (fun i ↦ v i (e i) t a) • c a = 0 := hh t
        simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg ℓ hh'
      have hz' : RowField.mk U (∑ a, (fun i ↦ v i (e i) t a) * C a)=0 := by
        simpa only [map_sum,map_mul,hC] using hz
      simpa only [Finset.sum_apply,Pi.mul_apply] using (RowField.mk_zero_iff U).mp hz'
    exact (he.and heq).mono (fun i ⟨hi,hi'⟩ ↦ Finset.mem_filter.mpr ⟨hi,hi'⟩))
  obtain ⟨m,hm⟩ := M.mass hit
  refine ⟨fun i a ↦ C a i,m,?_⟩
  exact (h0.and hm).mono (fun i ⟨hi,hi'⟩ ↦ ⟨fun hh ↦ hi (congrFun hh a),hi'⟩)

end Erdos104.MarkSections
