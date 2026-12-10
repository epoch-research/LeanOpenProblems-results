import Submission.ClusterDefs
import Submission.Labels184Sampling

/-!
# Vertex supports of packed channels

Coordinates are vertices of the finite subtype `U`; there is no finiteness
assumption on the ambient type. Overlaps are counted by taking a union of
at most three vertex-load sets, each bounded by the per-pair packing cap.
-/

namespace EG184.Routing

variable {V I : Type*}

open scoped Classical in
/-- A valid packed word uses two or three distinct vertices, all supported.
The assertion concerns the *set* of entries: disjointness of the cores is
not an assumption needed for the labeling theorem. -/
theorem Packed.vertex_support [Fintype I] {C : I → Finset V} {E : Finset (Sym2 V)}
    {U bad : Finset V} {B : Batch I V} {s : ℕ} (h : Packed C E U B bad s)
    (hp : proper E) (hsup : supported E U) {ij : I × I} {p : List V} (hm : p ∈ B ij) :
    p.toFinset ⊆ U ∧ 2 ≤ p.toFinset.card ∧ p.toFinset.card ≤ 3 := by
  classical
  obtain ⟨hc, hE⟩ := h.valid ij p hm
  obtain ⟨_, a, _, b, _, hab | ⟨z, _, hab⟩⟩ := hc
  · subst p
    have he : s(a,b) ∈ E := hE (by simp [footprint, edges])
    have ha := hsup _ he a (Sym2.mem_mk_left a b)
    have hb := hsup _ he b (Sym2.mem_mk_right a b)
    have hne : a ≠ b := fun heq ↦ hp _ he (Sym2.mk_isDiag_iff.mpr heq)
    refine ⟨?_, Finset.one_lt_card.mpr ⟨a, by simp, b, by simp, hne⟩, (List.toFinset_card_le _).trans (by simp)⟩
    intro x hx
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl <;> assumption
  · subst p
    have h₁ : s(a,z) ∈ E := hE (by simp [footprint, edges])
    have h₂ : s(z,b) ∈ E := hE (by simp [footprint, edges])
    have ha := hsup _ h₁ a (Sym2.mem_mk_left a z)
    have hz := hsup _ h₁ z (Sym2.mem_mk_right a z)
    have hb := hsup _ h₂ b (Sym2.mem_mk_right z b)
    have hne : a ≠ z := fun heq ↦ hp _ h₁ (Sym2.mk_isDiag_iff.mpr heq)
    refine ⟨?_, Finset.one_lt_card.mpr ⟨a, by simp, z, by simp, hne⟩, (List.toFinset_card_le _).trans (by simp)⟩
    intro x hx
    rcases (show x = a ∨ x = z ∨ x = b by simpa using hx) with rfl | rfl | rfl <;> assumption

namespace LabelSampling

open PoolSampling

noncomputable section

open scoped Classical in
/-- Part of a finite vertex set lying in the coordinate type. -/
def coords (U S : Finset V) : Finset U := S.subtype (· ∈ U)

theorem card_coords {U S : Finset V} (hs : S ⊆ U) : (coords U S).card = S.card := by
  classical
  simp only [coords, Finset.card_subtype, Finset.filter_eq_self.mpr (fun _ h ↦ hs h)]

open scoped Classical in
def pathCoords (U : Finset V) (p : List V) : Finset U := coords U p.toFinset

theorem mem_pathCoords {U : Finset V} {p : List V} {x : U} : x ∈ pathCoords U p ↔ (x : V) ∈ p := by
  classical
  simp only [pathCoords, coords, Finset.mem_subtype, List.mem_toFinset]

open scoped Classical in
/-- Fixed arbitrary extension outside the sample space. -/
def totalLabel (U : Finset V) (w : U → Label) (x : V) : Label :=
  if hx : x ∈ U then w ⟨x,hx⟩ else (0,false)

theorem totalLabel_coe {U : Finset V} (w : U → Label) (x : U) : totalLabel U w x = w x := by
  simp [totalLabel, x.property]

open scoped Classical in
theorem hits_eq {U W : Finset V} (hW : W ⊆ U) (l : Label) (w : U → Label) :
    hits (coords U W) {l} w = (W.filter (fun v ↦ totalLabel U w v = l)).card := by
  classical
  unfold hits
  calc
    _ = (coords U (W.filter fun v ↦ totalLabel U w v = l)).card := by
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter, coords, Finset.mem_subtype, Finset.mem_singleton, totalLabel_coe]
    _ = _ := card_coords ((Finset.filter_subset _ _).trans hW)

open scoped Classical in
theorem score_eq {U : Finset V} (R : Finset (List V)) (hR : ∀ p ∈ R, p.toFinset ⊆ U)
    (l : Label) (w : U → Label) : score R (pathCoords U) l w =
      ((R.filter (fun p ↦ ∀ v ∈ p, totalLabel U w v = l)).card : ℝ) := by
  classical
  unfold score
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have he : (∀ x ∈ pathCoords U p, w x = l) ↔ (∀ v ∈ p, totalLabel U w v = l) := by
    constructor
    · intro h v hv
      have hvU := hR p hp (List.mem_toFinset.mpr hv)
      simpa only [totalLabel, dif_pos hvU] using h ⟨v,hvU⟩ (mem_pathCoords.mpr hv)
    · intro h x hx
      simpa only [totalLabel_coe] using h (x : V) (mem_pathCoords.mp hx)
  by_cases ha : ∀ x ∈ pathCoords U p, w x = l
  · simp only [solid, indic, if_pos ha, if_pos (he.mp ha)]
  · simp only [solid, indic, if_neg ha, if_neg (ha ∘ he.mpr)]

open scoped Classical in
/-- The self-overlap is already included in this bound. -/
theorem overlap_le (U : Finset V) (R : Finset (List V)) (D : ℕ)
    (hcap : ∀ x : V, (R.filter (fun q ↦ x ∈ q)).card ≤ D) (p : List V) :
    (R.filter (fun q ↦ ¬ Disjoint (pathCoords U p) (pathCoords U q))).card ≤ (pathCoords U p).card * D := by
  classical
  let F (x : U) := R.filter (fun q ↦ (x : V) ∈ q)
  have hsub : R.filter (fun q ↦ ¬ Disjoint (pathCoords U p) (pathCoords U q)) ⊆
      (pathCoords U p).biUnion F := by
    intro q hq
    obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨x, hxp, hxq⟩ := Finset.not_disjoint_iff.mp hd
    exact Finset.mem_biUnion.mpr ⟨x, hxp, Finset.mem_filter.mpr ⟨hq, mem_pathCoords.mp hxq⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ F D (fun x _ ↦ hcap x))

end
end LabelSampling
end EG184.Routing
