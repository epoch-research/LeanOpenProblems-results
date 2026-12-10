import Submission.Proof.Work.WittFrame5

/-! # Initial finite flag covers by ordinary-coordinate witness matrices -/
noncomputable section
namespace Erdos1083.WittFrame5
open PolarForest32
variable {a b n d T : ℕ} {F : Family a b} (i : F.ι)

open Classical in
/-- Exactly the parent flags, possibly covered several times; no assignments or degree
conditions need be imposed on other pairs. -/
def Covered (d T : ℕ) : Prop := ∃ E : Fin T → Finset (F.Pair i),
  (∀ k, E k ⊆ F.flags i ∧ MatrixMask F d i (E k)) ∧ F.flags i ⊆ Finset.univ.biUnion E

/-- Construct the fixed-width root cover directly from subtype labels, even when
input numeric widths are propositional rather than definitional. -/
theorem covered_of_subtypes {χ : Type} [Fintype χ] (hT : Fintype.card χ=T)
    (hn : n=a+b+1) (x : F.X i ↪ (Fin n → ℝ)) (y : F.Y i ↪ (Fin n → ℝ))
    (q : QuadraticForm ℝ (Fin n → ℝ)) (hq : q ≠ 0) (hnx : ∀ u, 1 ∈ Set.range (x u))
    (hny : ∀ v, 1 ∈ Set.range (y v)) (hz : ∀ v, q (y v) = 0)
    (ht : ∀ u v, dotProduct (x u) (y v) = 0 ↔ (u.val,v.val) ∈ F.flags i)
    (M : χ → Fin n → Fin a → MvPolynomial (Fin (n-2)) ℝ)
    (hd : ∀ k t j, (M k t j).totalDegree ≤ d)
    (hi : ∀ k (w : Fin (n-2) → ℝ), LinearIndependent ℝ (fun j t ↦ MvPolynomial.eval w (M k t j)))
    (cover : ∀ u v, (u.val,v.val) ∈ F.flags i → ∃ (k : χ) (w : Fin (n-2) → ℝ),
      (∀ j, ∑ t, x u t * MvPolynomial.eval w (M k t j) = 0) ∧
      (∃ c : Fin a → ℝ, ∀ t, y v t = ∑ j, MvPolynomial.eval w (M k t j) * c j)) : Covered i d T := by
  classical
  subst n
  let xx (u : F.Left i) := if h : u∈F.X i then x ⟨u,h⟩ else 0
  let yy (v : F.Right i) := if h : v∈F.Y i then y ⟨v,h⟩ else 0
  have hxx {u} (hu : u∈F.X i) : xx u = x ⟨u,hu⟩ := dif_pos hu
  have hyy {v} (hv : v∈F.Y i) : yy v = y ⟨v,hv⟩ := dif_pos hv
  let C (k : χ) : Frame F i d := {
    x := xx
    y := yy
    x_inj := by intro u hu v hv he; rw [hxx hu,hxx hv] at he; exact congrArg Subtype.val (x.injective he)
    y_inj := by intro u hu v hv he; rw [hyy hu,hyy hv] at he; exact congrArg Subtype.val (y.injective he)
    x_norm := fun u hu ↦ hxx hu ▸ hnx ⟨u,hu⟩
    y_norm := fun v hv ↦ hyy hv ▸ hny ⟨v,hv⟩
    Q := q
    Q_ne := hq
    y_null := fun v hv ↦ hyy hv ▸ hz ⟨v,hv⟩
    exact_iff := fun u hu v hv ↦ hxx hu ▸ hyy hv ▸ ht ⟨u,hu⟩ ⟨v,hv⟩
    M := M k
    degree := hd k
    independent := hi k }
  have hall (p : F.flags i) : ∃ (k : χ) (w : Site a b), RedAt (C k) p.val.1 w ∧ BlueAt (C k) p.val.2 w := by
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp (F.flags_sub i p.property)
    obtain ⟨k,w,hr,hb⟩ := cover ⟨_,hu⟩ ⟨_,hv⟩ p.property
    exact ⟨k,w,by simpa only [RedAt,C,hxx hu] using hr, by simpa only [BlueAt,C,hyy hv] using hb⟩
  choose tag pt htst using hall
  let e := Fintype.equivFinOfCardEq hT
  let E (k : Fin T) := (F.flags i).filter fun z ↦ ∃ h : z∈F.flags i, e (tag ⟨z,h⟩)=k
  let w (z : F.Pair i) := if h : z∈F.flags i then pt ⟨z,h⟩ else 0
  refine ⟨E,fun k ↦ ⟨Finset.filter_subset .., C (e.symm k), w, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨hz,h,hk⟩ := Finset.mem_filter.mp hz
    have he : e.symm k = tag ⟨z,h⟩ := by rw [← hk,e.symm_apply_apply]
    simpa only [he,w,dif_pos hz] using htst ⟨z,h⟩
  · intro z hz
    exact Finset.mem_biUnion.mpr ⟨e (tag ⟨z,hz⟩), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hz,hz,rfl⟩⟩

end Erdos1083.WittFrame5
