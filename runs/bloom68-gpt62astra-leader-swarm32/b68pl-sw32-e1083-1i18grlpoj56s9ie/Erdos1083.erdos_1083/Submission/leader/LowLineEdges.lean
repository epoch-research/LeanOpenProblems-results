import Submission.RankForcing

/-! # Low-multiplicity edges for real lines with large complex section rank

No finiteness of the ambient point space or explicit list of motions is
assumed. The finitely many possible neighbors of a test label are counted
on the zeroes of a univariate complex polynomial restriction.
-/
namespace Erdos1083.LowLineEdges
noncomputable section
open Finset
variable {α X V : Type*}

def On (pt : α → ℝ → X) (g : X) (z : α) : Prop := ∃ t, pt z t = g

def star (L : Finset α) (pt : α → ℝ → X) (g : X) : Finset α := by
  classical exact L.filter (On pt g)

/-- An ordered pair of distinct labels which agree at some low-fan point. -/
def lowEdges (L : Finset α) (pt : α → ℝ → X) (r : ℕ) : Finset (α × α) := by
  classical exact L.offDiag.filter (fun e => ∃ g, On pt g e.1 ∧ On pt g e.2 ∧ (star L pt g).card < r)

section
variable [AddCommGroup V] [Module ℂ V]

/-- The rank of the possible univariate degree-`D` restrictions is at most `D+1`. -/
private theorem rank_le_of_natDegree (l : V →ₗ[ℂ] Polynomial ℂ) {D : ℕ}
    (h : ∀ f, (l f).natDegree ≤ D) : Module.finrank ℂ l.range ≤ D+1 := by
  have hm : l.range ≤ Polynomial.degreeLT ℂ (D+1) := by
    rintro _ ⟨f,rfl⟩
    apply Polynomial.mem_degreeLT.mpr
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (h f)))
  let e := Polynomial.degreeLTEquiv ℂ (D+1)
  let b : l.range →ₗ[ℂ] (Fin (D+1) → ℂ) := e.toLinearMap.comp (Submodule.inclusion hm)
  simpa using b.finrank_le_finrank_of_injective (e.injective.comp <| Submodule.inclusion_injective _)

/-- The comparison of restriction ranks on a set of subtype labels or on
its embedded image in the physical label space. -/
theorem rank_joint_image (l : α → V →ₗ[ℂ] Polynomial ℂ) (L : Finset α) (s : Finset ↥L) [DecidableEq α]
    [FiniteDimensional ℂ V] : Module.finrank ℂ (RankForcing.joint (fun z : L => l z.val) s).range =
      Module.finrank ℂ (RankForcing.joint l (s.image Subtype.val)).range := by
  have h (l' : α → V →ₗ[ℂ] Polynomial ℂ) (f : V) :
      (∀ z ∈ s, l' z f = 0) ↔ ∀ z ∈ s.image Subtype.val, l' z f = 0 := by simp
  have hk : (RankForcing.joint (fun z : L => l z.val) s).ker = (RankForcing.joint l (s.image Subtype.val)).ker := by
    ext f
    change (RankForcing.joint _ _ f = 0) ↔ (RankForcing.joint _ _ f = 0)
    simpa only [funext_iff,RankForcing.joint_apply,Pi.zero_apply,Subtype.forall] using h l f
  have h1 := (RankForcing.joint (fun z : L => l z.val) s).finrank_range_add_finrank_ker
  have h2 := (RankForcing.joint l (s.image Subtype.val)).finrank_range_add_finrank_ker
  rw [hk] at h1
  omega

/-- Suppose the simultaneous restriction map for each subfamily `s` has
rank at least `m * s.card` and each single label receives polynomials of
degree at most `D`. Then the number of ordered pairs with multiplicity
less than `r` is at most `2*K*L.card`, where `m*K >= (D+1)*(D*r+1)`.
`pt` is arbitrary but the evaluation of a motion test at `pt z t` must agree
with polynomial evaluation at the real parameter `t`. -/
theorem low_edges_bound [FiniteDimensional ℂ V] (L : Finset α) (pt : α → ℝ → X)
    (l : α → V →ₗ[ℂ] Polynomial ℂ) (value : X → V → ℂ) {m D r K : ℕ} (hm : 0 < m)
    (hdeg : ∀ z ∈ L, ∀ f, (l z f).natDegree ≤ D)
    (hval : ∀ z ∈ L, ∀ (t : ℝ) f, (l z f).eval (t : ℂ) = value (pt z t) f)
    (hrank : ∀ s ⊆ L, m*s.card ≤ Module.finrank ℂ (RankForcing.joint l s).range)
    (hK : (D+1)*(D*r+1) ≤ m*K) : (lowEdges L pt r).card ≤ 2*K*L.card := by
  classical
  have tcard (p : α → Prop) [DecidablePred p] :
      (L.attach.filter fun z => p z.val).card = (L.filter p).card := by
    simp only [card_filter]; exact sum_attach L (fun x => if p x then (1 : ℕ) else 0)
  let R (a b : α) := a ≠ b ∧ ∃ g, On pt g a ∧ On pt g b ∧ (star L pt g).card < r
  let E : ↥L → ↥L → Prop := fun x y => R x y
  let l' (z : ↥L) := l z.val
  have hlow (s : Finset ↥L) (_ : s ⊆ univ) : m*s.card ≤ Module.finrank ℂ (RankForcing.joint l' s).range := by
    have hsub : s.image Subtype.val ⊆ L := image_subset_iff.mpr (fun a _ => a.property)
    simpa only [l',rank_joint_image,card_image_of_injective s Subtype.val_injective] using hrank _ hsub
  have hext (s : Finset ↥L) (_ : s ⊆ univ) (x : ↥L) (_ : x ∈ univ) (_ : x ∉ s)
      (f : V) (hs : ∀ y ∈ s, l' y f = 0) (hx : l' x f ≠ 0) : RankForcing.deg E s x ≤ D*r := by
    let F := l' x f
    let P := (F.roots.toFinset.image (fun t => pt x t.re)).filter (fun g => (star L pt g).card < r)
    have hP : P.card ≤ D := (card_filter_le ..).trans <| card_image_le.trans <|
      F.roots.toFinset_card_le.trans (F.card_roots'.trans (hdeg x x.property f))
    let st (g : X) := L.attach.filter fun z => On pt g z.val
    have hst (g : X) (hg : g ∈ P) : (st g).card ≤ r := by
      have hh := (mem_filter.mp hg).2
      have he : (st g).card = (star L pt g).card := tcard (On pt g)
      exact he.le.trans hh.le
    have hsub : s.filter (E x) ⊆ P.biUnion st := by
      intro y hy
      obtain ⟨hys,_,g,⟨t,ht⟩,⟨u,hu⟩,hsize⟩ := mem_filter.mp hy
      refine mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_image.mpr ⟨(t : ℂ),?_,?_⟩,hsize⟩,
        mem_filter.mpr ⟨mem_attach _ _,⟨u,hu⟩⟩⟩
      · apply Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots hx).mpr ?_
        change (l x f).eval (t : ℂ) = 0
        rw [hval x x.property,ht,← hu,← hval y y.property]
        simp [show l y f = 0 from hs y hys]
      · simpa using ht
    exact (card_le_card hsub).trans <| (card_biUnion_le_card_mul P st r hst).trans
      (Nat.mul_le_mul_right _ hP)
  have h := RankForcing.degree_sum_of_linear_forcing E l' hm
    (fun z _ => rank_le_of_natDegree _ (hdeg z z.property)) hlow hext hK
    (fun x _ y _ => by
      change (_ ∧ ∃ _, _) ↔ (_ ∧ ∃ _, _)
      constructor <;> rintro ⟨hn,g,hg,hg',hsize⟩ <;> exact ⟨hn.symm,g,hg',hg,hsize⟩)
    univ Subset.rfl
  have he (x : ↥L) : RankForcing.deg E univ x = (L.filter (R x.val)).card := by
    rw [RankForcing.deg, univ_eq_attach]; exact tcard (R x.val)
  have heq : lowEdges L pt r = (L ×ˢ L).filter fun z => R z.1 z.2 := by
    ext ⟨z,w⟩
    simp only [lowEdges,R,mem_product,mem_filter,mem_offDiag]
    tauto
  rw [heq,card_filter,sum_product]
  simp_rw [he] at h
  rw [univ_eq_attach, sum_attach L (fun x => (L.filter <| R x).card),card_attach] at h
  simpa only [card_filter] using h
end
end
end Erdos1083.LowLineEdges
