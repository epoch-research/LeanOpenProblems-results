import FormalConjecturesUtil

/-! Project a finite problem about planar scalar homotheties to rich real
affine maps. The projection also tests every *candidate lifted pencil*, so
that the concurrency conclusion itself can be transferred, with no loss. -/

namespace Scene23
open Finset
noncomputable section
local instance {p : Prop} : Decidable p := Classical.propDecidable p
set_option linter.style.longLine false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]

abbrev Ht (V : Type*) := V × ℝ

def applyHt (h : Ht V) (x : V) : V := h.1 + h.2 • x

def hits (A B : Finset V) (h : Ht V) : Finset V := A.filter fun x => applyHt h x ∈ B

def prHt (r : V →ₗ[ℝ] ℝ) (h : Ht V) : ℝ × ℝ := (h.2, r h.1)

lemma pr_apply (r : V →ₗ[ℝ] ℝ) (h : Ht V) (x : V) :
    r (applyHt h x) = h.2 * r x + r h.1 := by simp [applyHt, add_comm]

lemma exists_projection (S : Finset V) : ∃ r : V →ₗ[ℝ] ℝ, Set.InjOn r (S : Set V) := by
  classical
  let D := ((S×ˢS).image fun xy => xy.1 - xy.2).erase 0
  obtain ⟨r,hr⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun w : D => w.val)
      (fun w => (mem_erase.mp w.property).1)
  refine ⟨r,fun x hx y hy h => ?_⟩
  by_contra H
  have hxy : x-y∈D := mem_erase.mpr ⟨sub_ne_zero.mpr H, mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  exact hr ⟨x-y,hxy⟩ (by simpa [h] : r (x-y)=0)

def Pencil2 (F : Finset (Ht V)) (n K : ℕ) : Prop :=
  (∃ a : ℝ, n ≤ K*(F.filter fun h => h.2=a).card) ∨
  ∃ t q : V, n ≤ K*(F.filter fun h => applyHt h t=q).card

def Pencil1 (F : Finset (ℝ×ℝ)) (n K : ℕ) : Prop :=
  (∃ a : ℝ, n ≤ K*(F.filter fun h => h.1=a).card) ∨
  ∃ t q : ℝ, n ≤ K*(F.filter fun h => h.1*t + h.2=q).card

private def ctr (h k : Ht V) : V := (k.2-h.2)⁻¹ • (h.1-k.1)

private lemma ctr_spec {r : V →ₗ[ℝ] ℝ} {t q : ℝ} {h k : Ht V} (hh : h.2*t + r h.1=q)
    (hk : k.2*t + r k.1=q) (hne : h.2≠k.2) : r (ctr h k) = t := by
  have hΔ : (k.2 - h.2) ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdiff : r h.1 - r k.1 = (k.2-h.2)*t := by linarith
  have hh' : r (ctr h k) = (k.2-h.2)⁻¹ * (r h.1 - r k.1) := by
    simp [ctr]
  rw [hh', hdiff, inv_mul_cancel_left₀ hΔ]

/-- `r` preserves the number of maps, hit counts from below, and ALL large
parallel/common-point subfamily conclusions for the original finite family. -/
theorem chooseProjection (A B : Finset V) (F : Finset (Ht V)) : ∃ r : V →ₗ[ℝ] ℝ,
    (F.image (prHt r)).card = F.card ∧
    (∀ h∈F, (hits A B h).card ≤ ((A.image r).filter fun x => h.2*x+r h.1 ∈ B.image r).card) ∧
    ∀ n K : ℕ, Pencil1 (F.image (prHt r)) n K → Pencil2 F n K := by
  classical
  let T := (F×ˢF).image fun (h,k) => ctr h k
  let X := (F×ˢT).image fun (f,t) => applyHt f t
  obtain ⟨r,hr⟩ := exists_projection (A ∪ F.image Prod.fst ∪ X)
  have hiA : Set.InjOn r (A : Set V) := hr.mono fun x hx => mem_union_left _ (mem_union_left _ hx)
  have hiF : Set.InjOn (prHt r) (F : Set (Ht V)) := by
    intro h hh k hk he
    apply Prod.ext _ (congrArg Prod.fst he)
    exact hr (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hh)))
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hk))) (congrArg Prod.snd he)
  have hiX (f) (hf : f ∈ F) (g) (hg : g ∈ F) (t) (ht : t∈T)
      (h : r (applyHt f t) = r (applyHt g t)) : applyHt f t = applyHt g t :=
    hr (mem_union_right _ (mem_image.mpr ⟨(f,t),mem_product.mpr ⟨hf,ht⟩,rfl⟩))
      (mem_union_right _ (mem_image.mpr ⟨(g,t),mem_product.mpr ⟨hg,ht⟩,rfl⟩)) h
  refine ⟨r,card_image_of_injOn hiF,?_,?_⟩
  · intro h _
    apply card_le_card_of_injOn r _ (hiA.mono (by exact filter_subset _ _))
    intro x hx
    obtain ⟨hxA,hxB⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ hxA, pr_apply r h x ▸ mem_image_of_mem r hxB⟩
  · intro n K hh
    rcases hh with ⟨a,ha⟩|⟨t,q,hp⟩
    · refine Or.inl ⟨a,?_⟩
      rw [filter_image] at ha
      exact ha.trans (Nat.mul_le_mul_left _ card_image_le)
    · rw [filter_image] at hp
      let D := F.filter fun h => h.2*t+r h.1=q
      have hd : n ≤ K*D.card := hp.trans (Nat.mul_le_mul_left _ card_image_le)
      by_cases hne : ∃ h∈D, ∃ k∈D, h.2 ≠ k.2
      · obtain ⟨h,hh,k,hk,hne'⟩ := hne
        obtain ⟨hhF,hhp⟩ := mem_filter.mp hh
        obtain ⟨hkF,hkp⟩ := mem_filter.mp hk
        let t' := ctr h k
        have ht' : t'∈T := mem_image.mpr ⟨(h,k),mem_product.mpr ⟨hhF,hkF⟩,rfl⟩
        have hpr : r t' = t := ctr_spec hhp hkp hne'
        refine Or.inr ⟨t', applyHt h t', hd.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
        intro f hf
        obtain ⟨hfF,hfp⟩ := mem_filter.mp hf
        refine mem_filter.mpr ⟨hfF, hiX f hfF h hhF t' ht' ?_⟩
        rw [pr_apply, pr_apply, hpr]
        exact hfp.trans hhp.symm
      · by_cases hd0 : D.Nonempty
        · obtain ⟨h,hh⟩ := hd0
          refine Or.inl ⟨h.2, hd.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
          intro f hf
          exact mem_filter.mpr ⟨(mem_filter.mp hf).1, not_not.mp fun H => hne ⟨f,hf,h,hh,H⟩⟩
        · have hd' : n=0 := by simpa [not_nonempty_iff_eq_empty.mp hd0] using hd
          exact Or.inl ⟨0,hd' ▸ Nat.zero_le _⟩


def ScalarLaw (C K N : ℕ) : Prop := ∀ n ≥ N, ∀ (A B : Finset ℝ) (F : Finset (ℝ×ℝ)),
  A.card ≤ n → B.card ≤ n → F.card ≤ n → n ≤ C*F.card →
  (∀ f∈F, f.1≠0 ∧ n ≤ C*(A.filter fun x => f.1*x + f.2 ∈ B).card) → Pencil1 F n K

lemma pencil2_mono {F : Finset (Ht V)} {m n K : ℕ} (hn : n ≤ m) : Pencil2 F m K → Pencil2 F n K := by
  rintro (⟨a,h⟩ | ⟨t,q,h⟩)
  · exact Or.inl ⟨a,hn.trans h⟩
  · exact Or.inr ⟨t,q,hn.trans h⟩

/-- Quantitative change of scale from the equal-size 1D affine theorem to
finite real-vector-space homotheties. To allow up to `C*n` inputs, maps and
outputs, call the scalar theorem at size `C*n` with richness constant `C^2`.
The constants `K,N` returned by that theorem need no additional growth. -/
theorem homothety_transfer {C K N n : ℕ} (hC : 0<C) (h1 : ScalarLaw (C*C) K N)
    (hn : N≤n) (A B : Finset V) (F : Finset (Ht V))
    (hA : A.card≤C*n) (hB : B.card≤C*n) (hF : F.card≤C*n) (hsize : n≤C*F.card)
    (hhit : ∀ f∈F, f.2≠0 ∧ n≤C*(hits A B f).card) : Pencil2 F n K := by
  classical
  obtain ⟨r,hcard,hh,hr⟩ := chooseProjection A B F
  have hn' : n≤C*n := Nat.le_mul_of_pos_left _ hC
  apply pencil2_mono hn'
  apply hr
  apply h1 (C*n) (hn.trans hn') (A.image r) (B.image r) (F.image (prHt r))
    (card_image_le.trans hA) (card_image_le.trans hB) (hcard.le.trans hF)
  · rw [hcard, Nat.mul_assoc]
    exact Nat.mul_le_mul_left C hsize
  · rintro f hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    refine ⟨(hhit g hg).1,?_⟩
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C ((hhit g hg).2.trans (Nat.mul_le_mul_left C (hh _ hg)))

end
end Scene23
