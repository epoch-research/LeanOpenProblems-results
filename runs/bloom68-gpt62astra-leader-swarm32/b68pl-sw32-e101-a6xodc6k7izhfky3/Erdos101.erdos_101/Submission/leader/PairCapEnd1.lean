import Submission.DirectionEnd1

/-! PairCapEnd1 -/
namespace Erdos101.PairCapEnd1
open Finset Module Submodule IntrinsicGain1 DirectionEnd1 NumberField
open scoped Classical
noncomputable section
universe k w a e

variable {K W A E : Type*} [Field K] [AddCommGroup W] [Module K W] [Fintype A]

def PairCap (K : Type*) {W : Type*} [Field K] [AddCommGroup W] [Module K W] (q : A → W) : Prop :=
  ∀ i j : A, i ≠ j → (univ.filter fun a => q a ∈ span K {q i,q j}).card ≤ 4

lemma of_map {K' W' : Type*} [Field K'] [AddCommGroup W'] [Module K' W'] {σ : K →+* K'}
    (T : W →ₛₗ[σ] W') (q : A → W) (h : PairCap K' (T ∘ q)) : PairCap K q := by
  intro i j hij; apply le_trans _ (h i j hij); apply card_le_card
  intro a ha; obtain ⟨s,t,he⟩ := mem_span_pair.mp (mem_filter.mp ha).2
  apply mem_filter.mpr; refine ⟨mem_univ _,mem_span_pair.mpr ⟨σ s,σ t,?_⟩⟩
  simpa only [Function.comp_apply,map_add,map_smulₛₗ] using congrArg T he

private lemma area {o v x y z : Plane}
    (hx : ∃ t : ℝ, x=o+t • v) (hy : ∃ t : ℝ, y=o+t • v) (hz : ∃ t : ℝ, z=o+t • v) :
    (x.1-y.1)*z.2 - (z.1-y.1)*x.2 - (x.1-z.1)*y.2 = 0 := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy; obtain ⟨c,rfl⟩ := hz; dsimp; ring

private lemma planar {p : A → Plane} (q : A → W) (hQ : PairCap K q)
    (ht : ∀ i j k, i ≠ j → ((p i).1-(p j).1)*(p k).2 - ((p k).1-(p j).1)*(p i).2 - ((p i).1-(p k).1)*(p j).2 = 0 →
      q k ∈ span K {q i,q j}) : Cap (univ.image p) := by
  intro o v
  let T := univ.filter fun a => ∃ t : ℝ, p a = o+t • v
  suffices hT : T.card ≤ 4 by
    refine (card_le_card (t:=T.image p) ?_).trans ((card_image_le ..).trans hT)
    intro z hz; obtain ⟨hm,hh⟩ := mem_filter.mp hz; obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  by_cases h : T.card ≤ 1
  · omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (lt_of_not_ge h)
  refine (card_le_card ?_).trans (hQ i j hij)
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _,ht _ _ _ hij (area (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2)⟩

theorem realize [Infinite K] (σ : K →+* ℝ) (Dg : Diagram K W A E) (hQ : PairCap K Dg.point) : Nonempty (Realizes Dg) := by
  obtain ⟨D,L,hd,hx⟩ := scalar_chart Dg.point Dg.nz Dg.apart
  let d i := D (Dg.point i)
  let n i := (d i)⁻¹ • Dg.point i
  let X i := L (Dg.point i) / d i
  have hi : Function.Injective X := hx
  let r (i j k : A) := (X i-X j) • n k - (X k-X j) • n i - (X i-X k) • n j
  let J := {t : A × A × A // r t.1 t.2.1 t.2.2 ≠ 0}
  obtain ⟨M,hm⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) (fun t : J => r t.val.1 t.val.2.1 t.val.2.2) fun t => t.2
  let Y i := M (n i)
  let p i : Plane := (σ (X i),σ (Y i))
  have hcap : Cap (univ.image p) := by
    refine planar Dg.point hQ ?_
    intro i j k hij harea
    have hr : r i j k = 0 := by
      by_contra hn; apply hm ⟨(i,j,k),hn⟩; apply σ.injective
      simpa only [r,map_zero,map_sub,map_smul,smul_eq_mul,map_mul,p,Y] using harea
    have h' : (X i-X j) • n k = (X i-X k) • n j + (X k-X j) • n i := sub_eq_iff_eq_add.mp (sub_eq_zero.mp hr)
    let S := span K {Dg.point i,Dg.point j}
    have hni : n i ∈ S := S.smul_mem _ (subset_span (Set.mem_insert ..))
    have hnj : n j ∈ S := S.smul_mem _ (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hnk : (X i-X j) • n k ∈ S := by rw [h']; exact S.add_mem (S.smul_mem _ hnj) (S.smul_mem _ hni)
    have hn := S.smul_mem (X i-X j)⁻¹ hnk
    rw [inv_smul_smul₀ (sub_ne_zero.mpr (hi.ne hij))] at hn
    simpa only [n,smul_inv_smul₀ (show d k ≠ 0 from hd k)] using S.smul_mem (d k) hn
  let pr : W →ₛₗ[σ] Space := {
    toFun := fun z => ((σ (L z),σ (M z)),σ (D z)),
    map_add' := fun x y => by simp only [map_add]; rfl,
    map_smul' := fun c z => by simp only [map_smul,smul_eq_mul,map_mul]; rfl }
  refine ⟨⟨σ,pr,p,fun _ _ he => hi (σ.injective (congrArg Prod.fst he)),fun i => σ (d i),
    fun i => (map_ne_zero σ).mpr (hd i),?_,hcap⟩⟩
  intro i; change ((σ (L (Dg.point i)),σ (M (Dg.point i))),σ (d i)) = σ (d i) • (p i,1)
  have hσ : σ (d i) ≠ 0 := (map_ne_zero _).mpr (hd i)
  ext <;> dsimp [p,X,Y,n] <;> simp [map_div₀,map_smul,smul_eq_mul,hσ,field]

theorem sparse (sp : Spatial) (K : Type k) [Field K] [NumberField K] (σ : K →+* ℝ)
    (P : Finset (FinitePlace K)) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ∃ N : ℕ, ∀ (W : Type w) (A : Type a) (E : Type e) [AddCommGroup W] [Module K W]
      [Fintype A] [Nonempty A], ∀ Dg : Diagram K W A E, PairCap K Dg.point → ∀ S : Finset E,
      (∀ v : FinitePlace K, v ∉ P → ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        Dg.Square a b c d → v (Dg.hol a b c d) ≤ 1) →
      N ≤ Fintype.card A → (S.card : ℝ) < δ * (Fintype.card A : ℝ)^2 := by
  obtain ⟨N,hN⟩ := DirectionEnd1.sparse sp K P hd hd1
  exact ⟨N,fun W A E _ _ _ _ Dg hQ => hN W A E Dg (Classical.choice (realize σ Dg hQ))⟩

end
end Erdos101.PairCapEnd1
