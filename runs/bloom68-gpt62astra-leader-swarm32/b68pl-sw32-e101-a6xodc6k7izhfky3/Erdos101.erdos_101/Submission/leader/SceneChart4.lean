import Submission.SceneBound4

/-! Choice of a generic chart for the spatial direction graph. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Scene4

/-- A cap of direction representatives in homogeneous 3-space. -/
def DirCap (S : Finset V) : Prop := ∀ l : V →ₗ[ℝ] ℝ, l≠0 → (S.filter fun d ↦ l d=0).card ≤ 4

def DirAdj (D : Finset V) (x y : V) : Prop := ∃ d∈D, ∃ a : ℝ, d≠0 ∧ a≠0 ∧ x-y=a • d

def stdDir (d : V) : P := d.2⁻¹ • d.1

private lemma cap_image {W : Type*} [AddCommGroup W] [Module ℝ W] [DecidableEq W]
    {X : Finset W} (hX : Cap X) (T : W ≃ₗ[ℝ] W) : Cap (X.image T) := by
  intro p v
  apply le_trans (card_le_card_of_injOn T.symm (t:=X.filter fun x ↦ ∃ r : ℝ, x=T.symm p+r • T.symm v) ?_ (T.symm.injective.injOn)) (hX _ _)
  intro x hx
  obtain ⟨hm,⟨r,hr⟩⟩ := mem_filter.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
  refine mem_filter.mpr ⟨by simpa using hy,r,?_⟩
  rw [hr,map_add,map_smul]

private lemma cap_stdDir {D : Finset V} (hD : DirCap D) (T : V ≃ₗ[ℝ] V)
    (hd : ∀ d∈D, (T d).2 ≠ 0) : Cap (D.image fun d ↦ stdDir (T d)) := by
  intro p v
  let k : P := if v=0 then (1,0) else (-v.2,v.1)
  have hk : k≠0 := by
    dsimp [k]; split_ifs with hv
    · norm_num
    · intro h; apply hv; apply Prod.ext (congrArg Prod.snd h); simpa using congrArg Prod.fst h
  have hkzero : k.1*v.1+k.2*v.2=0 := by by_cases hv : v=0 <;> simp [k,hv] <;> ring
  let l : V →ₗ[ℝ] ℝ := {
    toFun := fun d ↦ k.1*d.1.1+k.2*d.1.2-(k.1*p.1+k.2*p.2)*d.2
    map_add' := by intro x y; dsimp; ring
    map_smul' := by intro a x; dsimp; ring }
  have hl : l.comp T.toLinearMap ≠ 0 := by
    intro hh; apply hk
    have h₁ := LinearMap.congr_fun hh (T.symm ((1,0),0))
    have h₂ := LinearMap.congr_fun hh (T.symm ((0,1),0))
    apply Prod.ext
    · simpa [l] using h₁
    · simpa [l] using h₂
  let E := D.filter fun d ↦ l (T d)=0
  have he : ((D.image fun d ↦ stdDir (T d)).filter fun x ↦ ∃ r : ℝ, x=p+r • v) ⊆ E.image fun d ↦ stdDir (T d) := by
    intro x hx
    obtain ⟨hm,r,hr⟩ := mem_filter.mp hx
    obtain ⟨d,hdD,rfl⟩ := mem_image.mp hm
    refine mem_image.mpr ⟨d,mem_filter.mpr ⟨hdD,?_⟩,rfl⟩
    have he₁ := congrArg Prod.fst hr; have he₂ := congrArg Prod.snd hr
    change (T d).2⁻¹*(T d).1.1=p.1+r*v.1 at he₁
    change (T d).2⁻¹*(T d).1.2=p.2+r*v.2 at he₂
    field_simp [hd d hdD] at he₁ he₂
    change k.1*(T d).1.1+k.2*(T d).1.2-(k.1*p.1+k.2*p.2)*(T d).2=0
    linear_combination k.1*he₁+k.2*he₂+r*(T d).2*hkzero
  exact (card_le_card he).trans ((card_image_le ..).trans (hD _ hl))

private def shear (u r t : ℝ) : V ≃ₗ[ℝ] V where
  toFun d := ((d.1.1+t*d.1.2,d.1.2),d.2+r*(d.1.1+u*d.1.2))
  invFun d := ((d.1.1-t*d.1.2,d.1.2),d.2-r*(d.1.1-t*d.1.2+u*d.1.2))
  map_add' d e := by ext <;> dsimp <;> ring
  map_smul' a d := by ext <;> dsimp <;> ring
  left_inv d := by ext <;> dsimp <;> ring
  right_inv d := by ext <;> dsimp <;> ring

private theorem choose_nonzero_p (F : Finset P) : ∃ t : ℝ, ∀ d∈F, d≠0 → d.1+t*d.2 ≠ 0 := by
  obtain ⟨t,ht⟩ := (F.image fun d ↦ -d.1/d.2).exists_notMem
  refine ⟨t,?_⟩; intro d hd hn he
  by_cases hh : d.2=0
  · apply hn; apply Prod.ext _ hh; simpa [hh] using he
  · apply ht; exact mem_image.mpr ⟨d,hd,((eq_div_iff hh).mpr (by linarith only [he])).symm⟩

private lemma chart (F Y : Finset V) (hF : ∀ d∈F, d≠0) :
    ∃ T : V ≃ₗ[ℝ] V, (∀ d∈F, (T d).2≠0) ∧ Set.InjOn (fun x : V ↦ x.2) (Y.image T) ∧
    Set.InjOn (fun b : P ↦ b.1) (F.image fun d ↦ stdDir (T d)) := by
  let M := F ∪ ((Y×ˢY).image fun xy ↦ xy.1-xy.2)
  obtain ⟨u,hu⟩ := choose_nonzero_p (M.image Prod.fst)
  obtain ⟨r,hr⟩ := (M.image fun d ↦ -d.2/(d.1.1+u*d.1.2)).exists_notMem
  let j (d : V) := d.2+r*(d.1.1+u*d.1.2)
  have hj (d : V) (hd : d∈M) (hn : d≠0) : j d ≠0 := by
    intro he
    change d.2+r*(d.1.1+u*d.1.2)=0 at he
    by_cases h : d.1=0
    · apply hn; apply Prod.ext h; simpa [h] using he
    · apply hr; apply mem_image.mpr ⟨d,hd,((eq_div_iff (hu _ (mem_image_of_mem _ hd) h)).mpr (by linarith only [he])).symm⟩
  let B := F.image fun d ↦ (j d)⁻¹ • d.1
  obtain ⟨t,ht⟩ := choose_nonzero_p ((B×ˢB).image fun xy ↦ xy.1-xy.2)
  let T := shear u r t
  refine ⟨T,fun d hd ↦ hj d (mem_union_left _ hd) (hF d hd),?_,?_⟩
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    apply congrArg _; by_contra h
    have hm : a-b∈M := mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)
    apply hj _ hm (sub_ne_zero.mpr h)
    change j a=j b at he; dsimp [j] at he ⊢; linear_combination he
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    let aa := (j a)⁻¹ • a.1; let bb := (j b)⁻¹ • b.1
    have ha' : aa∈B := mem_image_of_mem _ ha; have hb' : bb∈B := mem_image_of_mem _ hb
    have hlin : aa.1+t*aa.2=bb.1+t*bb.2 := by
      change (j a)⁻¹*(a.1.1+t*a.1.2)=(j b)⁻¹*(b.1.1+t*b.1.2) at he
      dsimp [aa,bb]; linear_combination he
    have hab : aa=bb := by
      by_contra hn
      apply ht (aa-bb) (mem_image.mpr ⟨(aa,bb),mem_product.mpr ⟨ha',hb'⟩,rfl⟩) (sub_ne_zero.mpr hn)
      dsimp; linarith only [hlin]
    apply Prod.ext he
    change aa.2=bb.2; exact congrArg Prod.snd hab

/-- Any normal-chart subquadratic direction-graph bound holds for homogeneous direction tags. -/
theorem spatial_of (rh : RichHom P) (nd : NoDiff V) (ps : PlaneSparse) (K : ℕ) (hK : 0<K) :
    ∃ N, ∀ n ≥ N, ∀ X Y D : Finset V, X.card ≤ n → Y.card ≤ n → D.card ≤ n →
      Cap X → Cap Y → DirCap D → K*((X×ˢY).filter fun xy ↦ DirAdj D xy.1 xy.2).card<n^2 := by
  obtain ⟨N,h⟩ := sparse_normal_of rh nd ps K hK
  refine ⟨N,?_⟩; intro n hn X Y D hx hy hd hX hY hD
  let F := D.filter (·≠0)
  obtain ⟨T,ht,iy,ib⟩ := chart F Y (fun d hd ↦ (mem_filter.mp hd).2)
  let B := F.image fun d ↦ stdDir (T d)
  have hc : DirCap F := fun l hl ↦ (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hD l hl)
  have hh := h n hn (X.image T) (Y.image T) B ((card_image_le ..).trans hx) ((card_image_le ..).trans hy)
    ((card_image_le ..).trans ((card_filter_le ..).trans hd)) (cap_image hX T) (cap_image hY T) (cap_stdDir hc T ht) iy ib
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card_of_injOn (Prod.map T T) ?_ ((T.injective.prodMap T.injective).injOn))) hh
  rintro ⟨x,y⟩ hxy
  obtain ⟨hm,d,hdD,a,hd0,ha,he⟩ := mem_filter.mp hxy
  have hF : d ∈ F := mem_filter.mpr ⟨hdD,hd0⟩
  have he' : T x - T y = a • T d := by simpa only [map_sub,map_smul] using congrArg T he
  have ht' : (T x).2-(T y).2=a*(T d).2 := congrArg Prod.snd he'
  have hp' : (T x).1-(T y).1=a • (T d).1 := congrArg Prod.fst he'
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hm).1,mem_image_of_mem _ (mem_product.mp hm).2⟩,sub_ne_zero.mp (ht' ▸ mul_ne_zero ha (ht d hF)),?_⟩
  apply mem_image.mpr ⟨d,hF,?_⟩
  change stdDir (T d)=dir (T x) (T y)
  rw [dir,ht',hp',smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ ha,mul_one]; rfl

end Scene4
#print axioms Scene4.spatial_of
