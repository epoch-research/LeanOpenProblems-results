import Submission.Proof.PlaceOrderChart
/-! # Physical tag collisions: fixed menus and additive cells -/
namespace PlaceOrder
set_option backward.isDefEq.respectTransparency false
noncomputable section
open SecantZoom Finset
open scoped Classical
variable {I : Type*} {T : Table}

theorem recover_pair {z : ℂ → I} {i j : Fin 3} (v : ℂ → ℂ → I)
    (read : ∀ f ∈ T.sites, ∀ g ∈ T.sites, z f=z g → z f=v (T.w f i) (T.w g j)) : Exposure T z i j 1 :=
  expose_by _ _ (fun p q => ⟨{v p q},by simp,fun f hf g hg a b e => mem_singleton.mpr (a ▸ b ▸ read f hf g hg e)⟩)

/-- A bounded menu of actual tags when two slots independently identify the
same key. The complementary charge uses pair-codegree and *disjoint* fibers. -/
theorem fixed_menu (T : Table) (z l r : ℂ → I) {i j : Fin 3} (ij : i≠j)
    (hl : ∀ h ∈ T.sites, z h=l (T.w h i)) (hr : ∀ h ∈ T.sites, z h=r (T.w h j))
    {δ : ℝ} (hd : 0<δ) : ∃ M : Finset I, (M.card:ℝ) ≤ 1/δ ∧
      ((T.sites.filter (fun h => z h ∉ M)).card:ℝ) ≤ 2*δ*(size T)^2 := by
  let U := cells T z; let A u := T.pins.filter (fun p => l p=u); let B u := T.pins.filter (fun p => r p=u)
  let M := U.filter (fun u => δ*size T ≤ (A u).card)
  have sum_le (k : ℂ → I) (U : Finset I) : ∑ u ∈ U, (T.pins.filter (fun p => k p=u)).card ≤ T.pins.card := by
    rw [sum_card_fiberwise_eq_card_filter T.pins U k]; exact card_filter_le ..
  by_cases pos : 0<size T
  · refine ⟨M,?_,?_⟩
    · have h := sum_le_sum (s:=M) (fun u (hu:u∈M) => (mem_filter.mp hu).2); rw [sum_const,nsmul_eq_mul] at h
      have sm : ∑ u ∈ M, ((A u).card:ℝ) ≤ size T := by exact_mod_cast sum_le l M
      apply (le_div_iff₀ hd).mpr; apply le_of_mul_le_mul_right (a:=size T) _ pos; linarith only [h,sm]
    · let S := T.sites.filter (fun h => z h∉M)
      have toU : Set.MapsTo z S ((U \ M : Finset I):Set I) := fun h hh => mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_filter.mp hh).1,(mem_filter.mp hh).2⟩
      have q u (hu : u∈U \ M) : ((S.filter (fun h => z h=u)).card:ℝ) ≤ 2*δ*size T*(B u).card := by
        have small : ((A u).card:ℝ) ≤ δ*size T := le_of_not_ge (fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,h⟩))
        let F := S.filter (fun h => z h=u); have fs : F ⊆ T.sites := (filter_subset ..).trans (filter_subset ..)
        have incl (i : Fin 3) (k : ℂ → I) (he : ∀ h ∈ T.sites, z h=k (T.w h i)) : role T F i ⊆ T.pins.filter (fun p => k p=u) := by
          intro p hp; obtain ⟨h,hh,rfl⟩ := mem_image.mp hp; exact mem_filter.mpr ⟨T.pin_mem h (fs hh) _,(he h (fs hh)).symm.trans (mem_filter.mp hh).2⟩
        have a := (Nat.cast_le.mpr (card_le_card (incl i l hl)) : ((role T F i).card:ℝ) ≤ (A u).card)
        have b := (Nat.cast_le.mpr (card_le_card (incl j r hr)) : ((role T F j).card:ℝ) ≤ (B u).card)
        nlinarith only [marks_pair T fs ij,mul_le_mul (a.trans small) b (Nat.cast_nonneg _) (mul_nonneg hd.le pos.le)]
      change (S.card:ℝ) ≤ _; rw [card_eq_sum_card_fiberwise toU,Nat.cast_sum]; apply (sum_le_sum q).trans
      rw [← mul_sum]; have h : ∑ u ∈ U \ M, ((B u).card:ℝ) ≤ size T := by exact_mod_cast sum_le r (U \ M)
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤2*δ*size T by positivity)]
  · have hp : T.pins.card=0 := Nat.eq_zero_of_not_pos (by exact_mod_cast pos)
    have hs := T.sites_le; rw [hp] at hs; have zz : T.sites=∅ := card_eq_zero.mp (by simpa using hs)
    exact ⟨∅,by simp [hd.le],by simp [zz,size,hp]⟩

/-- Budget form of fixed-menu localization. -/
theorem menu_bill (T : Table) (z l r : ℂ → I) {i j : Fin 3} (ij : i≠j)
    (hl : ∀ h ∈ T.sites, z h=l (T.w h i)) (hr : ∀ h ∈ T.sites, z h=r (T.w h j))
    {δ M : ℝ} (hd : 0<δ) (hM : 0≤M) (cap : ∀ u, ((fiber T z u).card:ℝ) ≤ M) :
    mass T ≤ 2*δ*(size T)^2+M/δ := by
  obtain ⟨U,hu,off⟩ := fixed_menu T z l r ij hl hr hd
  have eq := card_filter_add_card_filter_not (s:=T.sites) (fun h => z h ∈ U)
  let S := T.sites.filter (fun h => z h∈U); have lands : Set.MapsTo z S U := fun h hh => (mem_filter.mp hh).2
  have ins : (S.card:ℝ) ≤ M/δ := by
    rw [card_eq_sum_card_fiberwise lands,Nat.cast_sum]; have le := sum_le_sum (s:=U) (g:=fun _ => M) (fun u _ => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset ..))) : ((S.filter (fun h => z h=u)).card:ℝ) ≤ (fiber T z u).card).trans (cap u))
    rw [sum_const,nsmul_eq_mul] at le; exact le.trans ((mul_le_mul_of_nonneg_right hu hM).trans_eq (by ring))
  have eq' : (S.card:ℝ)+((T.sites.filter (fun h => ¬ z h∈U)).card:ℝ)=mass T := by exact_mod_cast eq
  linarith

theorem cells_embed {J : Type*} {z : ℂ → I} (e : I → J) (he : Function.Injective e) : (cells T (e ∘ z)).card=(cells T z).card := by rw [cells,image_comp,card_image_of_injective _ he]; rfl

def AdditiveCells (P : Table → Prop) (T : Table) := ∃ (X Y s : ℂ → ℤ),
  (∀ h ∈ T.sites, X (T.w h 2)=Y (T.w h 0)+s (T.w h 1)) ∧
  let z h := (X (T.w h 2),Y (T.w h 0))
  ∀ u ∈ cells T z, P (T.restrict (fiber T z u) (fiber_sub ..))

/-- Each pair determines the additive cell even though it need not determine
any of the three physical pins. -/
theorem additive_exposure (T : Table) (x y s : ℂ → ℤ) (eq : ∀ h∈T.sites, x (T.w h 2)=y (T.w h 0)+s (T.w h 1)) :
    let z h := (x (T.w h 2),y (T.w h 0))
    Exposure T z 0 1 1 ∧ Exposure T z 0 2 1 ∧ Exposure T z 1 2 1 := by
  let z h := (x (T.w h 2),y (T.w h 0)); change Exposure T z 0 1 1 ∧ Exposure T z 0 2 1 ∧ Exposure T z 1 2 1
  refine ⟨recover_pair (fun a b => (y a+s b,y a)) ?_,recover_pair (fun a c => (x c,y a)) ?_,recover_pair (fun b c => (x c,x c-s b)) ?_⟩
  · intro f hf g hg h; have ex := congrArg Prod.fst h; have ey := congrArg Prod.snd h; have eg := eq g hg
    apply Prod.ext
    · dsimp [z] at ex ey ⊢; omega
    · rfl
  · intro f hf g hg h; apply Prod.ext
    · have ex := congrArg Prod.fst h; exact ex
    · rfl
  · intro f hf g hg h; have ex := congrArg Prod.fst h; apply Prod.ext
    · exact ex
    · dsimp [z] at ex ⊢; have := eq f hf; omega
theorem additive_budget (T : Table) (x y s : ℂ → ℤ) (eq : ∀ h∈T.sites, x (T.w h 2)=y (T.w h 0)+s (T.w h 1)) :
    let z h := (x (T.w h 2),y (T.w h 0))
    ∑ u ∈ cells T z, (lists T (fiber T z u)).W ≤ (lists T T.sites).W := by
  have h := additive_exposure T x y s eq; simpa [rt] using exposure_holder T _ h.1 h.2.1 h.2.2

/-- Hereditary additive-cell composition. No injectivity of any of `X,Y,s`.
Small-cell representatives are *sites*, with the injective pair `(X,Y)`;
their middle graph is `y=x-s`. -/
theorem additive_cells {P} (chart : Chart) (H : Law P) : Law (AdditiveCells P) := by
  apply split_law H.relative 1; intro η he; obtain ⟨K,hK,occ⟩ := occupied.{0} chart he
  refine ⟨K,hK,fun T ⟨x,y,s,eq,cert⟩ => ?_⟩; let z h := (x (T.w h 2),y (T.w h 0)); let cv (u : ℤ × ℤ) : Point ℂ := (u.1,u.2)
  have h := additive_exposure T x y s eq
  refine ⟨ℤ × ℤ,z,h.1,h.2.1,h.2.2,cert,?_⟩
  · have inj : Function.Injective cv := fun _ _ e => Prod.ext (Int.cast_injective (α:=ℂ) (congrArg Prod.fst e)) (Int.cast_injective (α:=ℂ) (congrArg Prod.snd e))
    have cost := occ (k:=ℂ) T (fun p => ⟨false,0,y p⟩) (fun p => ⟨false,1,-(s p:ℂ)⟩) (fun p => (x p:ℂ)) (cv ∘ z) (fun h hh => by
      refine ⟨by simp [Profile.On,cv,z],?_,rfl⟩; simp [Profile.On,cv,z,eq h hh] )
    rwa [cells_embed cv inj] at cost
end
end PlaceOrder
