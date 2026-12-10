import Submission.StaticPairSupport

/-! # Original and conjugate unary menu coordinates
The products-of-discriminants branch generates a unary menu at the two
quadratic conjugates. This file connects the menu literally to `PairedSupport`
without needing a separate geometric ``type 3'' assumption in centered coordinates.
-/
noncomputable section
open Finset MvPolynomial
namespace Erdos104.PairedSupport
open ReflectedCarriers CarrierBridge
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {I B C : Type*}

/-- The uncentered menu actually observed by the polynomial obstruction. -/
def observed (r : Partner) (z w z' w' : L) : L := match r with
  | .actual => w
  | .reflected => w'
  | .corrected => w'+4/(z-z')

/-- The centered form used in `partners` agrees at the original point, and its
reflection in the midpoint gives exactly the same menu at the conjugated point. -/
theorem observed_pair [CharZero L] (r : Partner) (σ : L ≃+* L) (s z z' : L) (hs : z+z'=s) :
    let x : Fin 2 → L := ![z, mate σ (σ s) (s/2) 2 r z]
    x = ![z,observed r z (σ z) z' (σ z')] ∧
    ![s,σ s]-x = ![z',observed r z' (σ z') z (σ z)] := by
  have hfrac : (2:L)/(z-s/2) = 4/(z-z') := by
    have h : z-s/2=(z-z')/2 := by rw [←hs]; ring
    rw [h,div_div_eq_mul_div]; norm_num
  have hswap : (4:L)/(z'-z) = -(4/(z-z')) := by rw [← neg_sub z z',div_neg]
  let x : Fin 2 → L := ![z,mate σ (σ s) (s/2) 2 r z]
  have hx : x = ![z,observed r z (σ z) z' (σ z')] := by
    ext i; fin_cases i
    · rfl
    · change mate σ (σ s) (s/2) 2 r z = observed r z (σ z) z' (σ z')
      have hsum : σ s = σ z + σ z' := by rw [←hs,map_add]
      cases r <;> simp [mate,observed,hfrac,hsum]
  refine ⟨hx,?_⟩
  change ![s,σ s]-x = _
  rw [hx]
  ext i; fin_cases i
  · change s-z=z'; rw [←hs]; ring
  · change σ s-observed r z (σ z) z' (σ z') = observed r z' (σ z') z (σ z)
    cases r <;> simp [observed,←hs,map_add,hswap] <;> ring

theorem conjugate_nonbase (σ₀ : k ≃+* k) (σ : L ≃+* L) (hσ : Function.Involutive σ)
    (compat : ∀ x, algebraMap k L (σ₀ x)=σ (algebraMap k L x))
    {s : L} (hs : s ∉ Set.range (algebraMap k L)) : σ s ∉ Set.range (algebraMap k L) := by
  rintro ⟨v,hv⟩
  exact hs ⟨σ₀ v,(compat v).trans <| (congrArg σ hv).trans (hσ s)⟩

/-- Direct moving-midpoint theorem for unary polynomials and their *uncentered*
menus, at a single actual placement, with one common midpoint sum. -/
theorem moving_observed [DecidableEq k] [DecidableEq B] [DecidableEq C] [CharZero L] [IsAlgClosed k]
    (E : Finset I) (A : I → Fin 2 → k) (b : I → B) (c : I → C) (x x' : B → L) (y y' : C → L)
    (σ₀ : k ≃+* k) (σ : L ≃+* L) (hσ : Function.Involutive σ)
    (compat : ∀ x, algebraMap k L (σ₀ x)=σ (algebraMap k L x))
    (s : L) (hs : s∉Set.range (algebraMap k L)) (t₁ t₂ : Partner)
    (har : ∀ i∈E, algebraMap k L (A i 1)=σ (algebraMap k L (A i 0)))
    (hx : Set.InjOn x ↑(E.image b)) (hy : Set.InjOn y ↑(E.image c))
    (hsb : ∀ i∈E, x (b i) + x' (b i) = s) (hsc : ∀ i∈E, y (c i) + y' (c i)=s)
    (hvb : ∀ i∈E, x (b i)≠x' (b i)) (hvc : ∀ i∈E, y (c i)≠y' (c i))
    {D : ℕ} (u : B → Entry k D) (w : C → Entry k D) (hD : 2≤D)
    {n J κ r : ℕ} (hJ : 0<J) (hκ : 0<κ) (hr : r=2*J*κ) (hbig : 4*r^2*D^2<n)
    (ha : (E.image A).card≤n) (hb : (E.image b).card≤n) (hc : (E.image c).card≤n) (hd : n^2≤J*E.card)
    (hmem : ∀ e∈E, eval (A e) (u (b e)).val=0 ∧ eval (A e) (w (c e)).val=0)
    (hab : ∀ a b₀, (E.filter (fun i => A i=a ∧ b i=b₀)).card≤κ)
    (hac : ∀ a c₀, (E.filter (fun i => A i=a ∧ c i=c₀)).card≤κ)
    (hpair : let Z := fun z z' t => ![z,observed t z (σ z) z' (σ z')];
      ∀ i∈E, eval₂ (algebraMap k L) (Z (x (b i)) (x' (b i)) t₁) (u (b i)).val=0 ∧
        eval₂ (algebraMap k L) (Z (x' (b i)) (x (b i)) t₁) (u (b i)).val=0 ∧
        eval₂ (algebraMap k L) (Z (y (c i)) (y' (c i)) t₂) (w (c i)).val=0) :
    ∃ W ⊆ E, n^2≤8*J*r*W.card ∧ Supported W σ (fun i => algebraMap k L (A i 0)) (x ∘ b) (y ∘ c) := by
  have hnc : ∀ j : Fin 2, ![s,σ s] j∉Set.range (algebraMap k L) := by
    intro j; fin_cases j
    · exact hs
    · exact conjugate_nonbase σ₀ σ hσ compat hs
  refine moving E A b c x y σ hσ ![s,σ s] hnc (s/2) 2 (by norm_num) t₁ t₂ har hx hy ?_ ?_ u w hD hJ hκ hr hbig ha hb hc hd hmem hab hac ?_
  · intro i hi h
    apply hvb i hi
    linear_combination 2*h - hsb i hi
  · intro i hi h
    apply hvc i hi
    linear_combination 2*h - hsc i hi
  · dsimp only
    intro i hi
    have h1 := observed_pair t₁ σ s _ _ (hsb i hi)
    have h2 := observed_pair t₂ σ s _ _ (hsc i hi)
    dsimp only at h1 h2 ⊢
    rw [show ![s,σ s] 1=σ s from rfl]
    rw [h1.2,h1.1,h2.1]
    exact hpair i hi

end Erdos104.PairedSupport
