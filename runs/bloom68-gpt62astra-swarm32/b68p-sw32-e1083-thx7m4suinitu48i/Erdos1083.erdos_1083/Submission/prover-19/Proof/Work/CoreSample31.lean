import Submission.Proof.Work.WeightPrice13
import Submission.Proof.Work.PolarCanonical5

/-! .                                                               

                                                                                
                                                                              
                                                                            
                                                         
-/

namespace Erdos1083.CoreSample31
open Finset PolarClaims5 GoodSample13 QuadraticMap
open Module (finrank)

/-- .                                                       -/
abbrev rowCard {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (Yq : Finset κ) (F : Finset (ι × κ)) (i : ι) : ℕ :=
  (Yq.filter fun j ↦ (i,j) ∈ F).card

/-- .                                                      -/
abbrev fiberCard {α ι : Type*} [DecidableEq ι] (Z : Finset α) (g : α → ι) (i : ι) : ℕ :=
  (Z.filter fun x ↦ g x = i).card

private theorem sum_rows {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (Yq : Finset κ) (F : Finset (ι × κ)) :
    ∑ i ∈ S, rowCard Yq F i = ((S ×ˢ Yq).filter (· ∈ F)).card := by
  simp only [rowCard, card_filter, sum_product]

/-- .                                                                            
                                                                              -/
theorem card_le_fiber_rows {α β ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (Z : Finset α) (Yold : Finset β)
    (g : α → ι) (q : β → κ) (Yq : Finset κ) (E : Finset (α × β)) (F : Finset (ι × κ))
    (hE : E ⊆ Z ×ˢ Yold) (hinj : Set.InjOn q (Yold : Set β)) (hY : Yold.image q ⊆ Yq)
    (hF : E.image (Prod.map g q) ⊆ F) :
    E.card ≤ ∑ i ∈ Z.image g, fiberCard Z g i * rowCard Yq F i := by
  have hm : Set.MapsTo (fun z : α × β ↦ g z.1) E (Z.image g) :=
    fun _ hz ↦ mem_image_of_mem g (mem_product.mp (hE hz)).1
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro i _
  rw [← card_product]
  apply card_le_card_of_injOn (Prod.map id q)
  · intro z hz
    obtain ⟨he,hi⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (hE he)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨hx,hi⟩,mem_filter.mpr ⟨hY (mem_image_of_mem q hy),?_⟩⟩
    rw [← hi]
    exact hF (mem_image_of_mem (Prod.map g q) he)
  · intro z hz w hw he
    exact Prod.ext (congrArg (Prod.fst : α × κ → α) he) (hinj (mem_product.mp (hE (mem_filter.mp hz).1)).2
      (mem_product.mp (hE (mem_filter.mp hw).1)).2 (congrArg (Prod.snd : α × κ → κ) he))

section Safe
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- .                                                                       
                                                                                    -/
abbrev BlueSafe (B : LinearMap.BilinForm ℝ W) (b R L : ℕ) (Yq : Finset (Space W))
    (F : Finset (Space W × Space W)) : Prop :=
  ∀ z ∈ F, Perp B z.1 z.2 ∧ ∀ M, MaxNull B b M → z.1 ≤ M → z.2 ≤ M → ¬Rich Yq b R L M

/-- .                                                                          -/
theorem mem_ordinary_of_blueSafe {B : LinearMap.BilinForm ℝ W} {b t R r L : ℕ}
    {S Yq : Finset (Space W)} {F : Finset (Space W × Space W)}
    (safe : BlueSafe B b R L Yq F) (hr : R ≤ r) {z : Space W × Space W}
    (hz : z ∈ F) (hx : z.1 ∈ S) (hy : z.2 ∈ Yq) : z ∈ ordinary B b t 0 r L S Yq := by
  obtain ⟨hp,hlight⟩ := safe z hz
  refine mem_flags.mpr ⟨hx,hy,hp,?_⟩
  rintro ⟨M,hM,hxM,hyM,_,hblue⟩
  apply hlight M hM hxM hyM
  exact lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.pow_le_pow_left hr (b-1))) hblue

private theorem good_up {Cn : ℕ → Space W → Prop} {b e R r : ℕ} {Y : Finset (Space W)}
    (hY : Good Cn b e R Y) (hr : R ≤ r) : Good Cn b e r Y :=
  ⟨hY.mem_carrier, hY.size.trans (Nat.pow_le_pow_left hr _), fun l a h J hJ ↦
    (hY.cap l a h J hJ).trans (Nat.pow_le_pow_left hr _)⟩

end Safe

variable {Cn : CanonicalSystem} {b t L : ℕ} {ε : ℝ}

/-- .                                                                         
                                                                  -/
theorem weighted_price_of_ordinary (ht : t < b) (lower : SplitClaim Cn b t 0 L ε) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (Q : QuadraticForm ℝ W), finrank ℝ W = 2*b+2 → sigPos Q = b+1 → sigNeg Q = b+1 →
      ∀ R : ℕ, 1 ≤ R → ∀ N : ℕ, N ≤ d → ∀ (Xq Yq : Finset (Space W)) (p : Space W → ℝ)
        (F : Finset (Space W × Space W)), WeightedGood (Cn (associated Q)) b t R 1 N Xq p →
        Good (Cn (associated Q)) b 0 R Yq →
        (∀ r, R ≤ r → ∀ S ⊆ Xq, Good (Cn (associated Q)) b t r S →
          ∀ z ∈ F, z.1 ∈ S → z ∈ ordinary (associated Q) b t 0 r L S Yq) →
        ∑ i ∈ Xq, p i * (rowCard Yq F i : ℝ) ≤ C * price (b-t) b R ε := by
  obtain ⟨K,hK,H⟩ := lower
  let u := radiusFactor 1 d (2*b+2)
  have hu : 0 < u := radiusFactor_pos ..
  let exp := (((b-t+b-1 : ℕ) : ℝ) + ε)
  refine ⟨2*K*(u:ℝ)^exp, by positivity, ?_⟩
  intro W _ _ _ Q hdim hp hn R hR N hN Xq Yq p F hX hY hord
  have hXd : WeightedGood (Cn (associated Q)) b t R 1 d Xq p :=
    { hX with raw_size := hX.raw_size.trans (Nat.pow_le_pow_right hR hN) }
  obtain ⟨S,hSX,hS,_,hm⟩ := select_good hR ht hXd (fun i ↦ (rowCard Yq F i : ℝ)) (fun _ _ ↦ by positivity)
  rw [hdim] at hS
  have hr := Nat.le_mul_of_pos_left R hu
  have hcount : ∑ i ∈ S, rowCard Yq F i ≤ (ordinary (associated Q) b t 0 (u*R) L S Yq).card := by
    rw [sum_rows]
    apply card_le_card
    intro z hz
    obtain ⟨hprod,hF⟩ := mem_filter.mp hz
    exact hord (u*R) hr S hSX hS z hF (mem_product.mp hprod).1
  have hrow : ∑ i ∈ S, (rowCard Yq F i : ℝ) ≤ ((ordinary (associated Q) b t 0 (u*R) L S Yq).card : ℝ) := by
    exact_mod_cast hcount
  have hchild := H W Q hdim hp hn (u*R) (hR.trans hr) S Yq hS (good_up hY hr)
  change _ ≤ K * (((u*R : ℕ) : ℝ)^exp) at hchild
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at hchild
  change _ ≤ 2*K*(u:ℝ)^exp*(R:ℝ)^exp
  linarith only [hm,hrow,hchild]

/-- .                                                                         
                                                  -/
theorem weighted_price (ht : t < b) (lower : SplitClaim Cn b t 0 L ε) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (Q : QuadraticForm ℝ W), finrank ℝ W = 2*b+2 → sigPos Q = b+1 → sigNeg Q = b+1 →
      ∀ R : ℕ, 1 ≤ R → ∀ N : ℕ, N ≤ d → ∀ (Xq Yq : Finset (Space W)) (p : Space W → ℝ)
        (F : Finset (Space W × Space W)), WeightedGood (Cn (associated Q)) b t R 1 N Xq p →
        Good (Cn (associated Q)) b 0 R Yq → F ⊆ Xq ×ˢ Yq → BlueSafe (associated Q) b R L Yq F →
        ∑ i ∈ Xq, p i * (rowCard Yq F i : ℝ) ≤ C * price (b-t) b R ε := by
  obtain ⟨C,hC,H⟩ := weighted_price_of_ordinary ht lower d
  refine ⟨C,hC,?_⟩
  intro W _ _ _ Q hdim hp hn R hR N hN Xq Yq p F hX hY hF safe
  apply H W Q hdim hp hn R hR N hN Xq Yq p F hX hY
  intro r hr S _ _ z hz hx
  exact mem_ordinary_of_blueSafe safe hr hz hx (mem_product.mp (hF hz)).2

universe u v

/-- .                                                                       
                                                                              
                                                                                    -/
theorem integral_price (ht : t < b) (lower : SplitClaim Cn b t 0 L ε) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (Q : QuadraticForm ℝ W), finrank ℝ W = 2*b+2 → sigPos Q = b+1 → sigNeg Q = b+1 →
      ∀ R : ℕ, 1 ≤ R → ∀ N : ℕ, N ≤ d → ∀ {α : Type u} {β : Type v} (Z : Finset α) (Yold : Finset β)
        (g : α → Space W) (q : β → Space W) (Yq : Finset (Space W)) (M : ℝ) (E : Finset (α × β)),
        0 < M → E ⊆ Z ×ˢ Yold → Set.InjOn q (Yold : Set β) → Yold.image q ⊆ Yq →
        WeightedGood (Cn (associated Q)) b t R 1 N (Z.image g) (fun i ↦ (fiberCard Z g i : ℝ)/M) →
        Good (Cn (associated Q)) b 0 R Yq → BlueSafe (associated Q) b R L Yq (E.image (Prod.map g q)) →
        (E.card : ℝ) ≤ M * C * price (b-t) b R ε := by
  obtain ⟨C,hC,H⟩ := weighted_price ht lower d
  refine ⟨C,hC,?_⟩
  intro W _ _ _ Q hdim hp hn R hR N hN α β Z Yold g q Yq M E hM hE hinj hYq hX hY safe
  let F := E.image (Prod.map g q)
  have hF : F ⊆ Z.image g ×ˢ Yq := by
    rintro _ hz
    obtain ⟨z,he,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (hE he)
    exact mem_product.mpr ⟨mem_image_of_mem g hx,hYq (mem_image_of_mem q hy)⟩
  have hw := H W Q hdim hp hn R hR N hN (Z.image g) Yq _ F hX hY hF safe
  have hc := card_le_fiber_rows Z Yold g q Yq E F hE hinj hYq Subset.rfl
  calc
    (E.card : ℝ) ≤ ∑ i ∈ Z.image g, (fiberCard Z g i : ℝ) * (rowCard Yq F i : ℝ) := by exact_mod_cast hc
    _ = M * ∑ i ∈ Z.image g, ((fiberCard Z g i : ℝ)/M) * (rowCard Yq F i : ℝ) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; field_simp
    _ ≤ M * (C * price (b-t) b R ε) := mul_le_mul_of_nonneg_left hw hM.le
    _ = _ := (mul_assoc ..).symm

end Erdos1083.CoreSample31
