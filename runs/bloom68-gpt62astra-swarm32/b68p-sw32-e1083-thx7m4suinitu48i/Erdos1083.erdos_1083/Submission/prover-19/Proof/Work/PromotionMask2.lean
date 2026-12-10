import Submission.Proof.Work.PolarClaims5

/-! .                                                 

                                                                                   
                                                                                     
                                                                                      
                                                                                      
                                                         
-/

namespace Erdos1083.PromotionMask2
open Finset PolarClaims5

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B : LinearMap.BilinForm ℝ V} {d e f g R r L K : ℕ}
  {X Y S : Finset (Space V)}

/-- .                                                                                
                                                      -/
def Packing (B : LinearMap.BilinForm ℝ V) (d a R L K : ℕ) (Z : Finset (Space V)) : Prop :=
  ∀ J : Finset (Space V), (∀ M ∈ J, MaxNull B d M ∧ Rich Z a R L M) →
    (∑ M ∈ J, (inside Z M).card) ≤ K * R ^ a

/-- .                                                                            
                                                                   -/
def Covered (B : LinearMap.BilinForm ℝ V) (d b R L : ℕ) (Y : Finset (Space V))
    (x y : Space V) : Prop := ∃ M, MaxNull B d M ∧ x ≤ M ∧ y ≤ M ∧ Rich Y b R L M

/-- .                                                                             
                                                                  -/
theorem covered_card_le (E : Finset (Space V × Space V))
    (hE : E ⊆ ordinary B d e f R L X Y) (hc : ∀ p ∈ E, Covered B d (d-f) R L Y p.1 p.2)
    (he : e < d) (pack : Packing B d (d-f) R L K Y) :
    E.card ≤ L*K*R^((d-e)+(d-f)-1) := by
  classical
  let w (p : E) := (hc p.1 p.2).choose
  have hw (p : E) : MaxNull B d (w p) ∧ p.val.1 ≤ w p ∧ p.val.2 ≤ w p ∧ Rich Y (d-f) R L (w p) :=
    (hc p.1 p.2).choose_spec
  let J := E.attach.image w
  have hJ (M : Space V) (hM : M ∈ J) : MaxNull B d M ∧ Rich Y (d-f) R L M ∧ ¬Rich X (d-e) R L M := by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hM
    obtain ⟨hn, h₁, h₂, hy⟩ := hw p
    exact ⟨hn, hy, fun hx => (mem_flags.mp (hE p.2)).2.2.2 ⟨w p, hn, h₁, h₂, hx, hy⟩⟩
  have hp := pack J fun M hM => ⟨(hJ M hM).1, (hJ M hM).2.1⟩
  let rect (M : Space V) := inside X M ×ˢ inside Y M
  have hsub : E ⊆ J.biUnion rect := by
    intro p h
    let q : E := ⟨p,h⟩
    obtain ⟨_, h₁, h₂, _⟩ := hw q
    obtain ⟨hx,hy,_⟩ := mem_flags.mp (hE h)
    exact mem_biUnion.mpr ⟨w q, mem_image.mpr ⟨q, mem_attach .., rfl⟩,
      mem_product.mpr ⟨mem_inside.mpr ⟨hx,h₁⟩, mem_inside.mpr ⟨hy,h₂⟩⟩⟩
  calc
    E.card ≤ (J.biUnion rect).card := card_le_card hsub
    _ ≤ ∑ M ∈ J, (rect M).card := card_biUnion_le
    _ ≤ ∑ M ∈ J, (L*R^(d-e-1)) * (inside Y M).card := by
      refine sum_le_sum fun M hM => ?_
      change (inside X M ×ˢ inside Y M).card ≤ _
      rw [card_product]
      exact Nat.mul_le_mul_right _ (le_of_not_gt (hJ M hM).2.2)
    _ = L*R^(d-e-1) * ∑ M ∈ J, (inside Y M).card := (mul_sum ..).symm
    _ ≤ L*R^(d-e-1) * (K * R^(d-f)) := Nat.mul_le_mul_left _ hp
    _ = L*K*R^((d-e)+(d-f)-1) := by
      have eqn : (d-e)+(d-f)-1 = (d-e-1)+(d-f) := by omega
      rw [eqn, pow_add]; ring

/-- .                                                                            
                                                          -/
theorem clean (E : Finset (Space V × Space V)) (hE : E ⊆ ordinary B d e f R L X Y)
    (he : e < d) (pack : Packing B d (d-f) R L K Y) :
    ∃ T ⊆ E, (∀ p ∈ T, ¬Covered B d (d-f) R L Y p.1 p.2) ∧
      E.card ≤ T.card + L*K*R^((d-e)+(d-f)-1) := by
  classical
  let T := E.filter fun p => ¬ Covered B d (d-f) R L Y p.1 p.2
  have hc (p) (hp : p ∈ E \ T) : Covered B d (d-f) R L Y p.1 p.2 := by
    obtain ⟨h, hn⟩ := mem_sdiff.mp hp
    exact not_not.mp fun hh => hn (mem_filter.mpr ⟨h, hh⟩)
  have h := covered_card_le (E \ T) ((sdiff_subset).trans hE) hc he pack
  have hsum := card_sdiff_add_card_eq_card (filter_subset (fun p => ¬ Covered B d (d-f) R L Y p.1 p.2) E)
  change (E \ T).card + T.card = E.card at hsum
  exact ⟨T, filter_subset .., fun _ h => (mem_filter.mp h).2, by omega⟩

/-- .                                                                                    
                                                                                   -/
theorem not_exempt {x z y : Space V} (hn : ¬Covered B d (d-f) R L Y x y)
    (h : x ≤ z) (hr : R ≤ r) : ¬ Exempt B d g f r L S Y z y := by
  rintro ⟨M, hm, h₁, h₂, _, hy⟩
  exact hn ⟨M, hm, h.trans h₁, h₂,
    lt_of_le_of_lt (Nat.mul_le_mul_left L (Nat.pow_le_pow_left hr _)) hy⟩

end Erdos1083.PromotionMask2
