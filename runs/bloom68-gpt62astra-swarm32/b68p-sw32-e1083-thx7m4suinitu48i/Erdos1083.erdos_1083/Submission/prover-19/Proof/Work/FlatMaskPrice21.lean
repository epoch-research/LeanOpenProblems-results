import Submission.Proof.Work.FlatCorePackages21
import Submission.Proof.Work.PolarClaims5

/-! .                                                   

                                                                            
                                                                         
                                                                        
                                                                              
-/

noncomputable section
namespace Erdos1083.FlatMaskPrice21
open Module Finset PolarClaims5 FlatCorePackages21
open scoped Classical

variable {V α σ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype σ]

/-- .                                                                     
                                                                              
                                                             -/
structure Scene (D E h f : ℕ) (X : Finset α) (Y : Finset (Space V)) (σ : Type*) [Fintype σ] where
  hh : 2 ≤ h
  coord : Fintype.card σ = h + f + 1
  A : V →ₗ[ℝ] Module.Dual ℝ (σ → ℝ)
  rankY : ∀ i : Y, finrank ℝ i.val = f+1
  pair : PairRank A (fun i : Y ↦ i.val)
  x : X → σ → ℝ
  P : Set (MvPolynomial σ ℝ)
  deg : ∀ p ∈ P, p.totalDegree ≤ D
  full : ∀ i : Y, ∀ z ∈ flat A i.val, ∀ p ∈ P, MvPolynomial.eval z p = 0
  tan : ∀ a, finrank ℝ (FlatDivisor.tangent P (x a)) ≤ h + 1
  cert : ∀ j : Fin ((h + 1) + 1) ↪ σ, ∃ p : MvPolynomial (Fin ((h + 1) + 1)) ℝ,
    p ≠ 0 ∧ p.totalDegree ≤ E ∧ ∀ z, (∀ q ∈ P, MvPolynomial.eval z q = 0) → MvPolynomial.eval (z ∘ j) p = 0

/-- .                                                                        -/
def through (Z : Finset (α × Space V)) (K : Space V) := Z.filter fun z ↦ K ≤ z.2

@[simp] theorem mem_through {Z : Finset (α × Space V)} {K : Space V} {z : α × Space V} :
    z ∈ through Z K ↔ z ∈ Z ∧ K ≤ z.2 := mem_filter

/-- .                                                                         
                                                                              
                                                           -/
theorem Scene.ledger {D E h f : ℕ} {X : Finset α} {Y : Finset (Space V)}
    (g : Scene D E h f X Y σ) (Z : Finset (α × Space V)) (hsub : Z ⊆ X ×ˢ Y)
    (hit : ∀ a : X, ∀ i : Y, (a.val,i.val) ∈ Z → g.x a ∈ flat g.A i.val) :
    ∃ Ks : Finset (Space V), Ks.card ≤ packageBound h f E ∧
      (∀ K ∈ Ks, finrank ℝ K = f ∧ ∃ U ∈ Y, K ≤ U) ∧
      Z.card ≤ X.card * D + ∑ K ∈ Ks, (through Z K).card := by
  classical
  let S (i : Y) := i.val
  obtain ⟨Ks, hnum, wk, hres, -⟩ := exists_core_packages D E h f g.hh g.coord g.A S
    Subtype.val_injective g.rankY g.pair g.x g.P g.deg g.full g.tan g.cert
  let N (a : X) := (noncore S Ks (neighbors g.A S (g.x a))).image (fun i : Y ↦ (a.val,i.val))
  have hN (a : X) : (N a).card ≤ D := card_image_le.trans (hres a)
  have cover : Z ⊆ X.attach.biUnion N ∪ Ks.biUnion (through Z) := by
    rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb⟩ := mem_product.mp (hsub hz)
    by_cases w : ∃ K ∈ Ks, K ≤ b
    · obtain ⟨K, hK, hbK⟩ := w
      exact mem_union_right _ (mem_biUnion.mpr ⟨K, hK, mem_through.mpr ⟨hz,hbK⟩⟩)
    · apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨⟨a,ha⟩, mem_attach _ _, mem_image.mpr ⟨⟨b,hb⟩, ?_,rfl⟩⟩
      exact mem_noncore.mpr ⟨mem_neighbors.mpr (hit ⟨a,ha⟩ ⟨b,hb⟩ hz),w⟩
  refine ⟨Ks,hnum,?_,?_⟩
  · intro K hK
    obtain ⟨hd,i,hi⟩ := wk K hK
    exact ⟨hd,i.val,i.prop,hi⟩
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le ..
    _ ≤ (∑ a ∈ X.attach, D) + ∑ K ∈ Ks, (through Z K).card :=
      Nat.add_le_add (card_biUnion_le.trans (sum_le_sum fun a _ ↦ hN a)) card_biUnion_le
    _ = _ := by simp

/-- .                                                                      
                                                                             -/
theorem Scene.price {D E h f : ℕ} {X : Finset α} {Y : Finset (Space V)}
    (g : Scene D E h f X Y σ) (Z : Finset (α × Space V)) (hsub : Z ⊆ X ×ˢ Y)
    (hit : ∀ a : X, ∀ i : Y, (a.val,i.val) ∈ Z → g.x a ∈ flat g.A i.val)
    {p C : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hx : (X.card : ℝ) ≤ p)
    (star : ∀ K : Space V, finrank ℝ K = f → (∃ U ∈ Y, K ≤ U) →
      ((through Z K).card : ℝ) ≤ C * p) :
    (Z.card : ℝ) ≤ (D + (packageBound h f E : ℝ)*C) * p := by
  obtain ⟨Ks,hn,hK,bound⟩ := g.ledger Z hsub hit
  calc
    _ ≤ (X.card * D : ℝ) + ∑ K ∈ Ks, ((through Z K).card:ℝ) := by exact_mod_cast bound
    _ ≤ p * D + ∑ _ ∈ Ks, C*p := add_le_add (mul_le_mul_of_nonneg_right hx (by positivity))
      (sum_le_sum fun K h ↦ star K (hK K h).1 (hK K h).2)
    _ = p*D + Ks.card * (C*p) := by simp
    _ ≤ p*D + (packageBound h f E : ℝ) * (C*p) := add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (mul_nonneg hC hp)) _
    _ = _ := by ring

/-- .                                                                                    -/
theorem size_le_price {X : Finset α} {a b R : ℕ} {ε : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hε : 0 ≤ ε) (h : X.card ≤ R^a) : (X.card : ℝ) ≤ price a b R ε := by
  have hn : (X.card : ℝ) ≤ (R:ℝ)^a := by exact_mod_cast h
  rw [← Real.rpow_natCast] at hn
  apply hn.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) ?_)
  have hl : a ≤ a+b-1 := by omega
  have hl' : (a:ℝ) ≤ ((a+b-1:ℕ):ℝ) := by exact_mod_cast hl
  linarith

end Erdos1083.FlatMaskPrice21
