import Submission.Proof.DelMeso18
import Submission.Proof.CapFrom19
/-! One precision for every book at fixed density. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Brun18.DelMeso.Book
open Finset MesoVar
noncomputable section
variable {ι κ β : Type*} [DecidableEq β]
theorem abundant_uniform (α : ℝ) (hα : 0<α) (hα1 : α≤1) : ∃s : ℕ, ∀a : Book ι κ β,
    ∀(A b width : ℕ) (S : Finset ℕ) (E : Finset β) (B H : Finset (ℕ×β)) (θ : ℝ),
    0≤θ → 2≤b → (∀p∈S,p.Prime ∧ p≤b) → (∀q∈a.pool,q.Prime) → Disjoint S a.pool →
    256≤α*mass a.pool → 1600*cost b s*((a.pool.card:ℝ)+1)^2 ≤ α*((A:ℝ)*vol S recp) →
    a.Ranges A b width → B⊆survivors A A S ×ˢ E → a.Detects B → a.Certifies A S E B H θ →
    9*width*a.tests.card*θ ≤ α/16 →
    a.cloudCost ≤ (α/16)*(survivors A A S).card*E.card*mass a.pool →
    α*(survivors A A S).card*E.card ≤ B.card →
    (α/2)*(survivors A A S).card*E.card ≤ (B∩H).card := by
  obtain ⟨s,hs⟩ := relative (α/8) (by positivity) (by linarith)
  refine ⟨s,?_⟩
  intro a A b width S E B H θ hθ hb hS hQ hSQ hμ hc hr hB hD hH hlight hcloud hpop
  let D := survivors A A S
  let μ := mass a.pool
  have hμ' : 0<μ := by
    by_contra! hh; linarith only [hμ,mul_nonpos_of_nonneg_of_nonpos hα.le hh]
  have hlow := hs A A b S a.pool (by omega) hS hQ hSQ (by linarith) (by linarith)
  rw [←card_sparse,←card_survivors] at hlow
  have h := a.residual A b width S E B H θ hθ hb hS hr hB hD hH
  have hcs : ((B\H).card:ℝ)+(B∩H).card=B.card := by exact_mod_cast card_sdiff_add_card_inter B H
  let M := (D.card:ℝ)*E.card
  have hV : 9*(width:ℝ)*a.tests.card*θ*D.card*E.card*μ ≤ (α/16)*M*μ := calc
    _ = (9*(width:ℝ)*a.tests.card*θ)*(M*μ) := by dsimp only [M]; ring
    _ ≤ (α/16)*(M*μ) := by apply mul_le_mul_of_nonneg_right hlight; dsimp only [M]; positivity
    _ = _ := by ring
  have hU : ((B\H).card:ℝ)≤α/2*M := by
    apply le_of_mul_le_mul_right _ hμ'
    change μ/2*(_-_)≤_+_ at h
    change ((sparse A A S a.pool).card:ℝ)≤α/8*D.card at hlow
    change a.cloudCost≤α/16*D.card*E.card*μ at hcloud
    dsimp only [M] at hV ⊢
    change (α/2*((D.card:ℝ)*E.card))*μ ≥ _
    have hm : 0≤α*D.card*E.card*μ := by positivity
    linarith only [h,hcloud,hV, mul_le_mul_of_nonneg_right hlow (mul_nonneg (Nat.cast_nonneg (α:=ℝ) E.card) hμ'.le), hm]
  change α*D.card*E.card ≤ B.card at hpop
  change α/2*D.card*E.card ≤ (B∩H).card
  dsimp only [M] at hU; linarith only [hU,hpop,hcs]


theorem one_host_uniform (α : ℝ) (hα : 0<α) (hα1 : α≤1) : ∃s : ℕ, ∀a : Book ι κ ℕ,
    ∀(A b width g : ℕ) (S E : Finset ℕ) (C : ℕ→ℤ) (L : Finset Form) (B : Finset (ℕ×ℕ)) (θ : ℝ),
    0≤θ → 2≤b → (∀p∈S,p.Prime ∧ p≤b) → (∀q∈a.pool,q.Prime) → Disjoint S a.pool →
    256≤α*mass a.pool → 1600*cost b s*((a.pool.card:ℝ)+1)^2 ≤ α*((A:ℝ)*vol S recp) →
    a.Ranges A b width → B⊆survivors A A S ×ˢ E → a.Detects B → a.HasLines A g S E C L θ →
    Compatible C → (∀f∈L,0<f.1) →
    9*width*a.tests.card*θ ≤ α/16 →
    a.cloudCost ≤ (α/16)*(survivors A A S).card*E.card*mass a.pool →
    (obstruction L a.pool).card*(((survivors A A S).card:ℝ)+E.card) ≤ (α/4)*(survivors A A S).card*E.card →
    0<(survivors A A S).card*E.card → α*(survivors A A S).card*E.card ≤ B.card →
    ∃h∈L.image ratio, (α/4)^2*(survivors A A S).card*E.card ≤ (hosted C L a.pool B h).card := by
  obtain ⟨s,hs⟩ := abundant_uniform (ι:=ι) (κ:=κ) (β:=ℕ) α hα hα1
  refine ⟨s,?_⟩
  intro a A b width g S E C L B θ hθ hb hS hQ hSQ hm hc hr hB hD hLines hC hL hlight hCloud hObs hM hpop
  let Y := (L.image ratio).biUnion (hosted C L a.pool B)
  have h := hs a A b width S E B Y θ hθ hb hS hQ hSQ hm hc hr hB hD
    (a.certifies_hosted A b width g S E C hC L θ B hr hLines) hlight hCloud hpop
  have hup : ((B∩Y).card:ℝ)≤Y.card := by exact_mod_cast card_le_card (inter_subset_right (s₁:=B) (s₂:=Y))
  apply dominant_host C L hL a.pool (fun q h ↦ (hQ q h).pos) (survivors A A S) E B hB (α/4) (by positivity) hM
  change _ ≤ (Y.card:ℝ)
  linarith only [h,hup,hObs]

end
end Brun18.DelMeso.Book
#print axioms Brun18.DelMeso.Book.one_host_uniform
