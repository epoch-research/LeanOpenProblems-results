import Submission.F96BadLabels

/-! Independent consumers. The assumed physical sparsity rule below is indexed by
literal true centers, not by an extended graph or by an unknown completion relation. -/

namespace F96BadLabelsCheck
open Erdos104.F96BadLabels Erdos104.F96Cleanup Erdos104.F96Cleanup.Stars Erdos104.PinTable
open Finset Function
noncomputable section
open Classical in
attribute [local instance] propDecidable

def UnitStar (a b c q : ℂ) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧ (dist q a = 1 ∧ dist q b = 1 ∧ dist q c = 1)

def CenterRule (n T : ℕ) : Prop :=
  ∀ (Q : Finset ℂ) (a b c r : Q → ℂ) (x : ℂ → ℂ),
    (univ.image a).card ≤ n → (univ.image b).card ≤ n → (univ.image c).card ≤ n →
    (univ.image (x ∘ c)).card ≤ n → Set.InjOn x (univ.image c) → Injective r →
    (∀ q, x (c q) ≠ c q ∧ r q = a q+b q-q.val ∧ r q ≠ q.val ∧
      UnitStar (a q) (b q) (c q) q.val ∧ UnitStar (a q) (b q) (x (c q)) (r q)) → Q.card ≤ T

variable {E : Type*} {D : Stars E}

theorem from_center_rule {n T : ℕ} (ha : (D.es.image D.a).card ≤ n) (hb : (D.es.image D.b).card ≤ n)
    (hc : D.labels.card ≤ n) (rule : CenterRule n T) : InjTwinCap D T := by
  classical
  intro H x P hir
  let Q := H.image D.q
  have hex (p : Q) : ∃ e ∈ H, D.q e = p.val := mem_image.mp p.property
  choose e mem center using hex
  have sub (f : E → ℂ) : univ.image (f ∘ e) ⊆ H.image f := by
    intro v hv; obtain ⟨p,_,hh⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨e p,mem p,hh⟩
  have role (f : E → ℂ) : (univ.image (f ∘ e)).card ≤ (D.es.image f).card :=
    card_le_card ((sub f).trans (image_subset_image P.sub))
  have hc' := (role D.c).trans hc
  have qcard := card_image_of_injOn P.true_inj
  change Q.card = H.card at qcard
  rw [← qcard]
  apply rule Q (D.a ∘ e) (D.b ∘ e) (D.c ∘ e) (D.q' ∘ e) x ((role _).trans ha) ((role _).trans hb) hc'
  · rw [← image_image]; exact card_image_le.trans hc'
  · exact P.matched.mono (sub _)
  · intro p q heq
    apply Subtype.ext
    exact (center p).symm.trans ((congrArg D.q (hir (mem p) (mem q) heq)).trans (center q))
  · intro p
    dsimp only [comp_apply]
    rw [← center p]
    have bar := P.six_bars (mem p)
    exact ⟨P.moved _ (mem p),P.opposite _ (mem p),(P.distinct _ (mem p)).symm,
      ⟨distinct_sites (P.genuine _ (mem p)),bar.1⟩,⟨distinct_sites (P.twin _ (mem p)),bar.2⟩⟩

end
end F96BadLabelsCheck
