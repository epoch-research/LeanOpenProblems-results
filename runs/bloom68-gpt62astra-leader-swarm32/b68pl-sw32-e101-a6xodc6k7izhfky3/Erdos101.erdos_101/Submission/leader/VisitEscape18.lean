import Submission.VisitSelect18
import Submission.EscapeFinish24

/-! Escape slot-dependent forbidden lists on a dense retained part of a real panel. -/

namespace Erdos101.VisitEscape18

/-- Escape of a single list per row label implies escape of independent lists for the
three slots. At a given label, avoid the union of the three candidate lists. -/
theorem esc_of_fixed_lists {T R X : Type*} {Good : T → Prop} {A : T → X} {row : T → Fin 3 → R}
    (escape : ∀ D : ℕ, ∀ bad : R → Finset X, (∀ v, (bad v).card ≤ D) →
      ∃ e, Good e ∧ ∀ s, A e ∉ bad (row e s)) :
    VisitSelect18.Escapable Good A row := by
  classical
  intro bad D hb
  let pooled (v : R) := Finset.univ.biUnion (fun s : Fin 3 => bad s v)
  have bound (v : R) : (pooled v).card ≤ 3 * D := by
    simpa only [pooled, Finset.card_univ, Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ (fun s : Fin 3 => bad s v) D (fun s _ => hb s v)
  obtain ⟨e, he, hout⟩ := escape (3 * D) pooled bound
  exact ⟨e, he, fun s hmem => hout s (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hmem⟩)⟩

open Filter MotionCommon24 HereditaryCut

/-- A full panel's realization and pair certificates give `Escapable` on `keep`.
`θ` may identify arbitrary limiting row IDs; only the static chart `χ` must be injective. -/
theorem escape_of_panel {I X Y α : Type*} {U : Ultrafilter I} {A R E : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] [∀ i, Nonempty (E i)]
    (H : Pts U A X) (a : ∀ i, E i → A i) (r : Fin 3 → ∀ i, E i → R i)
    (full keep : ∀ i, Finset (E i)) (p : ∀ i, A i ⊕ R i → P) (pkt : ∀ i, E i → Finset (A i ⊕ R i))
    {K C : ℕ} (hK : 0 < K) (hC : 0 < C) (n : I → ℕ)
    (hn : ∀ m, ∀ᶠ i in U, m ≤ Fintype.card (A i ⊕ R i))
    (size : ∀ᶠ i in U, Fintype.card (A i ⊕ R i) ≤ C * n i)
    (hd : ∀ᶠ i in U, keep i ⊆ full i ∧ (n i)^2 ≤ K * (keep i).card)
    (hreal : ∀ᶠ i in U, Function.Injective (p i) ∧ ((full i) : Set _).InjOn (pkt i) ∧
      ∀ e ∈ full i, (pkt i e).card = 4 ∧ (∀ s, Sum.inr (r s i e) ∈ pkt i e) ∧
        ∀ v ∈ pkt i e, ∀ w ∈ pkt i e, v ≠ w → ∀ z, z ∈ pkt i e ↔ RealPatch24.bracket (p i v) (p i w) (p i z) = 0)
    (hpair : ∀ᶠ i in U, ∀ s, ((full i) : Set _).InjOn (fun e => (a i e, (Sum.inr (r s i e) : A i ⊕ R i))))
    (χ : X → Y) (hχ : Function.Injective χ) (θ : (U : Filter I).Product R → α) :
    VisitSelect18.Escapable (fun e : ∀ i, E i => ∀ᶠ i in U, e i ∈ keep i)
      (fun e => χ (H.p (fun i => a i (e i)))) (fun e s => θ (ExternalPatch24.ID U (fun i => r s i (e i)))) :=
  esc_of_fixed_lists (RealPatch24.from_panel H a r full keep p pkt hK hC n hn size hd hreal hpair χ hχ θ)

end Erdos101.VisitEscape18
