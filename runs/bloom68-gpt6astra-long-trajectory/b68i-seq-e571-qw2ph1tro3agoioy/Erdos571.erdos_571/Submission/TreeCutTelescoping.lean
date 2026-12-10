import Submission.TreeCutCounting

/-!
# Actual-source telescoping, with arbitrary bounded payloads

All principal terms in a chain are events on ONE final source assignment.
Recorded output maps may change between steps. The final event vanishes by
physical freeness of the actual forbidden rooted power, independently of the
sampling source. The initial connected marginal costs just ONE full-source
collision allowance. No folded source is replaced by an ordinary parent law.

The chain interface exposes, rather than assumes away, each geometric
one-step loss inclusion and its error estimate. `actual_source_selected_error`
below supplies the error estimate from physical cut tests and ordinary
connected-subtree tails.
-/

noncomputable section
open scoped Classical

namespace Erdos571.TreeCut
open Finset SimpleGraph StationaryTree RootedPacking

section Finite
variable {Ω : Type*} [Fintype Ω]

/-- A common `[0,1]` payload stays in both principal terms, but may be discarded
in upper bounds on errors. -/
def payloadMass (w p : Ω → ℝ) (E : Ω → Prop) : ℝ := eventMass (fun x => w x * p x) E

lemma payloadMass_le (w p : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, p x ≤ 1)
    (E : Ω → Prop) : payloadMass w p E ≤ eventMass w E := by
  unfold payloadMass eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases he : E x
  · simp only [if_pos he]
    simpa using mul_le_mul_of_nonneg_left (hp x) (hw x)
  · simp [he]

lemma payload_step (w p : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (I A B L : Ω → Prop)
    (hloss : ∀ x, I x → A x → ¬B x → L x) :
    payloadMass w p (fun x => I x ∧ A x) ≤
      payloadMass w p (fun x => I x ∧ B x) + eventMass w L := by
  have hwp : ∀ x, 0 ≤ w x * p x := fun x => mul_nonneg (hw x) (hp x).1
  calc
    _ ≤ eventMass (fun x => w x*p x) (fun x => (I x ∧ B x) ∨ L x) := by
      apply eventMass_mono hwp
      intro x hx
      by_cases hb : B x
      · exact Or.inl ⟨hx.1, hb⟩
      · exact Or.inr (hloss x hx.1 hx.2 hb)
    _ ≤ payloadMass w p (fun x => I x ∧ B x) + payloadMass w p L :=
      eventMass_or_le hwp _ _
    _ ≤ _ := add_le_add le_rfl (payloadMass_le w p hw (fun x => (hp x).2) L)

lemma telescope_real (M ε : ℕ → ℝ) (k : ℕ)
    (hstep : ∀ j < k, M j ≤ M (j+1) + ε j) :
    M 0 ≤ M k + ∑ j ∈ Finset.range k, ε j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (fun j hj => hstep j (by omega))
    have hk := hstep k (by omega)
    rw [Finset.sum_range_succ]
    linarith

/-- Telescoping on one finite sample space, retaining all avoidance conditions. -/
theorem payload_chain_bound (w p : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (I : Ω → Prop)
    (E L : ℕ → Ω → Prop) (ε : ℕ → ℝ) (k : ℕ)
    (hloss : ∀ j < k, ∀ x, I x → E j x → ¬E (j+1) x → L j x)
    (herr : ∀ j < k, eventMass w (L j) ≤ ε j) :
    payloadMass w p (fun x => I x ∧ E 0 x) ≤
      payloadMass w p (fun x => I x ∧ E k x) + ∑ j ∈ Finset.range k, ε j := by
  apply telescope_real (fun j => payloadMass w p (fun x => I x ∧ E j x)) ε k
  intro j hj
  exact (payload_step w p hw hp I (E j) (E (j+1)) (L j) (hloss j hj)).trans
    (add_le_add le_rfl (herr j hj))

/-- A convenient event-only consequence of the payload theorem. -/
theorem event_chain_bound (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (I : Ω → Prop)
    (E L : ℕ → Ω → Prop) (ε : ℕ → ℝ) (k : ℕ)
    (hloss : ∀ j < k, ∀ x, I x → E j x → ¬E (j+1) x → L j x)
    (herr : ∀ j < k, eventMass w (L j) ≤ ε j) (hend : ∀ x, ¬E k x) :
    eventMass w (fun x => I x ∧ E 0 x) ≤ ∑ j ∈ Finset.range k, ε j := by
  have h := payload_chain_bound w (fun _ => 1) hw (fun _ => by norm_num) I E L ε k hloss herr
  have he : payloadMass w (fun _ => 1) (fun x => I x ∧ E k x) = 0 := by
    simp [payloadMass, eventMass, hend]
  rw [he, zero_add] at h
  simpa only [payloadMass, mul_one] using h

end Finite

/-- Physical freeness kills a capacity event at its ACTUAL output map, even
when the source is not the forbidden target or an ordinary parent source. -/
theorem forbidden_output_not_ample {R U W V : Type*} {F : SimpleGraph (R ⊕ U)}
    {G : SimpleGraph V} {t : ℕ} (ht : 0 < t) (hfree : (RootedGraph.power F (Fin t)).Free G)
    (output : R → W) (φ : W → V) : ¬Ample F G (φ ∘ output) t := by
  intro ha
  obtain ⟨f, _⟩ := ha.hasRootedPower (ha.root_injective ht)
  exact hfree ⟨f⟩

section Sources
variable {W A V R U : Type*} [Fintype W] [Fintype A] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Source-correct ordinary completion bound. There is one collision allowance,
for the one final source, irrespective of the number of steps. -/
theorem actual_source_completion_bound (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {T : SimpleGraph W} {S : SimpleGraph A} (hT : T.IsTree) (hS : S.Connected) (e : Copy S T)
    (E₀ : (A → V) → Prop) (E L : ℕ → (W → V) → Prop) (ε : ℕ → ℝ) (k : ℕ)
    (hstart : ∀ φ, E 0 φ ↔ E₀ (φ ∘ e))
    (hloss : ∀ j < k, ∀ φ, Function.Injective φ → E j φ → ¬E (j+1) φ → L j φ)
    (herr : ∀ j < k, prob G T (L j) ≤ ε j)
    {F : SimpleGraph (R ⊕ U)} {t : ℕ} (ht : 0 < t)
    (hfree : (RootedGraph.power F (Fin t)).Free G) (output : R → W)
    (hend : ∀ φ, E k φ → Ample F G (φ ∘ output) t) :
    injectiveEvent G S E₀ ≤ (Nat.choose (Fintype.card W) 2 : ℝ)/d +
      ∑ j ∈ Finset.range k, ε j := by
  have hchain := event_chain_bound (weight G T) (weight_nonneg G T) Function.Injective E L ε k
    hloss herr (fun φ he => forbidden_output_not_ample ht hfree output φ (hend φ he))
  have hinit := injective_subtree_event_lower G hG hd hmin hS hT e E₀
  have heq : injectiveEvent G T (fun φ => E₀ (φ ∘ e)) = prob G T (fun φ => Function.Injective φ ∧ E 0 φ) :=
    prob_congr G T (fun φ => and_congr Iff.rfl (hstart φ).symm)
  rw [heq] at hinit
  change prob G T (fun φ => Function.Injective φ ∧ E 0 φ) ≤ _ at hchain
  linarith

/-- The reverse oriented subtree comparison loses only the full-source
collision probability, not one collision term per source extension. -/
lemma oriented_injective_subtree_lower (hG : ∀ v, 0 < G.degree v)
    {T : SimpleGraph W} {S : SimpleGraph A} (hT : T.IsTree) (hS : S.Connected) (e : Copy S T)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor T σ)
    (E₀ : (A → V) → Prop) :
    orientedProb G S side (σ ∘ e) (fun ψ => Function.Injective ψ ∧ E₀ ψ) ≤
      orientedProb G T side σ (fun φ => Function.Injective φ ∧ E₀ (φ ∘ e)) +
        orientedProb G T side σ (fun φ => ¬Function.Injective φ) := by
  rw [← orientedProb_subtree G hG hT hS e side σ hside hσ]
  calc
    _ ≤ orientedProb G T side σ
        (fun φ => (Function.Injective φ ∧ E₀ (φ ∘ e)) ∨ ¬Function.Injective φ) := by
      apply orientedProb_mono G T side σ
      intro φ hφ
      by_cases hi : Function.Injective φ
      · exact Or.inl ⟨hi, hφ.2⟩
      · exact Or.inr hi
    _ ≤ _ := eventMass_or_le (orientedWeight_nonneg G T side σ) _ _

/-- Prescribed-orientation actual-source telescoping, with exactly one sharp
source collision term and the actual forbidden output map as the endpoint. -/
theorem oriented_actual_source_completion_bound (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {T : SimpleGraph W} {S : SimpleGraph A} (hT : T.IsTree) (hS : S.Connected) (e : Copy S T)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor T σ)
    (E₀ : (A → V) → Prop) (E L : ℕ → (W → V) → Prop) (ε : ℕ → ℝ) (k : ℕ)
    (hstart : ∀ φ, E 0 φ ↔ E₀ (φ ∘ e))
    (hloss : ∀ j < k, ∀ φ, Function.Injective φ → E j φ → ¬E (j+1) φ → L j φ)
    (herr : ∀ j < k, orientedProb G T side σ (L j) ≤ ε j)
    {F : SimpleGraph (R ⊕ U)} {t : ℕ} (ht : 0 < t)
    (hfree : (RootedGraph.power F (Fin t)).Free G) (output : R → W)
    (hend : ∀ φ, E k φ → Ample F G (φ ∘ output) t) :
    orientedProb G S side (σ ∘ e) (fun ψ => Function.Injective ψ ∧ E₀ ψ) ≤
      (Nat.choose (Fintype.card W) 2 : ℝ)/d + ∑ j ∈ Finset.range k, ε j := by
  have hchain := event_chain_bound (orientedWeight G T side σ) (orientedWeight_nonneg G T side σ)
    Function.Injective E L ε k hloss herr
    (fun φ he => forbidden_output_not_ample ht hfree output φ (hend φ he))
  have hinit := oriented_injective_subtree_lower G hG hT hS e side σ hside hσ E₀
  have hc := oriented_collision_le_choose G hG hd hmin hT side σ hside hσ
  have heq : orientedProb G T side σ (fun φ => Function.Injective φ ∧ E₀ (φ ∘ e)) =
      orientedProb G T side σ (fun φ => Function.Injective φ ∧ E 0 φ) :=
    orientedProb_congr G T side σ (fun φ => and_congr Iff.rfl (hstart φ).symm)
  rw [heq] at hinit
  change orientedProb G T side σ (fun φ => Function.Injective φ ∧ E 0 φ) ≤ _ at hchain
  linarith

section SelectedErrors
variable {J : Type*} [Fintype J] {B : J → Type*} [∀ j, Fintype (B j)]

/-- A local physical selected cut supplies an error on any later actual source.
Future vertices are integrated out by the exact connected marginal. Test
failures are charged only to ordinary injective connected-subtree tails. -/
theorem actual_source_selected_error (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {T : SimpleGraph W} {S : SimpleGraph A} (hT : T.IsTree) (hS : S.IsTree) (e : Copy S T)
    (D : A → Prop) (hr : ∃ r, ¬D r) (Cut L : (A → V) → Prop) (t q : ℕ)
    (hno : ∀ ψ : Exterior D → V,
      ¬HasPacking (fun c : cutFibre D Cut ψ => Set.range (movingArray D c.val)) t)
    (htest : CutFibreTests D Cut q)
    (F : ∀ j, SimpleGraph (B j)) (hF : ∀ j, (F j).Connected) (f : ∀ j, Copy (F j) S)
    (Bad : ∀ j, (B j → V) → Prop)
    (hsplit : ∀ ψ, Function.Injective ψ → L ψ → Cut ψ ∨ ∃ j, Bad j (ψ ∘ f j)) :
    prob G T (fun φ => Function.Injective φ ∧ L (φ ∘ e)) ≤
      (fibreConstant (Fintype.card (Moving D)) t q : ℝ) *
        (Fintype.card V : ℝ)^((incidentGraph S D).edgeFinset.card - Fintype.card (Moving D)) /
          d^(incidentGraph S D).edgeFinset.card + ∑ j, injectiveEvent G (F j) (Bad j) := by
  have hcut : prob G T (fun φ => Cut (φ ∘ e)) ≤
      (fibreConstant (Fintype.card (Moving D)) t q : ℝ) *
        (Fintype.card V : ℝ)^((incidentGraph S D).edgeFinset.card - Fintype.card (Moving D)) /
          d^(incidentGraph S D).edgeFinset.card := by
    rw [prob_subtree G hG hS.connected hT e]
    exact stationary_selected_cut G hG hd hmin hS D hr Cut t q hno htest
  have hbad := injective_subtree_union_le G F hG hF hT (fun j => e.comp (f j)) Bad
  calc
    _ ≤ prob G T (fun φ => Cut (φ ∘ e) ∨
        (Function.Injective φ ∧ ∃ j, Bad j (φ ∘ e.comp (f j)))) := by
      apply prob_mono G T
      intro φ hφ
      rcases hsplit (φ ∘ e) (hφ.1.comp e.injective) hφ.2 with hc | ⟨j, hj⟩
      · exact Or.inl hc
      · exact Or.inr ⟨hφ.1, j, hj⟩
    _ ≤ prob G T (fun φ => Cut (φ ∘ e)) +
        injectiveEvent G T (fun φ => ∃ j, Bad j (φ ∘ e.comp (f j))) := prob_or_le G T _ _
    _ ≤ _ := add_le_add hcut hbad

/-- The individually prescribed orientation version of the actual-source
selected error. The color on every test is inherited from its actual copy in
the one final source; no opposite orientation is silently dropped. -/
theorem oriented_actual_source_selected_error (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {T : SimpleGraph W} {S : SimpleGraph A} (hT : T.IsTree) (hS : S.IsTree) (e : Copy S T)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor T σ)
    (D : A → Prop) (hr : ∃ r, ¬D r) (Cut L : (A → V) → Prop) (t q : ℕ)
    (hno : ∀ ψ : Exterior D → V,
      ¬HasPacking (fun c : cutFibre D Cut ψ => Set.range (movingArray D c.val)) t)
    (htest : CutFibreTests D Cut q)
    (F : ∀ j, SimpleGraph (B j)) (hF : ∀ j, (F j).Connected) (f : ∀ j, Copy (F j) S)
    (Bad : ∀ j, (B j → V) → Prop)
    (hsplit : ∀ ψ, Function.Injective ψ → L ψ → Cut ψ ∨ ∃ j, Bad j (ψ ∘ f j)) :
    orientedProb G T side σ (fun φ => Function.Injective φ ∧ L (φ ∘ e)) ≤
      2 * (fibreConstant (Fintype.card (Moving D)) t q : ℝ) *
        (Fintype.card V : ℝ)^((incidentGraph S D).edgeFinset.card - Fintype.card (Moving D)) /
          d^(incidentGraph S D).edgeFinset.card +
        ∑ j, orientedProb G (F j) side (σ ∘ e.comp (f j))
          (fun ψ => Function.Injective ψ ∧ Bad j ψ) := by
  have hcut : orientedProb G T side σ (fun φ => Cut (φ ∘ e)) ≤
      2 * (fibreConstant (Fintype.card (Moving D)) t q : ℝ) *
        (Fintype.card V : ℝ)^((incidentGraph S D).edgeFinset.card - Fintype.card (Moving D)) /
          d^(incidentGraph S D).edgeFinset.card := by
    rw [orientedProb_subtree G hG hT hS.connected e side σ hside hσ]
    exact oriented_selected_cut G hG hd hmin hS side (σ ∘ e) D hr Cut t q hno htest
  have hbad := oriented_subtree_union_le G hG F hT hF (fun j => e.comp (f j)) side σ hside hσ Bad
  calc
    _ ≤ orientedProb G T side σ (fun φ => Cut (φ ∘ e) ∨
        (Function.Injective φ ∧ ∃ j, Bad j (φ ∘ e.comp (f j)))) := by
      apply orientedProb_mono G T side σ
      intro φ hφ
      rcases hsplit (φ ∘ e) (hφ.1.comp e.injective) hφ.2 with hc | ⟨j, hj⟩
      · exact Or.inl hc
      · exact Or.inr ⟨hφ.1, j, hj⟩
    _ ≤ orientedProb G T side σ (fun φ => Cut (φ ∘ e)) +
        orientedProb G T side σ (fun φ => Function.Injective φ ∧ ∃ j, Bad j (φ ∘ e.comp (f j))) :=
      eventMass_or_le (orientedWeight_nonneg G T side σ) _ _
    _ ≤ _ := add_le_add hcut hbad

end SelectedErrors

end Sources
end Erdos571.TreeCut
