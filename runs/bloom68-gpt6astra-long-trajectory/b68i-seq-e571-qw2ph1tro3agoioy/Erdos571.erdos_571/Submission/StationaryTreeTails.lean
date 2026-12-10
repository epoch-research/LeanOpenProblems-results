import Submission.StationaryTreeBounds

/-!
# Injective connected-subtree tails and cleaning

These are unconditioned probabilities. Full-source injectivity implies
injectivity on each connected subtree; the converse is never assumed.
The only loss in lifting an injective subtree event to the full source is
the full-source collision probability. Finite unions require no independence.
-/

noncomputable section

open scoped Classical

namespace Erdos571.StationaryTree

open Finset SimpleGraph

variable {W A V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The unconditioned mass of an event together with full source injectivity. -/
def injectiveEvent [Fintype W] (T : SimpleGraph W) (E : (W → V) → Prop) : ℝ :=
  prob G T (fun φ => Function.Injective φ ∧ E φ)

/-- A natural-valued statistic's injective tail, in the ordinary source law. -/
def injectiveTail [Fintype W] (T : SimpleGraph W) (score : (W → V) → ℕ) (L : ℕ) : ℝ :=
  injectiveEvent G T (fun φ => L ≤ score φ)

lemma injectiveEvent_nonneg [Fintype W] (T : SimpleGraph W) (E : (W → V) → Prop) :
    0 ≤ injectiveEvent G T E := prob_nonneg G T _

lemma injectiveTail_nonneg [Fintype W] (T : SimpleGraph W) (score : (W → V) → ℕ) (L : ℕ) :
    0 ≤ injectiveTail G T score L := injectiveEvent_nonneg G T _

lemma injectiveTail_antitone [Fintype W] (T : SimpleGraph W) (score : (W → V) → ℕ) :
    Antitone (injectiveTail G T score) := by
  intro L M hLM
  exact prob_mono G T (fun φ hφ => ⟨hφ.1, hLM.trans hφ.2⟩)

/-- Restricting a fully injective source to a subtree can only increase the tail. -/
theorem injective_subtree_event_le (hG : ∀ v, 0 < G.degree v)
    [Fintype A] [Fintype W] {S : SimpleGraph A} {T : SimpleGraph W}
    (hS : S.Connected) (hT : T.IsTree) (e : Copy S T) (E : (A → V) → Prop) :
    injectiveEvent G T (fun φ => E (φ ∘ e)) ≤ injectiveEvent G S E := by
  calc
    _ ≤ prob G T (fun φ => Function.Injective (φ ∘ e) ∧ E (φ ∘ e)) :=
      prob_mono G T (fun φ hφ => ⟨hφ.1.comp e.injective, hφ.2⟩)
    _ = _ := prob_subtree G hG hS hT e (fun ψ => Function.Injective ψ ∧ E ψ)

/-- The reverse comparison loses at most the full-source collision probability. -/
theorem injective_subtree_event_lower [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    [Fintype A] [Fintype W] {S : SimpleGraph A} {T : SimpleGraph W}
    (hS : S.Connected) (hT : T.IsTree) (e : Copy S T) (E : (A → V) → Prop) :
    injectiveEvent G S E - (Nat.choose (Fintype.card W) 2 : ℝ) / d ≤
      injectiveEvent G T (fun φ => E (φ ∘ e)) := by
  have hsplit : injectiveEvent G S E ≤ injectiveEvent G T (fun φ => E (φ ∘ e)) +
      prob G T (fun φ => ¬Function.Injective φ) := by
    calc
      _ = prob G T (fun φ => Function.Injective (φ ∘ e) ∧ E (φ ∘ e)) :=
        (prob_subtree G hG hS hT e (fun ψ => Function.Injective ψ ∧ E ψ)).symm
      _ ≤ prob G T (fun φ => (Function.Injective φ ∧ E (φ ∘ e)) ∨
          ¬Function.Injective φ) := prob_mono G T (by
        intro φ hφ
        by_cases hi : Function.Injective φ
        · exact Or.inl ⟨hi, hφ.2⟩
        · exact Or.inr hi)
      _ ≤ _ := prob_or_le G T _ _
  have hc := collision_le_choose G hG hd hmin hT
  linarith

/-- In particular, an ordinary injective subtree tail bounds the corresponding
full-source injective tail, without a maximum-degree factor. -/
theorem injective_subtree_tail_le (hG : ∀ v, 0 < G.degree v)
    [Fintype A] [Fintype W] {S : SimpleGraph A} {T : SimpleGraph W}
    (hS : S.Connected) (hT : T.IsTree) (e : Copy S T)
    (score : (A → V) → ℕ) (L : ℕ) :
    injectiveTail G T (fun φ => score (φ ∘ e)) L ≤ injectiveTail G S score L :=
  injective_subtree_event_le G hG hS hT e (fun φ => L ≤ score φ)

section Families

variable {I : Type*} [Fintype I] {B : I → Type*} [∀ i, Fintype (B i)]
variable [Fintype W] {T : SimpleGraph W} (S : ∀ i, SimpleGraph (B i))

/-- Union bound for an arbitrary finite, possibly heterogeneous family of subtree events. -/
theorem injective_subtree_union_le (hG : ∀ v, 0 < G.degree v)
    (hS : ∀ i, (S i).Connected) (hT : T.IsTree) (e : ∀ i, Copy (S i) T)
    (E : ∀ i, (B i → V) → Prop) :
    injectiveEvent G T (fun φ => ∃ i, E i (φ ∘ e i)) ≤
      ∑ i, injectiveEvent G (S i) (E i) := by
  calc
    _ = prob G T (fun φ => ∃ i, Function.Injective φ ∧ E i (φ ∘ e i)) :=
      prob_congr G T (fun φ => by
        constructor
        · rintro ⟨hi, i, hφ⟩
          exact ⟨i, hi, hφ⟩
        · rintro ⟨i, hi, hφ⟩
          exact ⟨hi, i, hφ⟩)
    _ ≤ ∑ i, injectiveEvent G T (fun φ => E i (φ ∘ e i)) := prob_union_le G T _
    _ ≤ _ := Finset.sum_le_sum fun i _ => injective_subtree_event_le G hG (hS i) hT (e i) (E i)

/-- A convenient numerical form: insert any proven upper bounds on the subtree events. -/
theorem injective_subtree_union_le_sum (hG : ∀ v, 0 < G.degree v)
    (hS : ∀ i, (S i).Connected) (hT : T.IsTree) (e : ∀ i, Copy (S i) T)
    (E : ∀ i, (B i → V) → Prop) (δ : I → ℝ)
    (hδ : ∀ i, injectiveEvent G (S i) (E i) ≤ δ i) :
    injectiveEvent G T (fun φ => ∃ i, E i (φ ∘ e i)) ≤ ∑ i, δ i :=
  (injective_subtree_union_le G S hG hS hT e E).trans (Finset.sum_le_sum fun i _ => hδ i)

/-- Simultaneously avoid all the bad subtree events, paying only the collision
loss and the sum of the ordinary injective subtree probabilities. -/
theorem clean_prob_ge [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (hS : ∀ i, (S i).Connected) (hT : T.IsTree) (e : ∀ i, Copy (S i) T)
    (E : ∀ i, (B i → V) → Prop) :
    1 - (Nat.choose (Fintype.card W) 2 : ℝ) / d - ∑ i, injectiveEvent G (S i) (E i) ≤
      injectiveEvent G T (fun φ => ∀ i, ¬E i (φ ∘ e i)) := by
  have hi := injective_prob_ge G hG hd hmin hT
  have hb := injective_subtree_union_le G S hG hS hT e E
  have he := prob_and_add_and_not G T Function.Injective (fun φ => ∃ i, E i (φ ∘ e i))
  simp only [not_exists] at he
  change injectiveEvent G T (fun φ => ∃ i, E i (φ ∘ e i)) +
    injectiveEvent G T (fun φ => ∀ i, ¬E i (φ ∘ e i)) = prob G T Function.Injective at he
  linarith

/-- Union bound specialized to natural-valued tails with separate thresholds. -/
theorem injective_tail_union_le (hG : ∀ v, 0 < G.degree v)
    (hS : ∀ i, (S i).Connected) (hT : T.IsTree) (e : ∀ i, Copy (S i) T)
    (score : ∀ i, (B i → V) → ℕ) (L : I → ℕ) :
    injectiveEvent G T (fun φ => ∃ i, L i ≤ score i (φ ∘ e i)) ≤
      ∑ i, injectiveTail G (S i) (score i) (L i) :=
  injective_subtree_union_le G S hG hS hT e (fun i φ => L i ≤ score i φ)

/-- The useful clean-tail lower bound, in the actual full-source law. -/
theorem clean_tail_prob_ge [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (hS : ∀ i, (S i).Connected) (hT : T.IsTree) (e : ∀ i, Copy (S i) T)
    (score : ∀ i, (B i → V) → ℕ) (L : I → ℕ) :
    1 - (Nat.choose (Fintype.card W) 2 : ℝ) / d - ∑ i, injectiveTail G (S i) (score i) (L i) ≤
      injectiveEvent G T (fun φ => ∀ i, score i (φ ∘ e i) < L i) := by
  simpa only [injectiveTail, not_le] using clean_prob_ge G S hG hd hmin hS hT e
    (fun i ψ => L i ≤ score i ψ)

/-- Positive clean mass yields an actual injective graph copy avoiding every event. -/
theorem exists_clean_copy [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (hS : ∀ i, (S i).Connected) (hT : T.IsTree) (e : ∀ i, Copy (S i) T)
    (E : ∀ i, (B i → V) → Prop)
    (hsmall : (Nat.choose (Fintype.card W) 2 : ℝ) / d + ∑ i, injectiveEvent G (S i) (E i) < 1) :
    ∃ c : Copy T G, ∀ i, ¬E i ((c : W → V) ∘ e i) := by
  have hpositive : 0 < injectiveEvent G T (fun φ => ∀ i, ¬E i (φ ∘ e i)) :=
    lt_of_lt_of_le (by linarith) (clean_prob_ge G S hG hd hmin hS hT e E)
  obtain ⟨φ, he, hw⟩ := (prob_pos_iff G T
    (fun φ => Function.Injective φ ∧ ∀ i, ¬E i (φ ∘ e i))).mp hpositive
  have hh := (weight_pos_iff G hG T φ).mp hw
  exact ⟨⟨⟨φ, fun {a b} hab => hh hab⟩, he.1⟩, he.2⟩

end Families

end Erdos571.StationaryTree
