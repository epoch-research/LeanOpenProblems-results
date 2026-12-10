import Submission.R970.GraphBridge10
import Submission.R970.F185.NatCounts

/-! # From a full terminal-prime graph to the physical box certificate

The graph is averaged over **all** terminals at each fixed lower row. Its comparison
with the actual sites only holds on fit terminals. Nonexceptional off columns are
paid for by `EndpointColumnBounds.hOff`, with its original interval `[0,H)`.
-/

namespace Erdos970.GraphConsumer

open Annulus GraphBridge F185 Finset Real
noncomputable section
universe u

/-- Exactly the terminals in the given axis that do not match the physical rational. -/
def offSet (S : Finset ℕ) (B : ℚ) (label : ℕ → ℕ) : Finset ℕ := by
  letI (P : ℕ) : Decidable (Fits B P (label P)) := by unfold Fits; infer_instance
  exact S.filter fun P => ¬ Fits B P (label P)

@[simp] theorem mem_offSet {P : ℕ} {S : Finset ℕ} {B : ℚ} {label : ℕ → ℕ} :
    P ∈ offSet S B label ↔ P ∈ S ∧ ¬ Fits B P (label P) := by simp only [offSet, mem_filter]

theorem offSet_subset (S : Finset ℕ) (B : ℚ) (label : ℕ → ℕ) : offSet S B label ⊆ S :=
  fun _ h => (mem_offSet.mp h).1

/-- A previously constructed `O` can be used unchanged: only its membership on `S` matters. -/
theorem eq_offSet {O S : Finset ℕ} {B : ℚ} {label : ℕ → ℕ} (sub : O ⊆ S)
    (classify : ∀ P ∈ S, P ∈ O ↔ ¬ Fits B P (label P)) : O = offSet S B label := by
  ext P
  rw [mem_offSet]
  exact ⟨fun h => ⟨sub h, (classify P (sub h)).mp h⟩,
    fun ⟨hs, hn⟩ => (classify P hs).mpr hn⟩

/-- The physical observable depends only on the actual parent, not on the source or box. -/
abbrev sites (start H : ℕ) (Q : ℝ) (r label : ℕ → ℕ) (d : ℕ) : Finset ℕ :=
  markedSites start H d (r d) label (inner Q) (marks Q)

/-- The single missing graph estimate. This is one cast of a sum in `ℕ`, over `S`
(not a fit-filter). `markedIndices` is definitionally the one in p1's `GraphPair1`. -/
abbrev AllPrimeMean {γ : Type u} (c₂ Q : ℝ) (S : Finset ℕ) (G : Finset γ)
    (T t : γ → ℕ) (label : ℕ → ℕ) (B : ℚ) : Prop :=
  ∀ g ∈ G, let A := rowSource (T g) (t g) B
    c₂ * (Q / log Q) * S.card ≤ ((∑ P ∈ S,
      (markedIndices A.num A.den Q (localBin (T g) (t g) label) (inner Q) (marks Q) P).card : ℕ) : ℝ)

/-- Source-independent physical row data. `t g` is the canonical lower digit
(e.g. `r (T g)`); `r (b.parent P g)` need only be a consistent representative. -/
structure RowData {γ : Type u} (b : Box ℕ γ) (H : ℕ) (Q : ℝ) (T t : γ → ℕ)
    (r label : ℕ → ℕ) : Prop where
  parent_eq : ∀ P ∈ b.ps, ∀ g ∈ b.gs, b.parent P g = T g * P
  lower : ∀ g ∈ b.gs, 0 < T g ∧ t g < T g ∧ ∀ p ∈ inner Q ∪ marks Q, (T g).Coprime p
  terminal : ∀ P ∈ b.ps, P.Prime ∧ ∀ p ∈ inner Q ∪ marks Q, P.Coprime p
  row : ∀ P ∈ b.ps, ∀ g ∈ b.gs, (T g).Coprime P ∧ Q ≤ (H : ℝ) / b.parent P g ∧
    r (b.parent P g) ≡ t g [MOD T g] ∧ r (b.parent P g) ≡ label P [MOD P]

/-- The usual `T g = m * gval g` meets the product convention without changing the box. -/
theorem parent_eq_mul {γ : Type u} (b : Box ℕ γ) {P : ℕ} (hp : b.pval P = P) (g : γ) :
    b.parent P g = (b.m * b.gval g) * P := by rw [Box.parent, hp, Nat.mul_right_comm]

variable {γ : Type u} {J K : ℕ} {L Q : ℝ} {b : Box ℕ γ} {H : ℕ}
  {T t : γ → ℕ} {r label : ℕ → ℕ}

/-- Direct producer for the **actual** `F185.NatSourceOn`. `start ≤ 1` permits
both conventions at this stage. No fit hypothesis is needed for the artificial cap. -/
theorem natSourceOn (rates : Rates) (D : EndpointColumnBounds.{u} J K L Q rates.c₁ rates.C)
    (hQ : 0 ≤ Q) (rows : RowData b H Q T t r label) (B : ℚ)
    (hden : ∀ P ∈ b.ps, ∀ g ∈ b.gs, (rowSource (T g) (t g) B).den < P)
    (hmean : AllPrimeMean rates.c₂ Q b.ps b.gs T t label B) (start : ℕ) (hs : start ≤ 1) :
    ∃ art : ℕ → γ → ℕ, NatSourceOn rates (Q / log Q) b.ps b.gs (offSet b.ps B label)
      (fun P g => (sites start H Q r label (b.parent P g)).card) art := by
  obtain ⟨art, allP, cap, fit⟩ := source_data D hQ b.ps b.gs H T t r label B rows.lower rows.terminal
    (fun P hp g hg => by
      rw [← rows.parent_eq P hp g hg]
      obtain ⟨hc, hlen, ht, hl⟩ := rows.row P hp g hg
      exact ⟨hc, hlen, ht, hl, hden P hp g hg⟩) hmean
  refine ⟨art, allP, cap, fun P hp ho g hg => ?_⟩
  have hf : Fits B P (label P) := by
    by_contra hn
    exact ho (mem_offSet.mpr ⟨hp, hn⟩)
  rw [rows.parent_eq P hp g hg]
  exact fit start hs P hp hf g hg

/-- The endpoint representatives and tests are required on `O \\ exc` only. -/
abbrev OffData (J K : ℕ) (L Q : ℝ) (b : Box ℕ γ) (H : ℕ) (r label : ℕ → ℕ)
    (O exc : Finset ℕ) : Prop :=
  ∀ P ∈ O, P ∉ exc → ∃ R, ColumnEndpointData J K L Q b.gs H (b.parent P) (r ∘ b.parent P) label R

/-- Assemble f293's `Box.certOfCards` using the original two-endpoint `hOff` at start zero.
The source disjunction is exactly f293's, so existing `NatSourceOn` clients work too. -/
def certOfEndpoints (rates : Rates) (D : EndpointColumnBounds.{u} J K L Q rates.c₁ rates.C)
    (b : Box ℕ γ) (H : ℕ) (r label : ℕ → ℕ) (O exc : Finset ℕ) (sub : O ⊆ b.ps)
    (small : rates.c₁ * exc.card ≤ rates.gain * b.ps.card)
    (data : OffData J K L Q b H r label O exc)
    (src : O = b.ps ∨ ∃ art, NatSourceOn rates (Q / log Q) b.ps b.gs O
      (fun P g => (sites 0 H Q r label (b.parent P g)).card) art) :
    b.Cert rates (Q / log Q) (siteCount (sites 0 H Q r label)) :=
  b.certOfCards (sites 0 H Q r label) O exc sub small (D.hOff O exc b.gs H b.parent r label data) src

/-- Source case: no caller-supplied artificial table, cap, or comparison on fits. -/
def certOfGraph (rates : Rates) (D : EndpointColumnBounds.{u} J K L Q rates.c₁ rates.C)
    (hQ : 0 ≤ Q) (rows : RowData b H Q T t r label) (B : ℚ)
    (hden : ∀ P ∈ b.ps, ∀ g ∈ b.gs, (rowSource (T g) (t g) B).den < P)
    (hmean : AllPrimeMean rates.c₂ Q b.ps b.gs T t label B) (exc : Finset ℕ)
    (small : rates.c₁ * exc.card ≤ rates.gain * b.ps.card)
    (data : OffData J K L Q b H r label (offSet b.ps B label) exc) :
    b.Cert rates (Q / log Q) (siteCount (sites 0 H Q r label)) :=
  certOfEndpoints rates D b H r label _ exc (offSet_subset ..) small data
    (.inr (natSourceOn rates D hQ rows B hden hmean 0 (Nat.zero_le 1)))

/-- No source: every terminal is off. No dummy rational, graph mean, or graph row data. -/
def certOfNoSource (rates : Rates) (D : EndpointColumnBounds.{u} J K L Q rates.c₁ rates.C)
    (b : Box ℕ γ) (H : ℕ) (r label : ℕ → ℕ) (exc : Finset ℕ)
    (small : rates.c₁ * exc.card ≤ rates.gain * b.ps.card)
    (data : OffData J K L Q b H r label b.ps exc) :
    b.Cert rates (Q / log Q) (siteCount (sites 0 H Q r label)) :=
  certOfEndpoints rates D b H r label b.ps exc Subset.rfl small data (.inl rfl)

end
end Erdos970.GraphConsumer
