import Submission.StarWindowParityColor
import Submission.StarWindowLocalComposite

/-!
# Whole-atom parity repair gives actual even terminal sets and FREE tokens

The host multigraph degree equals the cardinality of the physical endpoint
set because whole same-color path supports are disjoint. Parallel atoms and
host loops are still counted with multiplicity. Even cardinality constructs
an ABSTRACT matching; no token is required to be an edge of the ambient graph.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalPathCover StarWindowLocal
open scoped BigOperators Classical
noncomputable section
namespace StarWindowParityColor
variable {I H V T : Type*} [DecidableEq I] [Fintype H] [DecidableEq H]

/-- All q shared colors are repaired independently on their original atom
IDs. The selected-incidence debt is at most 2qr, not 2Qr. -/
theorem exists_shared_omissions (left right : I → H) {q : ℕ}
    (atoms : Fin q → Finset I) (tau : I → ℕ) (htau : ∀ c i, i ∈ atoms c → tau i ≤ 2) :
    ∃ O : Fin q → Finset I,
      (∀ c, O c ⊆ atoms c ∧ (O c).card ≤ Fintype.card H - 1 ∧
        ∀ v, Even (degree left right (atoms c \ O c) v)) ∧
      (∑ c, ∑ i ∈ O c, tau i) ≤ 2 * q * Fintype.card H := by
  choose O hO using fun c => exists_parity_omission_debt left right (atoms c) tau (htau c)
  refine ⟨O, fun c => ⟨(hO c).1, (hO c).2.1, (hO c).2.2.1⟩, ?_⟩
  calc
    (∑ c, ∑ i ∈ O c, tau i) ≤ ∑ _c : Fin q, 2 * (Fintype.card H - 1) :=
      Finset.sum_le_sum fun c _ => (hO c).2.2.2
    _ = 2 * q * (Fintype.card H - 1) := by simp; ring
    _ ≤ 2 * q * Fintype.card H := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- Any finite even type has abstract matching tokens, including the empty
type. The construction makes NO ambient adjacency assertion. -/
theorem exists_token_matching [Fintype T] (he : Even (Fintype.card T)) : Nonempty (Matching T) := by
  obtain ⟨k, hk⟩ := he
  let e : T ≃ Fin k × Bool := Fintype.equivOfCardEq (by simp [Fintype.card_prod, hk]; omega)
  let swap : Fin k × Bool → Fin k × Bool := fun t => (t.1, !t.2)
  have hi : Function.Involutive swap := by rintro ⟨i, b⟩; cases b <;> rfl
  have hn : ∀ t, swap t ≠ t := by rintro ⟨i, b⟩ h; cases b <;> cases h
  exact ⟨{
    mate := fun t => e.symm (swap (e t))
    involutive := by
      intro t
      change e.symm (swap (e (e.symm (swap (e t))))) = t
      rw [e.apply_symm_apply, hi (e t), e.symm_apply_apply]
    fixedPointFree := by
      intro t h
      have ht := congrArg e h
      rw [e.apply_symm_apply] at ht
      exact hn (e t) ht }⟩

def tokenMatching [Fintype T] (he : Even (Fintype.card T)) : Matching T :=
  Classical.choice (exists_token_matching he)

variable [DecidableEq V] {G : SimpleGraph V} (P : PathSystem G I) (home : V → H)

/-- A finite set of actual original endpoint labels in one host. Shadows and
ordinary path interiors do not occur in this definition. -/
def hostTerminals (atoms : Finset I) (host : H) : Finset V :=
  ((atoms ×ˢ Finset.univ).filter fun ib => home (P.endpoint ib.1 ib.2) = host).image
    (fun ib => P.endpoint ib.1 ib.2)

lemma hostTerminals_mem (atoms : Finset I) (host : H) (v : V) :
    v ∈ hostTerminals P home atoms host ↔
      ∃ i ∈ atoms, ∃ b, home (P.endpoint i b) = host ∧ P.endpoint i b = v := by
  simp only [hostTerminals, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true, Prod.exists]
  aesop

/-- A host loop contributes two DISTINCT physical endpoints. Parallel atom
IDs remain distinct too; whole-path disjointness makes this exact. -/
theorem hostTerminals_card (atoms : Finset I) (host : H) :
    (hostTerminals P home atoms host).card =
      degree (fun i => home (P.path i).first) (fun i => home (P.path i).last) atoms host := by
  rw [hostTerminals, Finset.card_image_of_injective _ P.endpoint_injective, Finset.card_filter,
    Finset.sum_product]
  unfold degree incidence
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [PathSystem.endpoint, Nat.add_comm]

/-- The parity-repaired actual terminal type now supplies precisely the
abstract pairing required by FREE. Tokens are erased, not counted as edges. -/
def hostTokenMatching (atoms : Finset I) (host : H)
    (he : Even (degree (fun i => home (P.path i).first) (fun i => home (P.path i).last) atoms host)) :
    Matching (hostTerminals P home atoms host) :=
  tokenMatching (by simpa only [Fintype.card_coe, hostTerminals_card] using he)
end StarWindowParityColor
