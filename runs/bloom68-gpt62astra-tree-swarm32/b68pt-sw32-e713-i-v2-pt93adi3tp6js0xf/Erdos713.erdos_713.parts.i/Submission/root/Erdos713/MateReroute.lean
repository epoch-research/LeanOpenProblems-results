import Submission.Erdos713.RoleMate

/-! # Interface from local controller-mate budgets to a rerouted finite book -/

namespace E713.RoleMate
open Finset SimpleGraph

open scoped Classical in
/-- `Q z k` models a book certificate at the role `a` and candidate `z` with `k` ears. The first
budget excludes starting lists that don't avoid the future-role forbidden labels `T`; the
second is the local unsafe-mate bound at `a` for the whole earlier mark set `S`. -/
theorem exists_rerouted_pick {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (N S T U : Finset V) (K q R s H b₀ : ℕ) (safe : V → Prop)
    (Q : V → ℕ → Type*) (avoid : ∀ {z k}, Q z k → Finset V → Prop)
    (hN : N ⊆ G.neighborFinset a)
    (hbad : (N.filter (fun z ↦ ¬∃ e : Q z q, avoid e T)).card ≤ b₀)
    (hunsafe : ((G.neighborFinset a).filter (fun z ↦ ¬safe z)).card ≤ S.card * (1 + 2*s*(K+1)))
    (hlight : ∀ w ∈ S, ((G.neighborFinset a) ∩ (G.neighborFinset w)).card ≤ H)
    (hsize : b₀ + S.card * (1+2*s*(K+1)) + S.card * H + U.card + S.card < N.card)
    (hK : S.card + T.card + U.card + 2*q ≤ K) (hcap : R ≤ q - U.card)
    (route : ∀ (z : V) (e : Q z q), avoid e T → safe z → (∀ w ∈ S, ¬G.Adj z w) →
      S.card + T.card + U.card + 2*q ≤ K → ∃ e' : Q z (q-U.card), avoid e' (S∪T∪U))
    (trim : ∀ (z : V) (e : Q z (q-U.card)), R ≤ q-U.card → avoid e (S∪T∪U) →
      ∃ e' : Q z R, avoid e' (S∪T∪U)) :
    ∃ z ∈ N, z ∉ U ∧ z ∉ S ∧ ∃ e : Q z R, avoid e (S∪T∪U) := by
  classical
  obtain ⟨z,hz,hU,hS,⟨e,he⟩,hs,hfar⟩ :=
    exists_fresh_reroutable G a N S U (fun z ↦ ∃ e : Q z q, avoid e T) safe
      b₀ (S.card * (1+2*s*(K+1))) hN hbad
      ((card_le_card (filter_subset_filter _ hN)).trans hunsafe) (by
        have hc : (∑ w ∈ S, ((G.neighborFinset a) ∩ (G.neighborFinset w)).card) ≤ S.card * H := by
          simpa using sum_le_sum hlight
        omega)
  obtain ⟨e',he'⟩ := route z e he hs hfar hK
  exact ⟨z,hz,hU,hS,trim z e' hcap he'⟩

end E713.RoleMate
