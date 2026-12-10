import FormalConjecturesUtil
namespace Erdos571.RoleOrient
open SimpleGraph
private lemma xor_step {a b c d : Bool} (hac : a ≠ c) (hbd : b ≠ d) : (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
theorem xor_eq_of_reachable {U : Type*} {H : SimpleGraph U} (a b : U → Bool)
    (ha : ∀ ⦃u v⦄, H.Adj u v → a u ≠ a v) (hb : ∀ ⦃u v⦄, H.Adj u v → b u ≠ b v)
    {u v : U} (huv : H.Reachable u v) : (a u ^^ b u) = (a v ^^ b v) := by
  obtain ⟨w⟩ := huv
  induction w with
  | nil => rfl
  | cons h w ih => exact (xor_step (ha h) (hb h)).trans ih
theorem exists_bit {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (S : Set U) (hS : ∀ u ∈ S, ∀ v ∈ S, H.Reachable u v) (a : U → Bool) (b : V → Bool)
    (ha : ∀ ⦃u v⦄, H.Adj u v → a u ≠ a v) (hb : ∀ ⦃u v⦄, G.Adj u v → b u ≠ b v)
    (φ : Copy H G) : ∃ bit : Bool, ∀ u ∈ S, b (φ u) = (a u ^^ bit) := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨r,hr⟩ := h
    refine ⟨a r ^^ b (φ r), fun u hu ↦ ?_⟩
    have h := xor_eq_of_reachable a (fun x ↦ b (φ x)) ha (fun _ _ hx ↦ hb (φ.toHom.map_adj hx)) (hS r hr u hu)
    rw [h]; cases a u <;> cases b (φ u) <;> rfl
  · exact ⟨false, fun u hu ↦ (h ⟨u,hu⟩).elim⟩
theorem exists_bit_of_preconnected {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (hH : H.Preconnected) (a : U → Bool) (b : V → Bool)
    (ha : ∀ ⦃u v⦄, H.Adj u v → a u ≠ a v) (hb : ∀ ⦃u v⦄, G.Adj u v → b u ≠ b v)
    (φ : Copy H G) : ∃ bit : Bool, ∀ u, b (φ u) = (a u ^^ bit) := by
  simpa using exists_bit Set.univ (fun i _ j _ ↦ hH i j) a b ha hb φ
end Erdos571.RoleOrient
