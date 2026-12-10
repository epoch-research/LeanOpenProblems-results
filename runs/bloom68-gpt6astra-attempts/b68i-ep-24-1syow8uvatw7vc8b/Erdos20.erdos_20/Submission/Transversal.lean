import Submission.ClassicalSunflower

/-! The standard exponential lower-bound construction. -/
namespace SunflowerFoundation

def transversalGraph {n q : ℕ} (w : Fin n → Fin q) : Set (Fin n × Fin q) :=
  Set.range (fun i => (i, w i))

lemma mem_transversalGraph {n q : ℕ} (w : Fin n → Fin q) (i : Fin n) (x : Fin q) :
    (i, x) ∈ transversalGraph w ↔ x = w i := by
  simp [transversalGraph, eq_comm]

lemma transversalGraph_injective {n q : ℕ} :
    Function.Injective (@transversalGraph n q) := by
  intro a b h
  funext i
  have hx : (i, a i) ∈ transversalGraph a := ⟨i, rfl⟩
  rw [h] at hx
  exact (mem_transversalGraph b i (a i)).mp hx

lemma transversalGraph_card {n q : ℕ} (w : Fin n → Fin q) :
    (transversalGraph w).ncard = n := by
  rw [transversalGraph, Set.ncard_range_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.fst h

lemma sunflower_transversals_constant {n q k : ℕ} (hq : q < k)
    (g : Fin k → Fin n → Fin q) (K : Set (Fin n × Fin q))
    (hK : ∀ a b, a ≠ b → transversalGraph (g a) ∩ transversalGraph (g b) = K) :
    ∀ a b, g a = g b := by
  intro a b
  funext i
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j => g j i) (by simpa using hq)
  have hp : (i, g u i) ∈ K := by
    rw [← hK u v huv]
    exact ⟨⟨i, rfl⟩, (mem_transversalGraph (g v) i (g u i)).mpr heq⟩
  have hall (j : Fin k) : g j i = g u i := by
    by_cases hj : j = u
    · rw [hj]
    · have hpj : (i, g u i) ∈ transversalGraph (g j) ∩ transversalGraph (g u) := by
        rw [hK j u hj]
        exact hp
      exact ((mem_transversalGraph (g j) i (g u i)).mp hpj.1).symm
  exact (hall a).trans (hall b).symm

def transversalFamily (n q : ℕ) : Set (Set (Fin n × Fin q)) :=
  Set.range (@transversalGraph n q)

lemma transversalFamily_card (n q : ℕ) : (transversalFamily n q).ncard = q^n := by
  rw [transversalFamily, Set.ncard_range_of_injective transversalGraph_injective]
  simp [Nat.card_eq_fintype_card]

lemma transversalFamily_uniform (n q : ℕ) :
    ∀ A ∈ transversalFamily n q, A.ncard = n := by
  rintro A ⟨w, rfl⟩
  exact transversalGraph_card w

/-- A sunflower with more petals than available symbols would have identical members. -/
theorem transversalFamily_free (n q k : ℕ) (hq : q < k) (hk : 2 ≤ k) :
    ∀ S ⊆ transversalFamily n q, S.ncard = k → ¬ IsSunflower S := by
  classical
  intro S hSF hcard hflower
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  let : Fintype S := hfin.fintype
  let e : S ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard, hcard])
  let g : Fin k → Fin n → Fin q := fun j => Classical.choose (hSF (e.symm j).property)
  have hg (j : Fin k) : transversalGraph (g j) = (e.symm j).val :=
    Classical.choose_spec (hSF (e.symm j).property)
  have hgi : Function.Injective g := by
    intro a b hab
    apply e.symm.injective
    apply Subtype.ext
    rw [← hg a, ← hg b, hab]
  obtain ⟨K, hK⟩ := hflower
  have hpair : ∀ a b, a ≠ b → transversalGraph (g a) ∩ transversalGraph (g b) = K := by
    intro a b hab
    rw [hg a, hg b]
    apply hK (e.symm a).property (e.symm b).property
    intro heq
    exact hab (e.symm.injective (Subtype.ext heq))
  have hconstant := sunflower_transversals_constant hq g K hpair
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have heq := congrArg Fin.val (hgi (hconstant a b))
  change 0 = 1 at heq
  omega

end SunflowerFoundation
