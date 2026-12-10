import FormalConjecturesUtil

/-!
# Choosing one element from each pair in two partitions

View `i : I` as an edge between `p i : P` and `q i : Q`. When every vertex has two
incident edges, Hall's theorem gives a matching covering both sides. Choosing one edge
for each matched pair works even if the two edges have the same endpoints.
-/

namespace Erdos184.Bip

/-- The preimage of a finset under a map with two-element fibers has twice its size. -/
private theorem card_preimage_of_pairs {I P : Type*} [Fintype I] [DecidableEq P]
    (p : I → P) (hp : ∀ x : P, (Finset.univ.filter (p · = x)).card = 2) (X : Finset P) :
    (Finset.univ.filter (fun i => p i ∈ X)).card = X.card * 2 := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.sum_const_nat (fun x _ => hp x)

/-- Given two partitions of `I` into pairs, choose a red set containing exactly one
member of every pair in each partition. -/
theorem choose_pair_colors {I P Q : Type*} [Fintype I] [Fintype P] [Fintype Q]
    [DecidableEq I] [DecidableEq P] [DecidableEq Q] (p : I → P) (q : I → Q)
    (hp : ∀ x : P, (Finset.univ.filter (p · = x)).card = 2)
    (hq : ∀ y : Q, (Finset.univ.filter (q · = y)).card = 2) :
    ∃ R : Finset I, (∀ x : P, (R.filter (p · = x)).card = 1) ∧
      (∀ y : Q, (R.filter (q · = y)).card = 1) := by
  classical
  let N (x : P) : Finset Q := (Finset.univ.filter (p · = x)).image q
  have hall (X : Finset P) : X.card ≤ (X.biUnion N).card := by
    have hsub : Finset.univ.filter (fun i => p i ∈ X) ⊆
        Finset.univ.filter (fun i => q i ∈ X.biUnion N) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Finset.mem_biUnion.mpr ⟨p i, hi, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩
    have hle := Finset.card_le_card hsub
    rw [card_preimage_of_pairs p hp, card_preimage_of_pairs q hq] at hle
    omega
  obtain ⟨m, hm, hmN⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have hcard : Fintype.card P = Fintype.card Q := by
    have hP := card_preimage_of_pairs p hp Finset.univ
    have hQ := card_preimage_of_pairs q hq Finset.univ
    simp at hP hQ
    omega
  have hbij := (Fintype.bijective_iff_injective_and_card m).mpr ⟨hm, hcard⟩
  have hex (x : P) : ∃ i : I, p i = x ∧ q i = m x := by
    simpa [N] using hmN x
  choose rep hrepP hrepQ using hex
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · intro x
    simp [Finset.filter_image, hrepP, Finset.filter_eq']
  · intro y
    obtain ⟨x, rfl⟩ := hbij.2 y
    simp [Finset.filter_image, hrepQ, hm.eq_iff, Finset.filter_eq']

end Erdos184.Bip
