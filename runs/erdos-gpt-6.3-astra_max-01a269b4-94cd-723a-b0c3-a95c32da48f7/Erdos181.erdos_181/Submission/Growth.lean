import Submission.Rate

/-!
# Bounds from below and the exponential rate of the Ramsey numbers of cubes

Take the union of two cliques for the first colour. For the second colour,
pair vertices of the cube along a fixed coordinate: every pair would have to
use one vertex of the smaller clique. This gives the lower bound
`3 * 2 ^ n - 1` for dimension `n + 1`.
-/

namespace Erdos181
open Finset SimpleGraph Filter Topology

private lemma at_ramsey (n : ℕ) :
    ∀ G : SimpleGraph (Fin (diagonalGraphRamsey (hypercube n))),
      (hypercube n).IsContained G ∨ (hypercube n).IsContained Gᶜ := by
  let s := {m : ℕ | ∀ G : SimpleGraph (Fin m),
      (hypercube n).IsContained G ∨ (hypercube n).IsContained Gᶜ}
  exact Nat.sInf_mem (s := s) ⟨_, ramsey_witness n⟩

lemma ramsey_order (n : ℕ) : 2^n ≤ diagonalGraphRamsey (hypercube n) := by
  rcases at_ramsey n ⊤ with h | h <;> obtain ⟨f⟩ := h <;>
    simpa only [Fintype.card_fin, card_vertex] using
      Fintype.card_le_of_injective f.toHom f.injective

namespace Lower
variable {n m : ℕ}

lemma constant {P : Vertex n → Prop}
    (h : ∀ u v, (hypercube n).Adj u v → (P u ↔ P v)) (u v : Vertex n) : P u ↔ P v := by
  suffices ∀ a, P u ↔ P (Hamming.flip u a) by
    simpa using this (Hamming.diff u v)
  intro a
  induction a using Finset.induction_on with
  | empty => rw [show Hamming.flip u ∅ = u by ext; simp [Hamming.flip]]
  | @insert i a hi ih =>
      refine ih.trans (h _ _ (adj_iff_star.mpr ⟨i, ?_⟩).symm)
      ext j
      by_cases he : j = i <;> simp [Hamming.flip, star_apply, he, hi]

def cliques (s : Finset (Fin m)) : SimpleGraph (Fin m) where
  Adj x y := x ≠ y ∧ (x ∈ s ↔ y ∈ s)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

lemma red (s : Finset (Fin m)) (hs : #s < 2^n) (ht : m - #s < 2^n) :
    ¬ (hypercube n).IsContained (cliques s) := by
  rintro ⟨f⟩
  let u : Vertex n := fun _ ↦ false
  have hh (v : Vertex n) : f.toHom v ∈ s ↔ f.toHom u ∈ s :=
    constant (P := fun v ↦ f.toHom v ∈ s) (fun _ _ huv ↦ (f.toHom.map_adj huv).2) v u
  by_cases h : f.toHom u ∈ s
  · apply hs.not_ge
    rw [← card_vertex, ← card_univ]
    exact card_le_card_of_injOn f.toHom (fun v _ ↦ (hh v).mpr h) f.injective.injOn
  · have he : #sᶜ = m - #s := by rw [Finset.card_compl, Fintype.card_fin]
    apply ht.not_ge
    rw [← he, ← card_vertex, ← card_univ]
    exact card_le_card_of_injOn f.toHom
      (fun v _ ↦ mem_compl.mpr (mt (hh v).mp h)) f.injective.injOn

lemma blue (s : Finset (Fin m)) (hs : #s < 2^n) :
    ¬ (hypercube (n+1)).IsContained (cliques s)ᶜ := by
  rintro ⟨f⟩
  let p (v : Vertex (n+1)) := f.toHom v ∈ s
  let a : Finset (Vertex (n+1)) := {v | p v}
  let b : Finset (Vertex (n+1)) := {v | ¬ p v}
  have ha : #a ≤ #s := card_le_card_of_injOn f.toHom
    (fun _ h ↦ (mem_filter.mp h).2) f.injective.injOn
  have hb : #b ≤ #a := by
    apply card_le_card_of_injOn (fun v ↦ star v 0)
    · intro v hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra h
      obtain ⟨hne, hn⟩ := (compl_adj _ _ _).mp
        (f.toHom.map_adj (adj_iff_star.mpr ⟨0, rfl⟩ :
          (hypercube (n+1)).Adj (star v 0) v))
      exact hn ⟨hne, iff_of_false h (mem_filter.mp hv).2⟩
    · intro v _ w _ he
      simpa using congrArg (fun z ↦ star z 0) he
  have he : #a + #b = 2^(n+1) :=
    (card_filter_add_card_filter_not (s := univ) p).trans (by rw [card_univ, card_vertex])
  rw [pow_succ] at he
  omega

end Lower

/-- The two-clique Ramsey lower bound. -/
theorem ramsey_lower (n : ℕ) :
    3 * 2^n - 1 ≤ diagonalGraphRamsey (hypercube (n+1)) := by
  by_contra! h
  let m := diagonalGraphRamsey (hypercube (n+1))
  change m < _ at h
  have hm : 2^(n+1) ≤ m := ramsey_order _
  rw [pow_succ] at hm
  have hn : 0 < 2^n := by positivity
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m)))
    (n := 2^n - 1) (by rw [card_univ, Fintype.card_fin]; omega)
  rcases at_ramsey _ (Lower.cliques s) with h' | h'
  · exact Lower.red s (by rw [pow_succ]; omega) (by rw [pow_succ]; omega) h'
  · exact Lower.blue s (by omega) h'

/-- The exponential growth rate is exactly two. -/
theorem ramsey_root_limit :
    Tendsto (fun n : ℕ ↦ (diagonalGraphRamsey (hypercube n) : ℝ) ^ ((n:ℝ)⁻¹))
      atTop (𝓝 2) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (2:ℝ)^n ≤ diagonalGraphRamsey (hypercube n) := by exact_mod_cast ramsey_order n
    refine ha.trans_le ?_
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (n:ℝ)⁻¹))
    rw [Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ) ≤ 2) hn.ne']
  · intro b hb
    obtain ⟨c, hc, hc'⟩ := exists_between hb
    filter_upwards [eventually_gt_atTop 0, ramsey_exponential hc] with n hn h
    refine lt_of_le_of_lt (Real.rpow_le_rpow (by positivity) h (by positivity)) ?_
    rwa [Real.pow_rpow_inv_natCast (by linarith : 0 ≤ c) hn.ne']

end Erdos181
