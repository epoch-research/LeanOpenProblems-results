import FormalConjecturesUtil

/-!
# Sunflower bounds for transversal families

A nontrivial sunflower of graphs of functions has a coordinate at which all
of its functions take different values.
-/

namespace SunflowerLowerBounds

/-- Two distinct graphs in a sunflower force an injective coordinate. -/
theorem exists_injective_coordinate {ι β : Type*} {G : Set (ι → β)}
    (hG : G.Nontrivial)
    (hsun : IsSunflower (Set.univ.graphOn '' G)) :
    ∃ i, Set.InjOn (fun g : ι → β => g i) G := by
  classical
  obtain ⟨g, hg, h, hh, hgh⟩ := hG
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ h i := by
    by_contra hn
    push Not at hn
    exact hgh (funext hn)
  obtain ⟨K, hK⟩ := hsun
  have hbase : Set.univ.graphOn g ∩ Set.univ.graphOn h = K :=
    hK (Set.mem_image_of_mem _ hg) (Set.mem_image_of_mem _ hh)
      (fun heq => hgh (Set.graphOn_univ_injective heq))
  have hnot : ∀ b, (i, b) ∉ K := by
    intro b hb
    rw [← hbase] at hb
    have hg' : g i = b := by simpa using hb.1
    have hh' : h i = b := by simpa using hb.2
    exact hi (hg'.trans hh'.symm)
  refine ⟨i, ?_⟩
  intro a ha b hb hab
  by_contra hne
  have hpair : Set.univ.graphOn a ∩ Set.univ.graphOn b = K :=
    hK (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
      (fun heq => hne (Set.graphOn_univ_injective heq))
  apply hnot (a i)
  rw [← hpair]
  simp [hab]

/-- A sunflower of graphs over a finite alphabet has at most as many petals
as the alphabet, unless it has at most one petal. -/
theorem cardinal_bound {ι β : Type*} [Finite β] {G : Set (ι → β)}
    (hG : G.Finite) (hlarge : 1 < G.ncard)
    (hsun : IsSunflower (Set.univ.graphOn '' G)) :
    G.ncard ≤ Nat.card β := by
  obtain ⟨i, hi⟩ := exists_injective_coordinate
    ((Set.one_lt_ncard hG).mp hlarge) hsun
  rw [← hi.ncard_image]
  simpa using Set.ncard_le_ncard
    (Set.subset_univ ((fun g : ι → β => g i) '' G)) (Set.finite_univ)

/-- The complete family of transversals over `q` choices is `n`-uniform,
has size `q ^ n`, and has no sunflower of more than `max q 1` petals. -/
theorem transversal_counterexample (n q k : ℕ) (hk : 1 < k) (hq : q < k) :
    ∃ F : Set (Set (Fin n × Fin q)),
      (∀ A ∈ F, A.ncard = n) ∧ F.ncard = q ^ n ∧
      ¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  let graph : (Fin n → Fin q) → Set (Fin n × Fin q) := Set.univ.graphOn
  have hinj : Function.Injective graph := Set.graphOn_univ_injective
  refine ⟨Set.range graph, ?_, ?_, ?_⟩
  · rintro A ⟨g, rfl⟩
    simp [graph]
  · rw [Set.ncard_range_of_injective hinj]
    simp [Nat.card_eq_fintype_card]
  · rintro ⟨S, hSF, hcard, hsun⟩
    let G : Set (Fin n → Fin q) := graph ⁻¹' S
    have himage : graph '' G = S := Set.image_preimage_eq_of_subset hSF
    have hGcard : G.ncard = k := by
      rw [← hinj.injOn.ncard_image, himage, hcard]
    have hbound := cardinal_bound (Set.toFinite G)
      (show 1 < G.ncard by omega)
      (show IsSunflower (Set.univ.graphOn '' G) by
        change IsSunflower (graph '' G)
        rw [himage]
        exact hsun)
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hbound
    omega

end SunflowerLowerBounds
