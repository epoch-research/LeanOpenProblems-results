import Submission.Interfaces

/-! A maximum cut, oriented so that its first side contains at least half of `T`. -/
namespace EG184.BlockProof
open Finset

private noncomputable def cross (E : Edges) (X Y : Finset ℕ) : ℕ :=
  ∑ x ∈ X, (Y ∩ nb E x).card

private lemma cross_comm (E : Edges) (X Y : Finset ℕ) : cross E X Y = cross E Y X := by
  classical
  let r (x y : ℕ) := y ∈ nb E x
  have below (y : ℕ) : X.bipartiteBelow r y = X ∩ nb E y := by
    ext x
    simp only [mem_bipartiteBelow, r, mem_inter, mem_nb]
    rw [Sym2.eq_swap (a := x) (b := y)]
  have above (x : ℕ) : Y.bipartiteAbove r x = Y ∩ nb E x := filter_mem_eq_inter
  simpa only [cross, above, below] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := X) (t := Y))

/-- Moving one vertex to the other side of a maximum cut cannot gain edges. -/
private lemma flip_bound {E : Edges} {U X : Finset ℕ} (hX : X ⊆ U)
    (hmax : ∀ Z ⊆ U, cross E Z (U \ Z) ≤ cross E X (U \ X))
    {t : ℕ} (ht : t ∈ X) (hnb : nb E t ⊆ U) (hloop : s(t,t) ∉ E) :
    deg E t ≤ 2 * ((U \ X) ∩ nb E t).card := by
  classical
  have he := hmax (X.erase t) ((erase_subset t X).trans hX)
  have hnot : t ∉ U \ X := fun h => (mem_sdiff.mp h).2 ht
  have h₁ : cross E (X.erase t) (U \ X) + ((U \ X) ∩ nb E t).card =
      cross E X (U \ X) := sum_erase_add _ _ ht
  have h₂ : cross E (X.erase t) (U \ X.erase t) =
      (X ∩ nb E t).card + cross E (X.erase t) (U \ X) := by
    rw [sdiff_erase (hX ht), cross_comm E (X.erase t) (insert t (U \ X)),
      cross_comm E (X.erase t) (U \ X)]
    simp [cross, sum_insert hnot, erase_inter, erase_eq_of_notMem, hloop]
  have h₃ := card_sdiff_add_card_inter (nb E t) X
  rw [inter_comm (nb E t) X] at h₃
  have h₄ : (U \ X) ∩ nb E t = nb E t \ X := by
    rw [sdiff_inter_right_comm, inter_eq_right.mpr hnb]
  rw [h₂] at he
  rw [← h₄] at h₃
  unfold deg
  omega

/-- `R` is the part of `T` on the chosen side, and `A` is the whole opposite side. -/
theorem cut_reservoir {E : Edges} {U T : Finset ℕ} {k : ℕ}
    (hTU : T ⊆ U) (huT : U.card ≤ 6 * T.card)
    (hn : ∀ t ∈ T, nb E t ⊆ U) (hd : ∀ t ∈ T, U.card ≤ k * deg E t)
    (hl : ∀ v : ℕ, s(v,v) ∉ E) :
    ∃ R A : Finset ℕ, R ⊆ T ∧ A ⊆ U ∧ Disjoint R A ∧ U.card ≤ 12 * R.card ∧
      ∀ t ∈ R, U.card ≤ (2*k) * (A ∩ nb E t).card := by
  classical
  let size (X : Finset ℕ) := cross E X (U \ X)
  obtain ⟨X, hX', hm⟩ := exists_max_image U.powerset size U.powerset_nonempty
  have hX := mem_powerset.mp hX'
  have hmax (Z) (hZ : Z ⊆ U) : size Z ≤ size X := hm Z (mem_powerset.mpr hZ)
  have choose_side (Z : Finset ℕ) (hZ : Z ⊆ U) (hsize : size Z = size X)
      (hrich : T.card ≤ 2 * (T ∩ Z).card) :
      ∃ R A : Finset ℕ, R ⊆ T ∧ A ⊆ U ∧ Disjoint R A ∧ U.card ≤ 12 * R.card ∧
        ∀ t ∈ R, U.card ≤ (2*k) * (A ∩ nb E t).card := by
    refine ⟨T ∩ Z, U \ Z, inter_subset_left, sdiff_subset,
      disjoint_of_subset_left inter_subset_right disjoint_sdiff, by omega, ?_⟩
    intro t ht
    obtain ⟨htT, htZ⟩ := mem_inter.mp ht
    have hf := flip_bound hZ (fun W hw => (hmax W hw).trans_eq hsize.symm) htZ (hn t htT) (hl t)
    calc
      U.card ≤ k * deg E t := hd t htT
      _ ≤ k * (2 * ((U \ Z) ∩ nb E t).card) := Nat.mul_le_mul_left k hf
      _ = _ := by ring
  by_cases h : T.card ≤ 2 * (T ∩ X).card
  · exact choose_side X hX rfl h
  · apply choose_side (U \ X) sdiff_subset
    · change cross E (U \ X) (U \ (U \ X)) = cross E X (U \ X)
      rw [Finset.sdiff_sdiff_eq_self hX, cross_comm]
    · have he : T ∩ (U \ X) = T \ X := by
        rw [← inter_sdiff_assoc, inter_eq_left.mpr hTU]
      rw [he]
      have hh := card_sdiff_add_card_inter T X
      omega

end EG184.BlockProof
