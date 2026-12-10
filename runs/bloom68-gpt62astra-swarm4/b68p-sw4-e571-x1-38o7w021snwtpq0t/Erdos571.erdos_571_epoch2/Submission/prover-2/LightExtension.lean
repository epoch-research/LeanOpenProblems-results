import Submission.LightPacking

/-! Cost of extending a discarded short row and the single-length selection step. -/

namespace Erdos571.Lift.LightCounting
open Finset

variable {V : Type} [Fintype V] {j : ℕ}

/-- Each of the two losses (nonadmissible and heavy rows) gets at most half the
error budget.  The `+1` lets us work uniformly even for a zero input precision. -/
def prec (S : ℕ) := 2*(S+1)

/-- Precision requested recursively for shorter rows. There are `2*(j-1)` tests;
free extensions cost at most an extra factor `K^j` in the normalized count. -/
def shortPrec (j K S : ℕ) := ((j-1)*2*prec S)*K^j

open Classical in
private theorem extend_loss (G : SimpleGraph V) [DecidableRel G.Adj] (j K D T t a : ℕ)
    (hK : 1 ≤ K) (hmax : ∀ v, G.degree v ≤ K*D) (ha : a+t ≤ j) (B : Finset (Row V t))
    (hB : (T*K^j)*B.card ≤ Fintype.card V * D^t) :
    T * ((Row.paths G j).filter fun p => p.sub a t ha ∈ B).card ≤ Fintype.card V * D^j := by
  calc
    _ ≤ T*(B.card*(K*D)^(j-t)) := Nat.mul_le_mul_left T (Row.extend_sub_le G (K*D) j t a hmax ha B)
    _ = ((T*K^(j-t))*B.card)*D^(j-t) := by rw [mul_pow]; ac_rfl
    _ ≤ ((T*K^j)*B.card)*D^(j-t) := by
      gcongr
      exact Nat.sub_le ..
    _ ≤ (Fintype.card V * D^t)*D^(j-t) := Nat.mul_le_mul_right _ hB
    _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (show t ≤ j by omega)]

open Classical in
/-- Sum the costs of failing any of the proper prefix or suffix tests. -/
theorem nonadm_loss (G : SimpleGraph V) [DecidableRel G.Adj] (j K D S : ℕ) (g : ∀ t, Finset (Row V t))
    (hj : 2 ≤ j) (hK : 1 ≤ K) (hmax : ∀ v, G.degree v ≤ K*D)
    (hg : ∀ t, 1 ≤ t → t < j → shortPrec j K S * ((Row.paths G t) \ g t).card ≤ Fintype.card V * D^t) :
    prec S * ((Row.paths G j) \ adm G j g).card ≤ Fintype.card V * D^j := by
  let T := (j-1)*2*prec S
  let U (i : Fin (j-1)) := (Row.paths G j).filter fun p => pre p i ∈ (Row.paths G (i.val+1) \ g _)
  let W (i : Fin (j-1)) := (Row.paths G j).filter fun p => suf p i ∈ (Row.paths G (j-(i.val+1)) \ g _)
  have hsub : (Row.paths G j) \ adm G j g ⊆ univ.biUnion (fun i => U i ∪ W i) := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    by_contra hu
    apply hn (mem_adm.mpr ⟨hp, ?_⟩)
    intro i
    constructor
    · by_contra h
      exact hu (mem_biUnion.mpr ⟨i, mem_univ _, mem_union_left _ (mem_filter.mpr ⟨hp,
        mem_sdiff.mpr ⟨Row.mem_paths.mpr (Row.sub_path (Row.mem_paths.mp hp) ..), h⟩⟩)⟩)
    · by_contra h
      exact hu (mem_biUnion.mpr ⟨i, mem_univ _, mem_union_right _ (mem_filter.mpr ⟨hp,
        mem_sdiff.mpr ⟨Row.mem_paths.mpr (Row.sub_path (Row.mem_paths.mp hp) ..), h⟩⟩)⟩)
  have hU (i : Fin (j-1)) : T*(U i).card ≤ Fintype.card V * D^j :=
    extend_loss G j K D T (i.val+1) 0 hK hmax (by omega) _ (hg _ (by omega) (by omega))
  have hW (i : Fin (j-1)) : T*(W i).card ≤ Fintype.card V * D^j :=
    extend_loss G j K D T (j-(i.val+1)) (i.val+1) hK hmax (by omega) _ (hg _ (by omega) (by omega))
  have h : T*((Row.paths G j) \ adm G j g).card ≤ (j-1)*(2*(Fintype.card V * D^j)) := calc
    _ ≤ T * ∑ i, (U i ∪ W i).card := Nat.mul_le_mul_left T ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ i, T*(U i ∪ W i).card := mul_sum ..
    _ ≤ ∑ _i : Fin (j-1), 2*(Fintype.card V * D^j) := by
      apply sum_le_sum
      intro i _
      have hcard := Nat.mul_le_mul_left T (card_union_le (U i) (W i))
      rw [Nat.mul_add] at hcard
      have := Nat.add_le_add (hU i) (hW i)
      omega
    _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left (c := (j-1)*2) _ (by omega)
  simpa only [T, Nat.mul_assoc] using h

open Classical in
/-- Retain whole fibers, never just selected representatives of a heavy pair. -/
private noncomputable def keep (U : Finset (Row V j)) (N : ℕ) :=
  U.filter fun p => (fiber U p.first p.last).card ≤ N

omit [Fintype V] in
private theorem keep_bound (U : Finset (Row V j)) (N : ℕ) (x y : V) : (fiber (keep U N) x y).card ≤ N := by
  classical
  by_cases h : (fiber U x y).card ≤ N
  · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans h
  · have he : fiber (keep U N) x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, hx, hy⟩ := mem_fiber.mp hp
      exact h (hx ▸ hy ▸ (mem_filter.mp hp).2)
    simp [he]

open Classical in
/-- Supply `hheavy` using the common-neighbor contradiction for this host. Together
with admissibility, it controls the full exceptional set at length `j`. -/
theorem step_at (G : SimpleGraph V) [DecidableRel G.Adj] (j K D M L S : ℕ)
    (hj : 2 ≤ j) (hK : 1 ≤ K) (hmax : ∀ v, G.degree v ≤ K*D)
    (hprev : ∀ t, 1 ≤ t → t < j → LightAt G t M (shortPrec j K S) D)
    (hheavy : ∀ (B : Finset (Row V j)) (P : Finset (Row V (j-1))), B ⊆ Row.paths G j →
      (∀ p ∈ B, Rich G j L p.first p.last) → (∀ p ∈ B, p.sub 1 (j-1) (by omega) ∈ P) →
      P ⊆ Row.paths G (j-1) → (∀ x y : V, (fiber P x y).card ≤ M) →
      prec S * B.card ≤ Fintype.card V * D^j) : LightAt G j (L*cost j M) S D := by
  have hex (t : ℕ) : ∃ g : Finset (Row V t), 1 ≤ t → t < j → g ⊆ Row.paths G t ∧
      shortPrec j K S * ((Row.paths G t) \ g).card ≤ Fintype.card V * D^t ∧
      ∀ x y, (fiber g x y).card ≤ M := by
    by_cases ht : 1 ≤ t ∧ t < j
    · obtain ⟨g, hs, he, hf⟩ := hprev t ht.1 ht.2
      exact ⟨g, fun _ _ => ⟨hs, he, hf⟩⟩
    · exact ⟨∅, fun h₁ h₂ => (ht ⟨h₁,h₂⟩).elim⟩
  choose g hg using hex
  have hsize (t : ℕ) (ht : 1 ≤ t) (hlt : t < j) := (hg t ht hlt).2.2
  let U := adm G j g
  let N := L*cost j M
  let Z := keep U N
  have hZ : Z ⊆ U := filter_subset ..
  have hU : U ⊆ Row.paths G j := adm_subset ..
  have hrich (p : Row V j) (hp : p ∈ U \ Z) : Rich G j L p.first p.last := by
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hp
    apply rich_of_large G g M L hsize
    exact lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hu,h⟩))
  have hsuf (p : Row V j) (hp : p ∈ U \ Z) : p.sub 1 (j-1) (by omega) ∈ g (j-1) :=
    ((mem_adm.mp (mem_sdiff.mp hp).1).2 (⟨0, by omega⟩ : Fin (j-1))).2
  have heavy := hheavy (U \ Z) (g (j-1)) (sdiff_subset.trans hU) hrich hsuf
    (hg (j-1) (by omega) (by omega)).1 (hsize _ (by omega) (by omega))
  have nonadm := nonadm_loss G j K D S g hj hK hmax (fun t ht hlt => (hg t ht hlt).2.1)
  change prec S * ((Row.paths G j) \ U).card ≤ _ at nonadm
  refine ⟨Z, hZ.trans hU, ?_, keep_bound U N⟩
  have hc : ((Row.paths G j) \ Z).card ≤ ((Row.paths G j) \ U).card + (U \ Z).card := by
    rw [← sdiff_union_sdiff_cancel hU hZ]
    exact card_union_le ..
  have htot : prec S * ((Row.paths G j) \ Z).card ≤ Fintype.card V * D^j + Fintype.card V * D^j :=
    (Nat.mul_le_mul_left (prec S) hc).trans (by
      rw [Nat.mul_add]; exact Nat.add_le_add nonadm heavy)
  have hle : 2*S ≤ prec S := by simp [prec, Nat.mul_add]
  have hfinal := (Nat.mul_le_mul_right (((Row.paths G j) \ Z).card) hle).trans htot
  rw [Nat.mul_assoc] at hfinal
  omega

end Erdos571.Lift.LightCounting
