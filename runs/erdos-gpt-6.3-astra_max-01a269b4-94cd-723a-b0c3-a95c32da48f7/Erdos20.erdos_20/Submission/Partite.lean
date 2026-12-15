import Submission.Reduction

/-!
# Partite reduction by counting colorings

A bound on partite counterexamples suffices up to a factor `n^n / n!`, hence `4^n`.
The partite condition used below is inherited by links.
-/

namespace Erdos20
open Set

variable {α : Type} {F : Set (Set α)} {n k : ℕ}

/-- Every member uses exactly one point of each of the same color classes. -/
def Partite (F : Set (Set α)) : Prop :=
  ∃ c : α → ℕ, (∀ A ∈ F, InjOn c A) ∧ ∀ A ∈ F, ∀ D ∈ F, c '' A = c '' D

theorem Partite.petals {B : Set α} (p : Partite F) : Partite (petals F B) := by
  obtain ⟨c, hi, he⟩ := p
  have hs (A : Set α) (ha : A ∈ above F B) : c '' (A \ B) = (c '' A) \ (c '' B) := by
    ext x
    constructor
    · rintro ⟨a, ⟨ha', hba⟩, rfl⟩
      refine ⟨⟨a, ha', rfl⟩, ?_⟩
      rintro ⟨b, hb, h⟩
      exact hba ((hi A ha.1 (ha.2 hb) ha' h) ▸ hb)
    · rintro ⟨⟨a, ha', rfl⟩, hx⟩
      exact ⟨a, ⟨ha', fun h => hx ⟨a, h, rfl⟩⟩, rfl⟩
  refine ⟨c, ?_, ?_⟩
  · rintro _ ⟨A, ha, rfl⟩
    exact (hi A ha.1).mono sdiff_subset
  · rintro _ ⟨A, ha, rfl⟩ _ ⟨D, hd, rfl⟩
    rw [hs A ha, hs D hd, he A ha.1 D hd.1]

/-- Only partite families have to be tested for spread. -/
def PartiteSpreadBound (k r : ℕ) : Prop := ∀ {α : Type} {n : ℕ} {F : Set (Set α)},
  0 < n → 0 < F.ncard → Avoids F n k → Partite F → ¬ Spread r F

theorem Avoids.partite_pow {r : ℕ} (hs : PartiteSpreadBound k r) (h : Avoids F n k)
    (hp : Partite F) : F.ncard ≤ r ^ n := by
  exact h.pow_of_hereditary Partite (fun p => p.petals) (fun hn hf ha => hs hn hf ha) hp

private theorem card_subtype (S : Set α) [Fintype S] : Fintype.card S = S.ncard := by
  rw [← Set.ncard_coe S, ncard_univ, Nat.card_eq_fintype_card]

private noncomputable def extendColor (hn : 0 < n) {U : Set α} (c : U → Fin n) : α → Fin n := by
  classical
  exact fun x => if h : x ∈ U then c ⟨x, h⟩ else ⟨0, hn⟩

open Classical in
private theorem count_rainbow (hn : 0 < n) {U A : Set α} (hu : U.Finite) (ha : A ⊆ U)
    (hc : A.ncard = n) [Fintype U] :
    n.factorial * n ^ (U.ncard - n) ≤
      ∑ c : U → Fin n, if InjOn (extendColor hn c) A then 1 else 0 := by
  classical
  let : Fintype A := (hu.subset ha).fintype
  let : Fintype (U \ A : Set α) := hu.sdiff.fintype
  let C := (A ≃ Fin n) × ((U \ A : Set α) → Fin n)
  let g : C → (U → Fin n) := fun z x =>
    if h : x.val ∈ A then z.1 ⟨_, h⟩ else z.2 ⟨_, x.property, h⟩
  have hg (z : C) : InjOn (extendColor hn (g z)) A := by
    intro x hx y hy he
    simp only [extendColor, g, dif_pos hx, dif_pos hy, dif_pos (ha hx), dif_pos (ha hy)] at he
    exact congrArg Subtype.val (z.1.injective he)
  have hgi : Function.Injective g := by
    intro z z' he
    apply Prod.ext
    · apply Equiv.ext
      intro x
      simpa only [g, dif_pos x.property] using congrFun he ⟨_, ha x.property⟩
    · funext x
      simpa only [g, dif_neg x.property.2] using congrFun he ⟨_, x.property.1⟩
  have heq : Fintype.card C = n.factorial * n ^ (U.ncard - n) := by
    dsimp [C]
    rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivFinOfCardEq
      ((card_subtype A).trans hc)), Fintype.card_fun, Fintype.card_fin, card_subtype A,
      card_subtype (U \ A), ncard_sdiff' ha hu, hc]
  rw [← heq, ← Finset.card_filter]
  exact (Fintype.card_le_of_injective (fun z => (⟨g z, Finset.mem_filter.2
    ⟨Finset.mem_univ _, hg z⟩⟩ : ↥(Finset.univ.filter fun c : U → Fin n =>
      InjOn (extendColor hn c) A))) (fun _ _ he => hgi (congrArg Subtype.val he))).trans
        (le_of_eq (Fintype.card_coe _))

private theorem pow_self_le (n : ℕ) : n ^ n ≤ n.factorial * 4 ^ n := by
  have h (m : ℕ) : n ^ m ≤ (n + 1).ascFactorial m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.ascFactorial_succ, mul_comm]
      exact Nat.mul_le_mul (by omega) ih
  have hi := h n
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at hi
  apply hi.trans
  apply Nat.mul_le_mul_left
  convert Nat.choose_le_two_pow (n + n) n using 1
  rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow, pow_add]

/-- Transfer any upper bound `b` for partite families to arbitrary families. -/
theorem Avoids.partite_transfer (h : Avoids F n k) (hn : 0 < n) {b : ℕ}
    (hb : ∀ G : Set (Set α), Avoids G n k → Partite G → G.ncard ≤ b) :
    F.ncard ≤ b * 4 ^ n := by
  classical
  by_cases hf : F.Nonempty
  · let U := ⋃₀ F
    have hu : U.Finite := h.finite.sUnion h.small
    let : Fintype U := hu.fintype
    let E := h.finite.toFinset
    have em (A : Set α) : A ∈ E ↔ A ∈ F := h.finite.mem_toFinset
    let P := fun (c : U → Fin n) (A : Set α) => InjOn (extendColor hn c) A
    have ht (c : U → Fin n) : ∑ A ∈ E, (if P c A then 1 else 0 : ℕ) ≤ b := by
      let G := E.filter (P c)
      have hsub : (G : Set (Set α)) ⊆ F := fun A ha =>
        (em A).1 (Finset.mem_filter.1 ha).1
      have hav : Avoids (G : Set (Set α)) n k :=
        ⟨G.finite_toSet, fun A ha => h.small A (hsub ha), fun A ha => h.rank_eq A (hsub ha),
          fun ⟨S, hs, hc, hk⟩ => h.free ⟨S, hs.trans hsub, hc, hk⟩⟩
      have him (A : Set α) (ha : A ∈ G) : extendColor hn c '' A = univ := by
        apply Set.eq_of_subset_of_ncard_le (subset_univ _)
        rw [(show InjOn (extendColor hn c) A from (Finset.mem_filter.1 ha).2).ncard_image,
          h.rank_eq _ (hsub ha), ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hp : Partite (G : Set (Set α)) := by
        refine ⟨Fin.val ∘ extendColor hn c, fun A ha => ?_, fun A ha D hd => ?_⟩
        · intro x hx y hy he
          exact (show InjOn (extendColor hn c) A from (Finset.mem_filter.1 ha).2)
            hx hy (Fin.ext he)
        · rw [Set.image_comp, Set.image_comp, him _ ha, him _ hd]
      rw [← Finset.card_filter]
      exact (ncard_coe_finset G).symm.le.trans (hb _ hav hp)
    have hsum : F.ncard * (n.factorial * n ^ (U.ncard - n)) ≤ n ^ U.ncard * b := by
      calc
        _ = ∑ _A ∈ E, n.factorial * n ^ (U.ncard - n) := by
          simp [E, Set.ncard_eq_toFinset_card F h.finite]
        _ ≤ ∑ A ∈ E, ∑ c : U → Fin n, (if P c A then 1 else 0 : ℕ) := by
          apply Finset.sum_le_sum
          intro A ha
          exact count_rainbow hn hu (Set.subset_sUnion_of_mem ((em A).1 ha))
            (h.rank_eq _ ((em A).1 ha))
        _ = ∑ c : U → Fin n, ∑ A ∈ E, (if P c A then 1 else 0 : ℕ) := Finset.sum_comm
        _ ≤ ∑ _c : U → Fin n, b := Finset.sum_le_sum fun c _ => ht c
        _ = _ := by simp [card_subtype U]
    obtain ⟨A, ha⟩ := hf
    have hle : n ≤ U.ncard := (h.rank_eq _ ha).symm.le.trans
      (Set.ncard_le_ncard (Set.subset_sUnion_of_mem ha) hu)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n.factorial * n ^ (U.ncard - n) by positivity)
    refine hsum.trans ?_
    calc
      _ = (n ^ n * n ^ (U.ncard - n)) * b := by rw [← pow_add, Nat.add_sub_of_le hle]
      _ ≤ (n.factorial * 4 ^ n * n ^ (U.ncard - n)) * b := by gcongr; exact pow_self_le n
      _ = _ := by ring
  · simp [Set.not_nonempty_iff_eq_empty.1 hf]

end Erdos20
