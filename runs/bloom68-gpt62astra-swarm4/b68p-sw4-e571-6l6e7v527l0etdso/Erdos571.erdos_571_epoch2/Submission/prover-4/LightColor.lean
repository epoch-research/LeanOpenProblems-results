import Submission.LightDefs

/-! # Role colorings and fixed anchors for a light batch -/

namespace Erdos571.Anchor

open Finset

universe u
variable {V : Type u}

open scoped Classical in
/-- On the image of an injective tuple the coloring is forced; off the image every
color is allowed independently. -/
private lemma card_role_colorings {I : Type*} [Fintype I] [Nonempty I] [Fintype V]
    (p : I → V) (hp : Function.Injective p) :
    (univ.filter (fun c : V → I => ∀ i, c (p i) = i)).card =
      Fintype.card I ^ (Fintype.card V - Fintype.card I) := by
  classical
  let S := univ.image p
  let choices (v : V) : Finset I := if v ∈ S then {Function.invFun p v} else univ
  have hin (i : I) : p i ∈ S := mem_image_of_mem p (mem_univ i)
  have hleft := Function.leftInverse_invFun hp
  have heq : univ.filter (fun c : V → I => ∀ i, c (p i) = i) = Fintype.piFinset choices := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hc v
      by_cases hv : v ∈ S
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
        simp [choices, hin, hc, hleft i]
      · simp [choices, hv]
    · intro hc i
      simpa [choices, hin, hleft i] using hc (p i)
  rw [heq, Fintype.card_piFinset]
  calc
    _ = ∏ v, (if v ∈ Sᶜ then Fintype.card I else 1) := by
      refine prod_congr rfl fun v _ => ?_
      by_cases hv : v ∈ S <;> simp [choices, hv]
    _ = _ := by
      rw [Fintype.prod_ite_mem Sᶜ (fun _ => Fintype.card I), prod_const, card_compl]
      simp [S, card_image_of_injective _ hp]

/-- Double counting incidences with all colorings retains at least the fraction `r⁻ʳ`
when there are `r` roles. -/
private lemma exists_large_role_coloring {I : Type*} [Fintype I] [Nonempty I] [Fintype V]
    (P : Finset (I → V)) (hinj : ∀ p ∈ P, Function.Injective p) :
    ∃ (c : V → I) (Q : Finset (I → V)), Q ⊆ P ∧ (∀ p ∈ Q, ∀ i, c (p i) = i) ∧
      P.card ≤ Fintype.card I ^ Fintype.card I * Q.card := by
  classical
  let r := Fintype.card I
  let n := Fintype.card V
  let R (p : I → V) (c : V → I) := ∀ i, c (p i) = i
  let Q (c : V → I) := P.bipartiteBelow R c
  obtain ⟨c, _, hmax⟩ := exists_max_image univ (fun c => (Q c).card) univ_nonempty
  have hcount := card_mul_le_card_mul R (s := P) (t := univ) (m := r ^ (n - r))
    (fun p hp => (card_role_colorings p (hinj p hp)).ge) hmax
  have hdc : P.card * r ^ (n - r) ≤ r ^ n * (Q c).card := by
    simpa only [card_univ, Fintype.card_fun, r, n] using hcount
  have hr : 0 < r := Fintype.card_pos
  refine ⟨c, Q c, filter_subset _ _, fun p hp => (mem_filter.mp hp).2, ?_⟩
  change P.card ≤ r ^ r * (Q c).card
  refine Nat.le_of_mul_le_mul_right (c := r ^ (n - r)) ?_ (pow_pos hr _)
  calc
    _ ≤ r ^ n * (Q c).card := hdc
    _ ≤ r ^ (r + (n - r)) * (Q c).card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by omega))
    _ = _ := by rw [pow_add]; ac_rfl

private lemma lightBatch_of_subset {G : SimpleGraph V} {k L : ℕ} {U P : Finset (Seq V (k+2))}
    (batch : LightBatch G k L P) (hUP : U ⊆ P) : LightBatch G k L U := by
  classical
  refine ⟨fun p hp => batch.walking p (hUP hp), fun p hp => batch.injective p (hUP hp), ?_⟩
  intro s l hs hl hk x y
  apply le_trans _ (batch.light s l hs hl hk x y)
  apply card_le_card
  exact filter_subset_filter _ (image_mono _ hUP)

/-- Fix a role-separating coloring, then a most frequent ordered pair of endpoints.
The two restrictions cost factors at most `(k+3)^(k+3)` and `|V|²`, respectively. -/
theorem light_fix_anchors (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
      (L : ℕ) (P : Finset (Seq V (k+2))), LightBatch G k L P →
      ∃ z w : V, ∃ U : Finset (Seq V (k+2)), U ⊆ P ∧ LightBatch G k L U ∧
        RoleSeparated U ∧ (∀ p ∈ U, p 0 = z ∧ p (Fin.last (k+2)) = w) ∧
        P.card ≤ C * Fintype.card V ^ 2 * U.card := by
  classical
  refine ⟨(k+3)^(k+3), by positivity, ?_⟩
  intro V _ _ G L P batch
  obtain ⟨c, Q, hQP, hcolor, hc⟩ := exists_large_role_coloring P batch.injective
  let ends (p : Seq V (k+2)) := (p 0, p (Fin.last (k+2)))
  let fiber (e : V × V) := Q.filter (fun p => ends p = e)
  obtain ⟨e, _, hmax⟩ := exists_max_image univ (fun e => (fiber e).card) univ_nonempty
  have hcard : Q.card ≤ Fintype.card V ^ 2 * (fiber e).card := by
    have h := card_le_mul_card_image_of_maps_to (s := Q) (f := ends)
      (fun _ _ => mem_univ _) (fiber e).card hmax
    simpa only [card_univ, Fintype.card_prod, sq, Nat.mul_comm (fiber e).card] using h
  have hUQ : fiber e ⊆ Q := filter_subset _ _
  have hUP : fiber e ⊆ P := hUQ.trans hQP
  refine ⟨e.1, e.2, fiber e, hUP, lightBatch_of_subset batch hUP, ?_, ?_, ?_⟩
  · intro p hp q hq i j hij
    exact (hcolor p (hUQ hp) i).symm.trans ((congrArg c hij).trans (hcolor q (hUQ hq) j))
  · intro p hp
    have h : ends p = e := (mem_filter.mp hp).2
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · calc
      P.card ≤ (k+3)^(k+3) * Q.card := by simpa only [Fintype.card_fin] using hc
      _ ≤ (k+3)^(k+3) * (Fintype.card V ^ 2 * (fiber e).card) := Nat.mul_le_mul_left _ hcard
      _ = _ := (Nat.mul_assoc _ _ _).symm

end Erdos571.Anchor
