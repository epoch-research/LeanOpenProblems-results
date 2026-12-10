import Mathlib

/-! # A directed dependent random choice estimate for the seven roots

Sample three vertices with replacement.  We count ordered triples of roots, *also*
with replacement, and delete their first coordinates if they are bad.  Thus the
conclusion simultaneously applies to one-, two-, and three-root neighborhoods.
The relation need not be symmetric or loopless.  The estimate includes order zero.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]

/-- Ordered pairs in the relation. -/
def drcCount (R : V → V → Prop) : ℕ :=
  (univ.filter (fun p : V × V => R p.1 p.2)).card

/-- Common outneighbors of an ordered triple (allowing repeated roots). -/
def drcCommon (R : V → V → Prop) (s : Fin 3 → V) : Finset V :=
  univ.filter (fun y => ∀ i, R (s i) y)

/-- Seven distinct roots from which every triple has fifteen common choices. -/
def DRCSeven (R : V → V → Prop) : Prop := ∃ L : Finset V, 7 ≤ L.card ∧
  ∀ s : Fin 3 → V, (∀ i, s i ∈ L) → 15 ≤ (drcCommon R s).card

private def sampled (R : V → V → Prop) (t : Fin 3 → V) : Finset V :=
  univ.filter (fun x => ∀ i, R x (t i))

private def badTriples (R : V → V → Prop) : Finset (Fin 3 → V) :=
  univ.filter (fun s => (drcCommon R s).card < 15)

private def badIn (R : V → V → Prop) (t : Fin 3 → V) : Finset (Fin 3 → V) :=
  (badTriples R).filter (fun s => ∀ i, t i ∈ drcCommon R s)

private theorem drc_transpose {A B : Type*} (S : Finset A) (T : Finset B)
    (P : A → B → Prop) [Dec : ∀ a, DecidablePred (P a)] : (∑ a ∈ S, (T.filter (P a)).card) =
    ∑ b ∈ T, (S.filter (fun a => P a b)).card := by
  classical
  simp only [card_filter]
  exact sum_comm

private theorem triple_count (S : Finset V) :
    (univ.filter (fun t : Fin 3 → V => ∀ i, t i ∈ S)).card = S.card ^ 3 := by
  classical
  have h : (univ.filter (fun t : Fin 3 → V => ∀ i, t i ∈ S)) =
      Fintype.piFinset (fun _ : Fin 3 => S) := by ext; simp
  rw [h, Fintype.card_piFinset_const]

private theorem sample_sum (R : V → V → Prop) :
    (∑ t, (sampled R t).card) = ∑ x, (univ.filter (R x)).card ^ 3 := by
  classical
  unfold sampled
  refine (drc_transpose univ univ (fun (t : Fin 3 → V) (x : V) => ∀ i, R x (t i))).trans ?_
  apply sum_congr rfl
  intro x _
  simpa using triple_count (univ.filter (R x))

private theorem badIn_sum_le (R : V → V → Prop) :
    (∑ t, (badIn R t).card) ≤ (Fintype.card V)^3 * 15^3 := by
  classical
  unfold badIn
  refine le_trans (drc_transpose univ (badTriples R)
    (fun (t s : Fin 3 → V) => ∀ i, t i ∈ drcCommon R s)).le ?_
  have eqc (s : Fin 3 → V) := triple_count (drcCommon R s)
  simp_rw [eqc]
  calc
    _ ≤ ∑ _ ∈ badTriples R, 15^3 := by
      apply sum_le_sum
      intro s hs
      exact Nat.pow_le_pow_left (le_of_lt ((mem_filter.mp hs).2)) 3
    _ = (badTriples R).card * 15^3 := by simp
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      simpa [Fintype.card_pi_const] using (card_le_univ (badTriples R))

private theorem local_cleaning (R : V → V → Prop) (hR : ¬ DRCSeven R) (t : Fin 3 → V) :
    (sampled R t).card ≤ 6 + (badIn R t).card := by
  classical
  let B := (badIn R t).image (fun s => s 0)
  let L := sampled R t \ B
  have good (s : Fin 3 → V) (hs : ∀ i, s i ∈ L) : 15 ≤ (drcCommon R s).card := by
    by_contra! hbad
    have hin : s ∈ badIn R t := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbad⟩, ?_⟩
      intro i
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun j => ?_⟩
      exact (mem_filter.mp ((mem_sdiff.mp (hs j)).1)).2 i
    exact (mem_sdiff.mp (hs 0)).2 (mem_image.mpr ⟨s, hin, rfl⟩)
  have h6 : L.card ≤ 6 := by
    by_contra! h7
    exact hR ⟨L, h7, good⟩
  have hcard : (sampled R t).card ≤ L.card + B.card := card_le_card_sdiff_add_card
  exact hcard.trans (Nat.add_le_add h6 card_image_le)

private theorem drcCount_eq (R : V → V → Prop) :
    drcCount R = ∑ x, (univ.filter (R x)).card := by
  classical simp only [drcCount, card_filter, Fintype.sum_prod_type]

/-- Integer form of the DRC estimate, obtained by counting three independent samples. -/
theorem drcCount_cube_le (R : V → V → Prop) (hR : ¬ DRCSeven R) :
    (drcCount R)^3 ≤ 3381 * (Fintype.card V)^5 := by
  classical
  have hs := sum_le_sum (s := univ) (fun t _ => local_cleaning R hR t)
  rw [sum_add_distrib, sample_sum] at hs
  simp only [sum_const, card_univ, Fintype.card_pi_const, nsmul_eq_mul] at hs
  have hc := pow_sum_le_card_mul_sum_pow (s := univ)
    (f := fun x => (univ.filter (R x)).card) (fun _ _ => Nat.zero_le _) 2
  simp only [Nat.cast_id, card_univ] at hc
  rw [drcCount_eq]
  calc
    _ ≤ _ := hc
    _ ≤ (Fintype.card V)^2 * ((Fintype.card V)^3 * 6 + (Fintype.card V)^3 * 15^3) :=
      Nat.mul_le_mul_left _ (hs.trans (Nat.add_le_add_left (badIn_sum_le R) _))
    _ = _ := by ring

/-- If no such seven roots exist, the ordered relation has at most `16 n^(5/3)` pairs. -/
theorem drcCount_le (R : V → V → Prop) (hR : ¬ DRCSeven R) :
    (drcCount R : ℝ) ≤ 16 * (Fintype.card V : ℝ) ^ (5/3 : ℝ) := by
  have h : (drcCount R : ℝ)^3 ≤ 3381 * (Fintype.card V : ℝ)^5 := by
    exact_mod_cast drcCount_cube_le R hR
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  have hh : ((Fintype.card V : ℝ) ^ (5/3 : ℝ))^3 = (Fintype.card V : ℝ)^5 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [mul_pow, hh]
  exact h.trans (by gcongr; norm_num)

theorem drcSeven_of_count_gt (R : V → V → Prop)
    (h : 16 * (Fintype.card V : ℝ)^(5/3 : ℝ) < drcCount R) : DRCSeven R := by
  by_contra hf
  exact h.not_ge (drcCount_le R hf)

end E713.Port
