import Mathlib

/-!
# Sparse caps for independent choices of locally allowed tables

The sample space is the finite Cartesian product of the allowed sets. Imposing zero on
specified cells restricts only their labels: unrestricted labels contribute exactly the
same factor on both sides of the count. All bounds are inequalities of natural numbers.
-/

namespace PC
open Finset

open scoped Classical in
/-- In an unrestricted table, each distinct prescribed cell costs exactly a factor `b`. -/
private theorem sampleCap_cells {A : Type*} [Fintype A] [DecidableEq A] {b : ℕ}
    (hb : 0 < b) (D : Finset A) :
    b^D.card * (univ.filter fun u : A → Fin b => ∀ x ∈ D, (u x).val = 0).card =
      Fintype.card (A → Fin b) := by
  classical
  let z : Fin b := ⟨0, hb⟩
  let L (x : A) : Finset (Fin b) := if x ∈ D then {z} else univ
  have he : (univ.filter fun u : A → Fin b => ∀ x ∈ D, (u x).val = 0) =
      Fintype.piFinset L := by
    ext u
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hu x
      by_cases hx : x ∈ D
      · simpa only [L, if_pos hx, mem_singleton] using (Fin.ext (hu x hx) : u x = z)
      · simp [L, hx]
    · intro hu x hx
      have hz : u x = z := by simpa [L, hx] using hu x
      exact congrArg Fin.val hz
  calc
    _ = (∏ x : A, if x ∈ D then b else 1) * ∏ x, (L x).card := by
      rw [he, Fintype.card_piFinset, Fintype.prod_ite_mem, prod_const]
    _ = ∏ x, (if x ∈ D then b else 1) * (L x).card := prod_mul_distrib.symm
    _ = ∏ _x : A, b := by
      apply prod_congr rfl; intro x _
      by_cases hx : x ∈ D <;> simp [L, hx]
    _ = _ := by simp

open scoped Classical in
/-- Bound a cylinder in the product of allowed sets. The factor two is paid per
*touched label*, not per label in the full sample space. -/
private theorem sampleCap_cylinder {H : Type*} [Fintype H] [DecidableEq H]
    {X : H → Type*} [∀ h, Fintype (X h)] [∀ h, DecidableEq (X h)] {b : ℕ}
    (hb : 0 < b) (G : ∀ h, Finset (X h → Fin b))
    (hG : ∀ h, Fintype.card (X h → Fin b) ≤ 2 * (G h).card)
    (A : Finset (Σ h, X h)) :
    b^A.card * ((Fintype.piFinset G).filter fun U => ∀ a ∈ A, (U a.1 a.2).val = 0).card ≤
      2^(A.image Sigma.fst).card * (Fintype.piFinset G).card := by
  classical
  let S := A.image Sigma.fst
  let D (h : H) : Finset (X h) := univ.filter fun x => Sigma.mk h x ∈ A
  let V (h : H) := (G h).filter fun u => ∀ x ∈ D h, (u x).val = 0
  have hsigma : univ.sigma D = A := by ext ⟨h, x⟩; simp [D]
  have hsum : ∑ h, (D h).card = A.card := by
    simpa only [card_sigma] using congrArg Finset.card hsigma
  have he : ((Fintype.piFinset G).filter fun U => ∀ a ∈ A, (U a.1 a.2).val = 0) =
      Fintype.piFinset V := by
    ext U
    simp only [mem_filter, Fintype.mem_piFinset, V]
    constructor
    · rintro ⟨hu, ha⟩ h
      exact ⟨hu h, fun x hx => ha ⟨h, x⟩ (mem_filter.mp hx).2⟩
    · intro hU
      exact ⟨fun h => (hU h).1, fun ⟨h, x⟩ hx =>
        (hU h).2 x (mem_filter.mpr ⟨mem_univ _, hx⟩)⟩
  have hloc (h : H) : b^(D h).card * (V h).card ≤
      (if h ∈ S then 2 else 1) * (G h).card := by
    by_cases hh : h ∈ S
    · rw [if_pos hh]
      refine (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (subset_univ (G h))))).trans ?_
      exact (sampleCap_cells hb (D h)).le.trans (hG h)
    · have hd : D h = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hh (mem_image.mpr ⟨⟨h, x⟩, (mem_filter.mp hx).2, rfl⟩)
      simp [V, hd, hh]
  calc
    _ = ∏ h, b^(D h).card * (V h).card := by
      rw [he, Fintype.card_piFinset, prod_mul_distrib, prod_pow_eq_pow_sum, hsum]
    _ ≤ ∏ h, (if h ∈ S then 2 else 1) * (G h).card :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun h _ => hloc h
    _ = _ := by rw [prod_mul_distrib, Fintype.prod_ite_mem, prod_const, Fintype.card_piFinset]

open scoped Classical in
/-- Turn cylinder counts into a simultaneous cap. The witnesses are indexed by a row
and a subset of the `k` sites, so their number is at most `card E * 2^k`. -/
private theorem sampleCap_union_half {E A Ω : Type*} [Fintype E] [DecidableEq A]
    {b k s d : ℕ} (good : E → Finset (Fin k)) (key : E → Fin k → A) (hb : 0 < b)
    (hmul : ∀ e a, ((good e).filter fun j => key e j = a).card ≤ 2)
    (P : Finset Ω) (hpos : 0 < P.card) (read : Ω → A → Fin b)
    (hcyl : ∀ e (T : Finset (Fin k)), b^(T.image (key e)).card *
      (P.filter fun u => ∀ a ∈ T.image (key e), (read u a).val = 0).card ≤ d * P.card)
    (hbudget : 2 * (Fintype.card E * 2^k * d) < b^(s/2)) :
    2 * (P.filter fun u => ∃ e,
      s ≤ ((good e).filter fun j => (read u (key e j)).val = 0).card).card < P.card := by
  classical
  let J := E × Finset (Fin k)
  let C (z : J) := if z.2 ⊆ good z.1 ∧ s ≤ z.2.card then
      P.filter fun u => ∀ a ∈ z.2.image (key z.1), (read u a).val = 0 else ∅
  have hsingle (z : J) : b^(s/2) * (C z).card ≤ d * P.card := by
    by_cases hz : z.2 ⊆ good z.1 ∧ s ≤ z.2.card
    · rw [show C z = _ from if_pos hz]
      have hkeys := card_le_mul_card_image (f := key z.1) z.2 2 fun a _ =>
        (card_le_card (filter_subset_filter _ hz.1)).trans (hmul z.1 a)
      have hexp : s / 2 ≤ (z.2.image (key z.1)).card := by omega
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb hexp)).trans (hcyl z.1 z.2)
    · simp [C, hz]
  let Bad := P.filter fun u => ∃ e, s ≤ ((good e).filter fun j => (read u (key e j)).val = 0).card
  have hcover : Bad ⊆ univ.biUnion C := by
    intro u hu
    obtain ⟨huP, e, he⟩ := mem_filter.mp hu
    let T := (good e).filter fun j => (read u (key e j)).val = 0
    have ht : T ⊆ good e ∧ s ≤ T.card := ⟨filter_subset _ _, he⟩
    refine mem_biUnion.mpr ⟨(e, T), mem_univ _, ?_⟩
    simp only [C, if_pos ht, mem_filter]
    refine ⟨huP, ?_⟩
    intro a ha; obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hj).2
  have hcount : b^(s/2) * Bad.card ≤ Fintype.card E * 2^k * d * P.card := calc
    _ ≤ b^(s/2) * (univ.biUnion C).card := Nat.mul_le_mul_left _ (card_le_card hcover)
    _ ≤ b^(s/2) * ∑ z, (C z).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ z, b^(s/2) * (C z).card := mul_sum ..
    _ ≤ ∑ _z : J, d * P.card := sum_le_sum fun z _ => hsingle z
    _ = _ := by simp [J, Nat.mul_assoc]
  refine Nat.lt_of_mul_lt_mul_left (a := b^(s/2)) ?_
  change b^(s/2) * (2 * Bad.card) < b^(s/2) * P.card
  calc
    _ = 2 * (b^(s/2) * Bad.card) := by ac_rfl
    _ ≤ 2 * (Fintype.card E * 2^k * d * P.card) := Nat.mul_le_mul_left _ hcount
    _ = (2 * (Fintype.card E * 2^k * d)) * P.card := (Nat.mul_assoc ..).symm
    _ < _ := Nat.mul_lt_mul_of_pos_right hbudget hpos

open scoped Classical in
/-- Strictly less than half of the allowed dependent table assignments violate any cap. -/
theorem sampleCap_half {E H : Type*} [Fintype E] [Fintype H] [DecidableEq H]
    {b k s : ℕ} (q : H → ℕ) [∀ h, NeZero (q h)]
    (G : ∀ h, Finset (ZMod (q h) → Fin b)) (good : E → Finset (Fin k))
    (key : E → Fin k → Σ h, ZMod (q h)) (hb : 2 ≤ b)
    (hG : ∀ h, Fintype.card (ZMod (q h) → Fin b) ≤ 2 * (G h).card)
    (hmul : ∀ e a, ((good e).filter fun j => key e j = a).card ≤ 2)
    (hbudget : Fintype.card E * 2^(2*k+1) < b^(s/2)) :
    2 * ((Fintype.piFinset G).filter fun U => ∃ e,
      s ≤ ((good e).filter fun j => (U (key e j).1 (key e j).2).val = 0).card).card <
      (Fintype.piFinset G).card := by
  classical
  have hb' : 0 < b := by omega
  have hpos : 0 < (Fintype.piFinset G).card := by
    apply card_pos.mpr (Fintype.piFinset_nonempty.mpr ?_)
    intro h
    apply card_pos.mp
    have hg := hG h
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hg
    have hp := pow_pos hb' (q h)
    omega
  apply sampleCap_union_half (d := 2^k) good key hb' hmul (Fintype.piFinset G) hpos
    (fun U a => U a.1 a.2)
  · intro e T
    have ht : ((T.image (key e)).image Sigma.fst).card ≤ k :=
      card_image_le.trans (card_image_le.trans (by simpa using T.card_le_univ))
    convert (sampleCap_cylinder hb' G hG (T.image (key e))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)) using 1
    any_goals rfl
    apply congrArg (b^(T.image (key e)).card * ·)
    apply congrArg Finset.card
    ext U; simp
  · simpa only [two_mul k, pow_succ, pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      using hbudget

open scoped Classical in
/-- Choose one allowed table at each private modulus so that **every** row meets the cap. -/
theorem sampleCap {E H : Type*} [Fintype E] [Fintype H] [DecidableEq H]
    {b k s : ℕ} (q : H → ℕ) [∀ h, NeZero (q h)]
    (G : ∀ h, Finset (ZMod (q h) → Fin b)) (good : E → Finset (Fin k))
    (key : E → Fin k → Σ h, ZMod (q h)) (hb : 2 ≤ b)
    (hG : ∀ h, Fintype.card (ZMod (q h) → Fin b) ≤ 2 * (G h).card)
    (hmul : ∀ e a, ((good e).filter fun j => key e j = a).card ≤ 2)
    (hbudget : Fintype.card E * 2^(2*k+1) < b^(s/2)) :
    ∃ U : ∀ h, ZMod (q h) → Fin b, (∀ h, U h ∈ G h) ∧ ∀ e,
      ((good e).filter fun j => (U (key e j).1 (key e j).2).val = 0).card < s := by
  classical
  have hc := sampleCap_half q G good key hb hG hmul hbudget
  obtain ⟨U, hu, hn⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hc)
  refine ⟨U, Fintype.mem_piFinset.mp hu, fun e => ?_⟩
  exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hu, e, h⟩)

open scoped Classical in
/-- Unconditioned cap on ordinary (possibly pair-indexed) cells, with no touched-label
loss. The strict half-bound can be intersected with an independent half-count argument
in the *same* space of tables, without asserting independence of the two events. -/
theorem sampleCap_flat_half {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A]
    {b k s : ℕ} (good : E → Finset (Fin k)) (key : E → Fin k → A) (hb : 2 ≤ b)
    (hmul : ∀ e a, ((good e).filter fun j => key e j = a).card ≤ 2)
    (hbudget : Fintype.card E * 2^(k+1) < b^(s/2)) :
    2 * (univ.filter fun W : A → Fin b => ∃ e,
      s ≤ ((good e).filter fun j => (W (key e j)).val = 0).card).card <
      Fintype.card (A → Fin b) := by
  classical
  have hb' : 0 < b := by omega
  have hpos : 0 < (univ : Finset (A → Fin b)).card := by simp; positivity
  apply sampleCap_union_half (d := 1) good key hb' hmul univ hpos (fun W a => W a)
  · intro e T; simpa using (sampleCap_cells hb' (T.image (key e))).le
  · simpa only [mul_one, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hbudget

end PC
