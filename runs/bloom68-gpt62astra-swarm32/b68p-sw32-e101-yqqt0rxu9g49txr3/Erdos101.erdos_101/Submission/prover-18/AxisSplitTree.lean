import Submission.LightEnergy

/-!
# Density bound for a hereditary two-axis split certificate

This file is independent of geometry. `uniform_density_pairs` works with two named
slots on each axis; either same-axis pair determines the event on the finite root.
`uniform_density` only needs the corresponding local square capacities for two
monotone roster functions. The input partitions need not be balanced or oriented.

See `AxisSplitTree.md` for the quantitative bounds and build instructions.
-/

noncomputable section
open scoped NNReal
namespace AxisSplitTree

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

/-- The only local capacity properties used for one axis. Both are restricted to
subsets of the root; rosters at other finsets are irrelevant. -/
structure RosterOn (P : Finset α) (R : Finset α → Finset β) : Prop where
  mono : ∀ ⦃U V⦄, U ⊆ V → V ⊆ P → R U ⊆ R V
  square : ∀ U ⊆ P, U.card ≤ (R U).card ^ 2

/-- If the data are given per event, take the union of the rosters at the events. -/
theorem rosterOn_biUnion [DecidableEq β] {P : Finset α} (R : α → Finset β)
    (square : ∀ U ⊆ P, U.card ≤ (U.biUnion R).card ^ 2) :
    RosterOn P (fun U => U.biUnion R) where
  mono _ _ h _ := Finset.biUnion_subset.mpr fun _ he =>
    Finset.subset_biUnion_of_mem R (h he)
  square := square

/-- Labels from both slots, in one alphabet (a label in different slots is still
one label). Only labels actually used on `U` are counted. -/
def slotRoster [DecidableEq β] (a₁ a₂ : α → β) (U : Finset α) : Finset β :=
  U.image a₁ ∪ U.image a₂

/-- Injectivity of the ordered pair on `P` suffices; the two labels do not even
have to be distinct within an event. -/
theorem rosterOn_slots [DecidableEq β] {P : Finset α} {a₁ a₂ : α → β}
    (hinj : Set.InjOn (fun e => (a₁ e, a₂ e)) (P : Set α)) :
    RosterOn P (slotRoster a₁ a₂) where
  mono _ _ h _ := Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)
  square U hU := by
    let R := slotRoster a₁ a₂ U
    calc U.card = (U.image fun e => (a₁ e, a₂ e)).card :=
           (Finset.card_image_of_injOn (hinj.mono hU)).symm
         _ ≤ (R ×ˢ R).card := Finset.card_le_card <| Finset.image_subset_iff.mpr fun _ he =>
           Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
             Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩
         _ = _ := by rw [Finset.card_product, sq]

/-- Event rosters may be larger than the two designated slots. If they
contain a pair that identifies each event on `P`, their union still has the
required square capacity on every subset. -/
theorem rosterOn_biUnion_of_slots [DecidableEq β] {P : Finset α} (R : α → Finset β)
    {a₁ a₂ : α → β} (h₁ : ∀ e ∈ P, a₁ e ∈ R e) (h₂ : ∀ e ∈ P, a₂ e ∈ R e)
    (hinj : Set.InjOn (fun e => (a₁ e, a₂ e)) (P : Set α)) :
    RosterOn P (fun U => U.biUnion R) := by
  apply rosterOn_biUnion
  intro U hU
  have sub : slotRoster a₁ a₂ U ⊆ U.biUnion R := Finset.union_subset
    (Finset.image_subset_iff.mpr fun e he => Finset.mem_biUnion.mpr ⟨e,he,h₁ e (hU he)⟩)
    (Finset.image_subset_iff.mpr fun e he => Finset.mem_biUnion.mpr ⟨e,he,h₂ e (hU he)⟩)
  exact ((rosterOn_slots hinj).square U hU).trans (Nat.pow_le_pow_left (Finset.card_le_card sub) _)

variable [DecidableEq α]
variable {P U C D : Finset α} {A : Finset α → Finset β} {B : Finset α → Finset γ}
variable {F : Finset α → ℝ} {T κ : ℝ}

/-- A single unordered split. Above `T` we do not even need the uncharged
inequality: the proof may pay for all the events of this node out of its energy.
`F` is a *per-event* potential, so the total energy at `s` is `F s * s.card`. -/
structure Cut (A : Finset α → Finset β) (B : Finset α → Finset γ)
    (F : Finset α → ℝ) (T κ : ℝ) (U C D : Finset α) : Prop where
  disjoint : Disjoint C D
  union_eq : C ∪ D = U
  left_nonempty : C.Nonempty
  right_nonempty : D.Nonempty
  separates : Disjoint (A C) (A D) ∨ Disjoint (B C) (B D)
  charge : F U ≤ T → F C * C.card + F D * D.card + κ * min (C.card : ℝ) (D.card : ℝ) ≤ F U * U.card

/-- Adapter for certificates that return `C ⊆ U` and the complementary child. -/
theorem Cut.of_sdiff (hC : C ⊆ U) (hc : C.Nonempty) (hd : (U \ C).Nonempty)
    (hsep : Disjoint (A C) (A (U \ C)) ∨ Disjoint (B C) (B (U \ C)))
    (hcharge : F U ≤ T → F C * C.card + F (U \ C) * (U \ C).card +
      κ * min (C.card : ℝ) ((U \ C).card : ℝ) ≤ F U * U.card) :
    Cut A B F T κ U C (U \ C) :=
  ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hC, hc, hd, hsep, hcharge⟩

theorem Cut.swap (h : Cut A B F T κ U C D) : Cut A B F T κ U D C where
  disjoint := h.disjoint.symm
  union_eq := (Finset.union_comm D C).trans h.union_eq
  left_nonempty := h.right_nonempty
  right_nonempty := h.left_nonempty
  separates := h.separates.imp (fun hd => hd.symm) (fun hd => hd.symm)
  charge hs := by
    rw [add_comm (F D * D.card) (F C * C.card), min_comm]
    exact h.charge hs

/-- The hereditary input. No choice of mutually consistent cuts on intersecting
nodes is required. `F` need only be nonnegative on subsets of the finite root. -/
structure Certificate (P : Finset α) (A : Finset α → Finset β) (B : Finset α → Finset γ)
    (F : Finset α → ℝ) (T κ : ℝ) : Prop where
  nonneg : ∀ U ⊆ P, 0 ≤ F U
  split : ∀ U ⊆ P, 2 ≤ U.card → ∃ C D, Cut A B F T κ U C D

private theorem Certificate.oriented (h : Certificate P A B F T κ) (hU : U ⊆ P) (hs : 2 ≤ U.card) :
    ∃ H L, Cut A B F T κ U H L ∧ L.card ≤ H.card := by
  obtain ⟨C,D,d⟩ := h.split U hU hs
  rcases le_total D.card C.card with h | h
  · exact ⟨C,D,d,h⟩
  · exact ⟨D,C,d.swap,h⟩

omit [DecidableEq α] in
private theorem separated_card {R : Finset α → Finset β} (hR : RosterOn P R)
    (hU : U ⊆ P) (hc : C ⊆ U) (hd : D ⊆ U) (sep : Disjoint (R C) (R D)) :
    (R C).card + (R D).card ≤ (R U).card := by
  classical
  rw [← Finset.card_union_of_disjoint sep]
  exact Finset.card_le_card (Finset.union_subset (hR.mono hc hU) (hR.mono hd hU))

open LightSpine

/-- The deterministic stopping/charging inequality and the spine-capacity
bound, for the *same* counting tree, with singleton terminal cap. -/
theorem Certificate.exists_tree (cert : Certificate P A B F T κ) (a : RosterOn P A)
    (b : RosterOn P B) (hT : 0 ≤ T) (hκ : 0 ≤ κ) :
    ∃ t : Tree, t.mass = (P.card : ℝ≥0) ∧
      Admissible 1 (((A P).card : ℝ≥0) + (B P).card) t ∧
      ∀ r : ℕ, min T (((r : ℝ) + 1) * κ) * ((P.card : ℝ) - t.reachable r) ≤ F P * P.card := by
  -- Restrict the node type, not just the root. No hypotheses on junk events
  -- or on other finsets are required by the recursion.
  let S := {U : Finset α // U ⊆ P}
  let N (s : S) := s.val.card
  let NA (s : S) := (A s.val).card
  let NB (s : S) := (B s.val).card
  let E (s : S) := F s.val * s.val.card
  let root : S := ⟨P, Finset.Subset.rfl⟩
  refine LightEnergy.exists_tree N NA NB E T κ 1 hT hκ
    (fun s => mul_nonneg (cert.nonneg _ s.property) (Nat.cast_nonneg _))
    (fun s => a.square _ s.property) (fun s => b.square _ s.property) ?_ root
  intro u hn
  have hsize : 1 < u.val.card := by exact_mod_cast hn
  obtain ⟨H,L,d,hLH⟩ := cert.oriented u.property hsize
  have hh : H ⊆ u.val := d.union_eq ▸ Finset.subset_union_left
  have hl : L ⊆ u.val := d.union_eq ▸ Finset.subset_union_right
  refine ⟨⟨H,hh.trans u.property⟩, ⟨L,hl.trans u.property⟩, ?_⟩
  refine { size := (Finset.card_union_of_disjoint d.disjoint).symm.trans (congrArg Finset.card d.union_eq)
           nonempty := Finset.card_pos.mpr d.right_nonempty
           heavy := hLH
           capAh := Finset.card_le_card (a.mono hh u.property)
           capAl := Finset.card_le_card (a.mono hl u.property)
           capBh := Finset.card_le_card (b.mono hh u.property)
           capBl := Finset.card_le_card (b.mono hl u.property)
           reuse := d.separates.imp (separated_card a u.property hh hl) (separated_card b u.property hh hl)
           pay := ?_ }
  by_cases hu : F u.val ≤ T
  · right
    exact (min_eq_right (show (L.card : ℝ) ≤ H.card by exact_mod_cast hLH)) ▸ d.charge hu
  · left
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hu) (Nat.cast_nonneg _)

/-- If the rate paid by leaves missed at light-turn budget `r` exceeds twice
the root average, at least half the mass is reached. Here the envelope starts at
`1` and iterates `x ↦ 1 + (#A + #B) * sqrt x` exactly `r` times. -/
theorem Certificate.card_le_envelope (cert : Certificate P A B F T κ) (a : RosterOn P A)
    (b : RosterOn P B) (hκ : 0 ≤ κ) (r : ℕ) (hT : 2 * F P < T)
    (hr : 2 * F P < ((r : ℝ) + 1) * κ) :
    (P.card : ℝ≥0) ≤ 2 * envelope 1 (((A P).card : ℝ≥0) + (B P).card) r := by
  have hf := cert.nonneg P Finset.Subset.rfl
  obtain ⟨t,_,ht,hfee⟩ := cert.exists_tree a b (by linarith) hκ
  have half : (P.card : ℝ) ≤ 2 * (t.reachable r : ℝ) := by
    by_contra! h
    have hpos : 0 < (P.card : ℝ) - (t.reachable r : ℝ) := by linarith [NNReal.coe_nonneg (t.reachable r)]
    have hrate := mul_lt_mul_of_pos_right (lt_min hT hr) hpos
    have hdiff := mul_nonneg hf (sub_nonneg.mpr h.le)
    nlinarith only [hrate, hfee r, hdiff]
  exact (show (P.card : ℝ≥0) ≤ 2 * t.reachable r by exact_mod_cast half).trans
    (mul_le_mul_of_nonneg_left (ht.reachable_le_envelope r) (by norm_num))

/-- Power saving for at most `r` light turns when the terminal cap is one. -/
def saving (r : ℕ) : ℝ := 2 * (1 / 2 : ℝ) ^ r

theorem saving_pos (r : ℕ) : 0 < saving r := by unfold saving; positivity

private theorem exponent_step (r : ℕ) : 2 - saving (r + 1) = 1 + (2 - saving r) / 2 := by
  unfold saving; rw [pow_succ]; ring

private theorem exponent_nonneg (r : ℕ) : 0 ≤ 2 - saving r := by
  induction r with
  | zero => norm_num [saving]
  | succ r ih => rw [exponent_step]; linarith

/-- A closed bound on the deterministic counting recurrence for the singleton
terminal cap. At `r=0` its exponent is zero; each step sends `e` to `1 + e/2`. -/
theorem envelope_one_le_power {n S : ℝ≥0} (hn : 1 ≤ n) (hS : S ≤ 2 * n) (r : ℕ) :
    envelope 1 S r ≤ 9 * n ^ (2 - saving r) := by
  have hnpos := lt_of_lt_of_le zero_lt_one hn
  induction r with
  | zero => norm_num [envelope, saving]
  | succ r ih =>
    have hs : NNReal.sqrt (9 * n ^ (2 - saving r)) = 3 * n ^ ((2 - saving r) / 2) := by
      rw [NNReal.sqrt_mul, show NNReal.sqrt 9 = 3 by norm_num,
        NNReal.sqrt_eq_rpow, ← NNReal.rpow_mul, mul_one_div]
    have he : n * n ^ ((2 - saving r) / 2) = n ^ (2 - saving (r+1)) := by
      rw [exponent_step, NNReal.rpow_add hnpos.ne', NNReal.rpow_one]
    calc envelope 1 S (r+1)
          ≤ n ^ (2 - saving (r+1)) + (2 * n) * NNReal.sqrt (9 * n ^ (2 - saving r)) :=
            add_le_add (NNReal.one_le_rpow hn (exponent_nonneg _))
              (mul_le_mul' hS (NNReal.sqrt.monotone ih))
         _ = 7 * n ^ (2 - saving (r+1)) := by rw [hs, ← he]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) zero_le

/-- Finite power estimate, with any real threshold `T` above twice the root
average. The choice of `r` only needs `(r+1) κ > 2 * F P`. -/
theorem Certificate.card_le_power (cert : Certificate P A B F T κ) (a : RosterOn P A)
    (b : RosterOn P B) {n : ℕ} (hn : 1 ≤ n) (hA : (A P).card ≤ n) (hB : (B P).card ≤ n)
    (hκ : 0 ≤ κ) (r : ℕ) (hT : 2 * F P < T) (hr : 2 * F P < ((r : ℝ) + 1) * κ) :
    (P.card : ℝ) ≤ 18 * (n : ℝ) ^ (2 - saving r) := by
  have hn' : (1 : ℝ≥0) ≤ n := by exact_mod_cast hn
  have hS : ((A P).card : ℝ≥0) + (B P).card ≤ 2 * (n : ℝ≥0) := by
    rw [two_mul]; exact_mod_cast add_le_add hA hB
  have H : (P.card : ℝ≥0) ≤ 18 * (n : ℝ≥0) ^ (2 - saving r) := calc
    _ ≤ _ := cert.card_le_envelope a b hκ r hT hr
    _ ≤ 2 * (9 * (n : ℝ≥0) ^ (2 - saving r)) :=
      mul_le_mul_of_nonneg_left (envelope_one_le_power hn' hS r) (by norm_num)
    _ = _ := by ring
  exact_mod_cast H

/-- Uniform choice for the light-turn budget. -/
def turns (T₀ κ : ℝ) : ℕ := ⌊2 * T₀ / κ⌋₊

/-- Explicit (not sharp) natural threshold. `saving (turns T₀ κ)` is strictly positive. -/
def threshold (T₀ κ η : ℝ) : ℕ := ⌊(18 / η) ^ (saving (turns T₀ κ))⁻¹⌋₊ + 1

/-- Quantitative version with the threshold given as a function of `T₀`, `κ`,
`η` only. Any `T > 2 T₀` works. -/
theorem Certificate.card_lt_of_threshold (cert : Certificate P A B F T κ) (a : RosterOn P A)
    (b : RosterOn P B) {T₀ η : ℝ} (hroot : F P ≤ T₀) (hT : 2 * T₀ < T) (hκ : 0 < κ) (hη : 0 < η)
    {n : ℕ} (hn : threshold T₀ κ η ≤ n) (hA : (A P).card ≤ n) (hB : (B P).card ≤ n) :
    (P.card : ℝ) < η * (n : ℝ) ^ 2 := by
  let r := turns T₀ κ
  have hr : 2 * T₀ < ((r : ℝ) + 1) * κ := (div_lt_iff₀ hκ).mp (Nat.lt_floor_add_one _)
  have hn1 : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le _)).trans hn
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsize : (18 / η) ^ (saving r)⁻¹ < (n : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn)
  have hgain : 18 < η * (n : ℝ) ^ saving r := by
    rw [mul_comm]
    exact (div_lt_iff₀ hη).mp ((Real.rpow_inv_lt_iff_of_pos (by positivity) hnpos.le (saving_pos _)).mp hsize)
  calc (P.card : ℝ) ≤ 18 * (n : ℝ) ^ (2 - saving r) :=
         cert.card_le_power a b hn1 hA hB hκ.le r (by linarith) (by linarith)
       _ < (η * (n : ℝ) ^ saving r) * (n : ℝ) ^ (2 - saving r) :=
         mul_lt_mul_of_pos_right hgain (Real.rpow_pos_of_pos hnpos _)
       _ = _ := by
         rw [mul_assoc, ← Real.rpow_add hnpos, add_sub_cancel, Real.rpow_two]

/-- Uniform density bound for arbitrary node rosters with local square
capacity. All types, the root, rosters, potential and cuts are quantified
*after* the threshold. There is no ambient finiteness assumption. -/
theorem uniform_density {T₀ κ η : ℝ} (hT₀ : 0 ≤ T₀) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {α : Type u} {β : Type v} {γ : Type w} [DecidableEq α]
      (P : Finset α) (A : Finset α → Finset β) (B : Finset α → Finset γ) (F : Finset α → ℝ),
      RosterOn P A → RosterOn P B → (A P).card ≤ n → (B P).card ≤ n → F P ≤ T₀ →
      Certificate P A B F (4 * T₀ + 4) κ → (P.card : ℝ) < η * (n : ℝ) ^ 2 := by
  refine ⟨threshold T₀ κ η, ?_⟩
  intro n hn α β γ _ P A B F a b hA hB hroot h
  exact h.card_lt_of_threshold a b hroot (by linarith) hκ hη hn hA hB

/-- Named-slot version: `A₁,A₂` together identify each event on `P`, as do
`B₁,B₂`; both slots in an axis count towards its one roster bound `n`. -/
theorem uniform_density_pairs {T₀ κ η : ℝ} (hT₀ : 0 ≤ T₀) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {α : Type u} {β : Type v} {γ : Type w}
      [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      (P : Finset α) (A₁ A₂ : α → β) (B₁ B₂ : α → γ) (F : Finset α → ℝ),
      Set.InjOn (fun e => (A₁ e, A₂ e)) (P : Set α) →
      Set.InjOn (fun e => (B₁ e, B₂ e)) (P : Set α) →
      (slotRoster A₁ A₂ P).card ≤ n → (slotRoster B₁ B₂ P).card ≤ n → F P ≤ T₀ →
      Certificate P (slotRoster A₁ A₂) (slotRoster B₁ B₂) F (4 * T₀ + 4) κ →
      (P.card : ℝ) < η * (n : ℝ) ^ 2 := by
  obtain ⟨n₀, h⟩ := uniform_density.{u,v,w} hT₀ hκ hη
  refine ⟨n₀, ?_⟩
  intro n hn α β γ _ _ _ P A₁ A₂ B₁ B₂ F a b
  exact h n hn P _ _ F (rosterOn_slots a) (rosterOn_slots b)

end AxisSplitTree
