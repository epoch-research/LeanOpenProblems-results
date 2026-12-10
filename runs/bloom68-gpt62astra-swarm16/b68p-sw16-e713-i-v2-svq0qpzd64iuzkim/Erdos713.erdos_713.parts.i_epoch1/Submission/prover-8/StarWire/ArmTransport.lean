import Submission.StarWire.RectBasic
import Submission.WireRectArmBound

/-! # Translate between finite rectangle relations and ordinary graph three-edge arms

`arms` stores the two ends and then the central edge with the first-shore vertex
first. `countArms` instead iterates in traversal order through its arguments.
The cap in `loArms` is inclusive, whereas the cap in `lowArms` is strict.
-/

namespace Erdos713.WireRect.ArmTransport

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Ordinary graph symmetry identifies a transposed rectangle with the same
adjacency relation (with swapped arguments). -/
theorem tr_adj : tr G.Adj = G.Adj := by
  funext x y
  exact propext (G.adj_comm _ _)

section
variable [DecidableRel G.Adj]

/-- No reliance on definitional equality of two decidable instances. -/
theorem nb_eq_nbr (Q : Finset V) (u : V) : nb G Q u = nbr G.Adj Q u := by
  ext v
  simp [nb, nbr]

theorem nb_card_eq_deg (Q : Finset V) (u : V) : (nb G Q u).card = deg G.Adj Q u := by
  rw [nb_eq_nbr]; rfl

theorem card_edges (P Q : Finset V) : (e G P Q).card = edges G.Adj P Q := by
  rw [e, SimpleGraph.interedges_def, card_filter, sum_product, edges]
  refine sum_congr rfl (fun x _ => ?_)
  rw [deg, nbr, card_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : G.Adj x y <;> simp [h]

/-- Unsquare the hereditary cap on every subrectangle of the same host. -/
theorem hereditary_of_capped {A B : Finset V} {C : ℝ} (hC : 0 ≤ C)
    (hcap : IsCapped G C A B) {U V' : Finset V} (hU : U ⊆ A) (hV : V' ⊆ B) :
    (edges G.Adj U V' : ℝ) ≤ C * (max U.card V'.card : ℕ) *
      ((min U.card V'.card : ℕ) : ℝ)^(1/2:ℝ) := by
  rw [← Real.sqrt_eq_rpow, Nat.cast_max, Nat.cast_min, ← card_edges]
  have h := hcap U hU V' hV
  have hm : 0 ≤ min (U.card : ℝ) V'.card := by positivity
  have hsq := Real.sq_sqrt hm
  have hrhs : 0 ≤ C * max (U.card : ℝ) V'.card * Real.sqrt (min (U.card : ℝ) V'.card) := by positivity
  apply (sq_le_sq₀ (Nat.cast_nonneg _) hrhs).mp
  simpa only [mul_pow,hsq] using h

theorem rank_eq_cd [DecidableEq V] (Q : Finset V) (u z : V) :
    rank G Q u z = cd G.Adj Q u z := by
  unfold rank cd nb
  apply congrArg Finset.card
  ext y
  simp only [mem_inter, mem_filter]
  tauto

end

variable {X Y : Type*}

/-- Encoding of a full rectangular search with any predicate. -/
noncomputable def selectSlots (A : Finset X) (B : Finset Y) (p : X → Y → X → Y → Prop) :=
  ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun z => p z.1.1 z.2.2 z.2.1 z.1.2

theorem card_selectSlots (A : Finset X) (B : Finset Y) (p : X → Y → X → Y → Prop) :
    (selectSlots A B p).card = countArms A B p := by
  classical
  rw [selectSlots, card_filter, sum_product, sum_product]
  rw [countArms]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
  rw [sum_product, sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [card_filter]

section
variable [DecidableRel G.Adj] [DecidableEq V]

/-- `u -- i -- j -- v`, with exactly the same two prohibited backtracks. -/
theorem arms_eq_slots (A B : Finset V) : arms G A B = selectSlots A B (IsArm G.Adj) := by
  classical
  ext ⟨⟨u,v⟩,⟨j,i⟩⟩
  rw [mem_arms, selectSlots, mem_filter, mem_product, mem_product, mem_product]
  simp only [IsArm, ne_comm (a:=i) (b:=v)]
  tauto

theorem arms_eq_countArms (A B : Finset V) :
    (arms G A B).card = countArms A B (IsArm G.Adj) := by
  rw [arms_eq_slots, card_selectSlots]

/-- Exact identification of strict low counts, even for zero/negative caps. -/
theorem card_strict_loArms (A B : Finset V) (p q : ℝ) :
    ((arms G A B).filter (fun a => (rank G B a.1.1 a.2.1 : ℝ) < p ∧
      (rank G A a.1.2 a.2.2 : ℝ) < q)).card = lowArms G.Adj A B p q := by
  classical
  unfold lowArms
  rw [← card_selectSlots]
  apply congrArg Finset.card
  ext ⟨⟨u,v⟩,⟨j,i⟩⟩
  simp only [mem_filter, mem_arms, selectSlots, mem_product, IsArm, rank_eq_cd, tr_adj]
  have hs : cd G.Adj A v i = cd G.Adj A i v := by
    unfold cd
    congr 1
    ext y
    simp only [mem_filter]
    tauto
  rw [hs]
  tauto

/-- A certificate with smaller inclusive ranks suffices for the strict link family. -/
theorem loArms_le_lowArms (A B : Finset V) {p q p' q' : ℝ}
    (hp : p < p') (hq : q < q') :
    (loArms G A B p q).card ≤ lowArms G.Adj A B p' q' := by
  classical
  rw [← card_strict_loArms]
  apply card_le_card
  intro a ha
  rcases mem_filter.mp ha with ⟨hm, h1, h2⟩
  exact mem_filter.mpr ⟨hm,h1.trans_lt hp,h2.trans_lt hq⟩

/-- The converse inequality at identical caps has no rounding loss. -/
theorem lowArms_le_loArms (A B : Finset V) (p q : ℝ) :
    lowArms G.Adj A B p q ≤ (loArms G A B p q).card := by
  classical
  rw [← card_strict_loArms]
  apply card_le_card
  intro a ha
  rcases mem_filter.mp ha with ⟨hm, h1, h2⟩
  exact mem_filter.mpr ⟨hm,h1.le,h2.le⟩

/-- Inclusive natural caps coincide exactly with strict successor thresholds. -/
theorem loArms_eq_lowArms_succ (A B : Finset V) (p q : ℕ) :
    (loArms G A B p q).card = lowArms G.Adj A B (p+1) (q+1) := by
  rw [← card_strict_loArms]
  apply congrArg Finset.card
  ext a
  simp only [loArms, mem_filter, Nat.cast_le]
  norm_cast
  simp only [Nat.lt_succ_iff]

/-- Sidorenko/backtrack estimate, with both counts expressed as finite sums. -/
theorem cubic_of_dense {A B : Finset V} {dx dy : ℝ}
    (hx : ∀ x ∈ A, (deg G.Adj B x : ℝ) ≤ dx)
    (hy : ∀ y ∈ B, (deg (tr G.Adj) A y : ℝ) ≤ dy)
    (hd : 2 * (A.card : ℝ) * B.card * (dx + dy - 1) ≤ (edges G.Adj A B : ℝ)^2) :
    (edges G.Adj A B : ℝ)^3 ≤ 2 * (A.card : ℝ) * B.card * countArms A B (IsArm G.Adj) := by
  rw [tr_adj] at hy
  rw [← card_edges] at hd ⊢
  rw [← arms_eq_countArms]
  apply arms_cubic_of_dense G (dp:=dx) (dq:=dy) _ _ hd
  · simpa only [nb_card_eq_deg] using hx
  · simpa only [nb_card_eq_deg] using hy

end
end Erdos713.WireRect.ArmTransport
