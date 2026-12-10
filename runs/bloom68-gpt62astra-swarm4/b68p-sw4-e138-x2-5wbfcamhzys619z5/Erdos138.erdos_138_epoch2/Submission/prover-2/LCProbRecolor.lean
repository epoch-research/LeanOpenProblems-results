import FormalConjecturesUtil
import Submission.LCProbSparse

/-! # Recoloring baseline words by a single sparse tag table -/

namespace LogCut

open Finset

/-- Positions of a bit in a finite word. -/
def bitSites {k : ℕ} (v : Fin k → Bool) (c : Bool) : Finset (Fin k) :=
  univ.filter (fun j => v j = c)

/-- A majority bit, with ties broken uniformly across words. -/
def majorityBit {k : ℕ} (v : Fin k → Bool) : Bool :=
  if (bitSites v false).card ≤ (bitSites v true).card then true else false

/-- The chosen bit has at least half the positions; no parity assumptions. -/
theorem le_two_mul_majority_sites {k : ℕ} (v : Fin k → Bool) :
    k ≤ 2*(bitSites v (majorityBit v)).card := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun j => v j = true)
  have ht : (bitSites v true).card + (bitSites v false).card = k := by
    simpa [bitSites, Bool.not_eq_true] using h
  unfold majorityBit
  split <;> omega

/-- A zipped dictionary need only contain the *non-robust* paths. No hypotheses
are made about spurious words of the dictionary (even their read multiplicity).
A single flip table preserves an unflipped copy of each robust color, and creates
both an unflipped and a flipped majority bit on every non-robust path. -/
theorem exists_sparse_recolor {ι α : Type*} [DecidableEq α] {k : ℕ}
    (P : Finset ι) (base : ι → Fin k → Bool) (tag : ι → Fin k → α)
    (W : Finset (Fin k → Bool × α)) {r s : ℕ} {p : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 4*r ≤ k) (hs : 4*s ≤ k)
    (hread : ∀ i ∈ P, ∀ a, (univ.filter (fun j => tag i j = a)).card ≤ 2)
    (hcover : ∀ i ∈ P, (∀ c : Bool, 2*r ≤ (bitSites (base i) c).card) ∨
      (fun j => (base i j, tag i j)) ∈ W)
    (hsmall : (P.card:ℚ) * 2^k * p^r + (W.card:ℚ) * (1-p)^s < 1) :
    ∃ f : α → Bool,
      (∀ i ∈ P, (univ.filter (fun j => f (tag i j) = true)).card < 2*r) ∧
      ∀ i ∈ P, ∀ c : Bool, ∃ j, (base i j ^^ f (tag i j)) = c := by
  classical
  let H (w : Fin k → Bool × α) :=
    (bitSites (fun j => (w j).1) (majorityBit (fun j => (w j).1))).image (fun j => (w j).2)
  let W' := W.filter (fun w => s ≤ (H w).card)
  have hW' : (W'.card:ℚ) ≤ W.card := by exact_mod_cast (card_filter_le ..)
  obtain ⟨f,hcap,hhit⟩ := exists_sparse_marks P tag W' H hp0 hp1 hread
    (fun _ hw => (mem_filter.mp hw).2)
    (lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right hW'
      (pow_nonneg (sub_nonneg.mpr hp1) s))) hsmall)
  refine ⟨f,hcap,?_⟩
  intro i hi c
  have untouched (b : Bool) (hb : 2*r ≤ (bitSites (base i) b).card) :
      ∃ j, (base i j ^^ f (tag i j)) = b := by
    obtain ⟨j,hj,hn⟩ := exists_mem_notMem_of_card_lt_card ((hcap i hi).trans_le hb)
    have hjb : base i j = b := (mem_filter.mp hj).2
    have hjf : f (tag i j) = false := Bool.eq_false_of_not_eq_true fun heq =>
      hn (mem_filter.mpr ⟨mem_univ _,heq⟩)
    exact ⟨j, by rw [hjb,hjf,Bool.xor_false]⟩
  rcases hcover i hi with hrob | hzip
  · exact untouched c (hrob c)
  let b := majorityBit (base i)
  have hb : k ≤ 2*(bitSites (base i) b).card := le_two_mul_majority_sites _
  by_cases hcb : c = b
  · subst c; exact untouched b (by omega)
  let w := fun j => (base i j, tag i j)
  have hHw : s ≤ (H w).card := by
    change s ≤ ((bitSites (base i) b).image (tag i)).card
    have h := card_le_two_mul_card_image (tag i) (hread i hi) (bitSites (base i) b)
    omega
  obtain ⟨a,ha,hfa⟩ := hhit w (mem_filter.mpr ⟨hzip,hHw⟩)
  change a ∈ (bitSites (base i) b).image (tag i) at ha
  obtain ⟨j,hj,hja⟩ := mem_image.mp ha
  have hjb : base i j = b := (mem_filter.mp hj).2
  refine ⟨j, ?_⟩
  rw [hja,hfa,hjb,Bool.xor_true]
  exact (by decide : ∀ d e : Bool, d ≠ e → (!e) = d) c b hcb

/-- The thresholds of the log-cut proof, stated with no ambiguity from natural
number division: a weak word has `128 * minorityCount < k`; the guaranteed cap
is `256 * flipCount < k`. No divisibility of `k` is required. -/
theorem exists_logcut_recolor {ι α : Type*} [DecidableEq α] {k : ℕ}
    (P : Finset ι) (base : ι → Fin k → Bool) (tag : ι → Fin k → α)
    (W : Finset (Fin k → Bool × α)) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hread : ∀ i ∈ P, ∀ a, (univ.filter (fun j => tag i j = a)).card ≤ 2)
    (hweak : ∀ i ∈ P, (∃ c : Bool, 128*(bitSites (base i) c).card < k) →
      (fun j => (base i j, tag i j)) ∈ W)
    (hsmall : (P.card:ℚ) * 2^k * p^(k/512) + (W.card:ℚ) * (1-p)^(k/4) < 1) :
    ∃ f : α → Bool,
      (∀ i ∈ P, 256*(univ.filter (fun j => f (tag i j) = true)).card < k) ∧
      ∀ i ∈ P, ∀ c : Bool, ∃ j, (base i j ^^ f (tag i j)) = c := by
  classical
  obtain ⟨f,hcap,hboth⟩ := exists_sparse_recolor P base tag W (r := k/512) (s := k/4)
    hp0 hp1 (by omega) (by omega) hread (fun i hi => by
      by_cases h : ∀ c : Bool, 2*(k/512) ≤ (bitSites (base i) c).card
      · exact Or.inl h
      · refine Or.inr (hweak i hi ?_)
        push Not at h
        obtain ⟨c,hc⟩ := h
        exact ⟨c, by omega⟩) hsmall
  exact ⟨f, fun i hi => by have h := hcap i hi; omega, hboth⟩

end LogCut
