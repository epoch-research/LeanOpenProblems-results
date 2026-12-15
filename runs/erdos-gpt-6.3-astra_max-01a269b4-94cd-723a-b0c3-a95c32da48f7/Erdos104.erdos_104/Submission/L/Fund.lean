import Submission.L.Base

noncomputable section
namespace Erdos104.L
open Erdos104 D A M W T Z H P Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ}
variable {ι : Type} [Fintype ι]

private lemma ask_bump_bounded (h : Lab Y ι) (j : R) (b : Bin ι) :
    Bounded Y.s (h.ask j (bump b)) := by
  let B := max 0 (b.2 : ℝ)
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨B + 1, by positivity, Eventually.of_forall fun i p _ => ?_⟩
  have hb : |bump b (h.vec i p.swap)| ≤ B + 1 := by
    unfold bump
    rw [abs_of_nonneg (le_max_left _ _)]
    exact (max_le_max le_rfl (sub_le_self _ dist_nonneg)).trans (le_add_of_nonneg_right zero_le_one)
  unfold Lab.ask Pulse.z flag
  split_ifs <;> simp only [one_mul, zero_mul, abs_zero] <;> first | exact hb | positivity

/-- Charge a fee to the first slot of each marked edge, extending by zero. -/
private lemma lift_fee {u : Fee} (hu : Low Y u) :
    ∃ w : Pay, Tendsto (fun i => (Y.s i).avg fun p => |w i p|) Y.U (𝓝 0) ∧
      ∀ C, Tiny Y.s C w → Fine Y C u := by
  have inj (i : ℕ) : Set.InjOn (fun e => slot e 0) ↑(Y.E i) := by
    intro e he f hf h
    change slot e 0 = slot f 0 at h
    exact (T.dotted (Y.p i).marks).2.2 e he f hf _ (in_dots e 0) (h.symm ▸ in_dots f 0)
  have mem (i : ℕ) (e : Edge) (he : e ∈ Y.E i) : slot e 0 ∈ (Y.s i).P :=
    (T.dotted (Y.p i).marks).1 (Finset.mem_biUnion.mpr ⟨e, he, in_dots e 0⟩)
  let w : Pay := fun i p => ∑ e ∈ Y.E i, if slot e 0 = p then u i e else 0
  have hw (i : ℕ) (e : Edge) (he : e ∈ Y.E i) : w i (slot e 0) = u i e := by
    unfold w
    rw [Finset.sum_eq_single_of_mem e he, if_pos rfl]
    exact fun f hf hne => if_neg (fun h => hne (inj i hf he h))
  refine ⟨w, ?_, ?_⟩
  · have hsum (i : ℕ) : (∑ e ∈ Y.E i, |u i e|) = ∑ p ∈ (Y.s i).P, |w i p| := by
      refine Finset.sum_of_injOn _ (inj i) (fun e he => mem i e he) ?_ ?_
      · intro p _ hp
        apply abs_eq_zero.mpr
        exact Finset.sum_eq_zero fun e he => if_neg (fun h => hp ⟨e, he, h⟩)
      · intro e he
        rw [hw i e he]
    unfold Low at hu
    exact hu.congr' (Eventually.of_forall fun i => congrArg (fun x => x / Y.size i ^ 2) (hsum i))
  · intro C ht ε hε
    filter_upwards [ht ε hε] with i hi e he
    rw [← hw i e he]
    exact hi _ (mem i e he)

theorem Lab.charge (h : Lab Y ι) {I J K Q : Type} [Countable I] [Countable J] [Countable K]
    [Countable Q] {f : I → Pay} {g : J → Pay} {r : K → Pay} {v : Q → Fee}
    (hf : ∀ i, Bounded Y.s (f i)) (hg : ∀ j, Cheap Y.s (g j))
    (hr : ∀ j, Tendsto (fun i => (Y.s i).avg fun p => |r j i p|) Y.U (𝓝 0))
    (hv : ∀ j, Low Y (v j)) :
    ∃ C : Pay, EquippedLab h C ∧ (∀ i, ∃ u, Predict Y.s C (f i) u) ∧
      (∀ j, Capped Y.s C (g j)) ∧ (∀ j, Tiny Y.s C (r j)) ∧ (∀ j, Fine Y C (v j)) := by
  let obs : I ⊕ (R × Bin ι) → Pay
    | .inl i => f i
    | .inr (j, b) => h.ask j (bump b)
  have ho : ∀ i, Bounded Y.s (obs i) := by
    rintro (i | ⟨j, b⟩)
    · exact hf i
    · exact ask_bump_bounded h j b
  let fees : ι ⊕ Q → Fee := Sum.elim (fun j => err Y (h.h j)) v
  have hfees : ∀ j, Low Y (fees j) := by
    rintro (j | q)
    · exact (h.ok j).fits
    · exact hv q
  choose w hw fine using fun j => lift_fee (hfees j)
  let small : K ⊕ ι ⊕ (ι ⊕ Q) → Pay
    | .inl k => r k
    | .inr (.inl j) => fun i p => h.h j i ((Y.s i).step p) - h.h j i p
    | .inr (.inr j) => w j
  have hs : ∀ j, Tendsto (fun i => (Y.s i).avg fun p => |small j i p|) Y.U (𝓝 0) := by
    rintro (k | (j | l))
    · exact hr k
    · exact (h.ok j).slow
    · exact hw l
  obtain ⟨C, bank, equip, pred, cap, tiny⟩ := H.finance Y (f := obs) (r := small) ho hg hs
  have paid (j : ι) : Paid Y C (h.h j) :=
    ⟨tiny (.inr (.inl j)), fine (.inl j) C (tiny (.inr (.inr (.inl j))))⟩
  exact ⟨C, ⟨bank, equip, paid, fun j b => pred (.inr (j, b))⟩,
    fun i => pred (.inl i), cap, fun k => tiny (.inl k),
    fun q => fine (.inr q) C (tiny (.inr (.inr (.inr q))))⟩

end Erdos104.L
