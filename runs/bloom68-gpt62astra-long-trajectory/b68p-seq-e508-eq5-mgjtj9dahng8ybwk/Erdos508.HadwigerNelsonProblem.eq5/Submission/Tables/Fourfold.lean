import Submission.Tables.ParityCertificate
import Submission.Tables.PhaseCertificate
import Submission.Tables.Packing
import Submission.Tables.Frames

/-! # Fourfold sweeps, in arbitrary coordinates

The main API is `Rules.alternates` (one transition to any different word)
and `Rules.repeated_of_opposite` (one pair of complementary exterior
signatures). The words, foot lists and two fresh tables are Finset-valued.
The only hypothesis about the name `e` is that it lies outside the actual
fourfold list `T`. No geometric orbit reduction is a premise of the API.
-/

namespace Erdos508.Tables
open Checked

variable {T : Mask} {W D : Word} {P : Feet} {B : Fresh} {e : Fin 5}

private def frameTable (σ : Equiv.Perm (Fin 5)) (t : Fin 6) (b : Fresh) : Fresh :=
  fun a i k => rename σ (b a (turnFoot t i) (t+k))

private theorem framed (h : Rules T W D P B) (he : e ∉ T) {σ : Equiv.Perm (Fin 5)}
    (hs : σ e = 4) (t : Fin 6) : Rules standard (fun k => rename σ (W (t+k)))
    (fun k => rename σ (D (t+k))) (fun i => rename σ (P (turnFoot t i))) (frameTable σ t B) := by
  have hs' : 4 ∉ rename σ T := by simpa only [← hs, mem_rename] using he
  have h' := (h.turn t).rename σ
  rw [four_eq_erase h'.four hs'] at h'
  exact h'

private theorem frame_first {σ : Equiv.Perm (Fin 5)} {t : Fin 6} (hf : rename σ (B 0 6 t) = {0,1}) :
    frameTable σ t B 0 6 0 = {0,1} := by simpa [frameTable] using hf

/-- First sweep. Even a *single* transition from `W` to any `D ≠ W`
forces alternation. In particular this applies separately to each occurrence.
The exterior-containing lists are not asserted to be singletons. -/
theorem Rules.alternates (h : Rules T W D P B) (he : e ∉ T) (change : D ≠ W) : Alternates e W := by
  rw [← h.last₀]; intro t
  constructor
  · intro hnext hcur; exact Finset.disjoint_left.mp (h.row 0 6 t) hcur hnext
  · intro hcur; by_contra hnext
    obtain ⟨σ,hs,hf⟩ := pair_frame (h.internal_card he 0 t hcur) hcur
    obtain ⟨j,hj⟩ : ∃ j : Fin 6, B 0 6 (t+j) ≠ B 1 6 (t+j) := by
      by_contra! hsame
      apply change; funext i
      have ht : t + (i-t) = i := by rw [add_comm, sub_add_cancel]
      simpa only [ht, h.last₀, h.last₁] using (hsame (i-t)).symm
    have pat : Pattern false (frameTable σ t B) j := {
      first := frame_first hf
      second := fun _ => by simpa [frameTable, ← hs] using hnext
      change := fun _ hsame => hj (rename_injective σ hsame)
      bits := by simp
      diverse := by simp }
    exact no_model parityEmpty _ (model_of_rules (framed h he hs t) pat)

private theorem phase_six {v : Fin 6 → Prop} (step : ∀ k, v (k+1) ↔ ¬v k) (h0 : ¬v 0) :
    ∀ k, ¬v k ↔ 0 = k.val % 2 := by
  have h1 : v 1 := (step 0).mpr h0
  have h2 : ¬v 2 := fun h => (step 1).mp h h1
  have h3 : v 3 := (step 2).mpr h2
  have h4 : ¬v 4 := fun h => (step 3).mp h h3
  have h5 : v 5 := (step 4).mpr h4
  intro k; fin_cases k <;> simp [h0,h1,h2,h3,h4,h5]

/-- Last sweep. Complementarity itself implies the words are different, so
it is unnecessary to assume in addition that they have already passed the
first sweep. At least one of the two words has three identical internal
pairs. This theorem does not exclude that word by geometry. -/
theorem Rules.repeated_of_opposite (h : Rules T W D P B) (he : e ∉ T) (opp : Opposite e W D) :
    Repeated e W ∨ Repeated e D := by
  have changed : D ≠ W := by
    rintro rfl; have hh := opp 0; tauto
  have altW := h.alternates he changed
  have altD : Alternates e D := by
    intro k; rw [opp (k+1), altW k, opp k]
  obtain ⟨t,ht⟩ : ∃ t, e ∉ W t := by
    by_cases h0 : e ∈ W 0
    · exact ⟨1, fun hh => (altW 0).mp hh h0⟩
    · exact ⟨0,h0⟩
  have ht' : e ∉ B 0 6 t := h.last₀ ▸ ht
  obtain ⟨σ,hs,hf⟩ := pair_frame (h.internal_card he 0 t ht') ht'
  have chartW : ∀ k : Fin 6, (e ∉ W (t+k) ↔ 0 = k.val % 2) := by
    apply phase_six (v := fun k => e ∈ W (t+k))
    · intro k; simpa [add_assoc] using altW (t+k)
    · simpa using ht
  have chart : ∀ (a : Fin 2) k, (e ∉ B a 6 (t+k) ↔ a.val = k.val % 2) := by
    intro a k; fin_cases a
    · simpa [h.last₀] using chartW k
    · change (e ∉ B 1 6 (t+k) ↔ 1 = k.val % 2)
      rw [h.last₁, opp (t+k)]
      rw [chartW k]
      omega
  by_contra! hn
  have noRepeat (a : Fin 2) : ¬ Repeated e (B a 6) := by
    fin_cases a
    · simpa [h.last₀] using hn.1
    · simpa [h.last₁] using hn.2
  have alt (a : Fin 2) : Alternates e (B a 6) := by
    fin_cases a
    · simpa [h.last₀] using altW
    · simpa [h.last₁] using altD
  have pat : Pattern true (frameTable σ t B) 0 := {
    first := frame_first hf
    second := by simp
    change := by simp
    bits := fun _ a k => by simpa [frameTable, ← hs] using chart a k
    diverse := by
      intro _ a
      let k : Fin 6 := a.castLE (by decide)
      have hm : e ∉ B a 6 (t+k) := (chart a k).mpr (Nat.mod_eq_of_lt a.isLt).symm
      have diff : B a 6 (t+k) ≠ B a 6 (t+k+2) ∨ B a 6 (t+k) ≠ B a 6 (t+k+4) := by
        by_contra! eq
        exact noRepeat a ⟨t+k, hm, h.internal_card he a _ hm, eq.1.symm, eq.2.symm, alt a⟩
      simpa [frameTable, ← add_assoc, (rename_injective σ).eq_iff, k] using diff }
  exact no_model phaseEmpty _ (model_of_rules (framed h he hs t) pat)

/-- A version needing disagreement only at *one* slot. Both words then pass
the first sweep (use the same tables in either order), so their exterior
bits are opposite everywhere. -/
theorem Rules.repeated_of_phase_at (h : Rules T W D P B) (he : e ∉ T) (k : Fin 6)
    (hk : e ∈ D k ↔ e ∉ W k) : Repeated e W ∨ Repeated e D := by
  have hd : D ≠ W := by rintro rfl; tauto
  have w := h.alternates he hd
  have d := h.swap.alternates he hd.symm
  have step (j : Fin 6) (hj : e ∈ D j ↔ e ∉ W j) : e ∈ D (j+1) ↔ e ∉ W (j+1) := by
    rw [d j, w j, hj]
  have succ (n : Nat) : Fin.ofNat 6 (n+1) = Fin.ofNat 6 n + 1 := by
    apply Fin.ext; simp [Fin.val_add, Fin.ofNat]
  have walk (n : Nat) : e ∈ D (k+(Fin.ofNat 6 n)) ↔ e ∉ W (k+(Fin.ofNat 6 n)) := by
    induction n with
    | zero => simpa using hk
    | succ n ih => simpa only [succ, add_assoc] using step (k+(Fin.ofNat 6 n)) ih
  apply h.repeated_of_opposite he
  intro i
  have hi : k + (i-k) = i := by rw [add_comm, sub_add_cancel]
  simpa only [Fin.ofNat_val_eq_self, hi] using walk (i-k).val

/-- Occurrence-predicate interface: geometry only has to extract *some*
distinct second word and actual tables for each occurring word. -/
theorem alternates_of_transitions (occurs : Word → Prop) (he : e ∉ T)
    (transitions : ∀ W, occurs W → ∃ D P B, D ≠ W ∧ Rules T W D P B) :
    ∀ W, occurs W → Alternates e W := by
  intro W hW
  obtain ⟨D,P,B,hd,h⟩ := transitions W hW
  exact h.alternates he hd

end Erdos508.Tables
