import Submission.Rigidity713.RoundTools

/-! # From near-Latin multiplication to short words

A permutation tracks the centers if, except at a bounded number of indices `a`, it
carries `g a` near `g (p a)`. Errors add through multiplication and are unchanged by inversion.
The only words needed here have length at most four.
-/

open Finset Fintype
open scoped Classical

namespace Rigidity713.Rounding

variable {V : Type*} [Fintype V] {g : V → Equiv.Perm V} {S : Finset V} {e : ℕ}

def Tracks (g : V → Equiv.Perm V) (p : Equiv.Perm V) (d : ℕ) : Prop :=
  Often d (fun a => Near d (p * g a) (g (p a)))

namespace Tracks

variable {d d' : ℕ} {p q : Equiv.Perm V}

theorem mul (hp : Tracks g p d) (hq : Tracks g q d') : Tracks g (p*q) (d+d') := by
  apply ((Often.comp hp q).and hq).mono
  intro a ⟨ha, hb⟩
  simpa only [Nat.add_comm d' d, mul_assoc, Equiv.Perm.mul_apply] using (hb.left p).trans ha

theorem inv (hp : Tracks g p d) : Tracks g p⁻¹ d := by
  apply (Often.comp hp p⁻¹).mono
  intro a ha
  have hh := ha.symm.left p⁻¹
  rw [inv_mul_cancel_left] at hh
  simpa [Equiv.Perm.inv_def] using hh

end Tracks

/-- Word representatives are ordered pairs from the separated set. -/
abbrev Pair (S : Finset V) := ↥S × ↥S

def word (g : V → Equiv.Perm V) {S : Finset V} (t : Pair S) : Equiv.Perm V :=
  g t.1 * (g t.2)⁻¹

theorem mem_often (h : RoundData g S e) : Often e (fun a => a ∈ S) := by
  unfold Often countP
  convert h.fewBad using 1
  apply congrArg Finset.card
  ext a
  simp

theorem tracks_gen (h : RoundData g S e) (x : S) : Tracks g (g x) e := by
  unfold Tracks Often countP
  convert h.close x x.property using 1
  apply congrArg Finset.card
  ext a
  simp [Near]

theorem tracks_pair (h : RoundData g S e) (t : Pair S) : Tracks g (word g t) (2*e) := by
  simpa only [word, two_mul] using (tracks_gen h t.1).mul (tracks_gen h t.2).inv

/-- If two relative words are moderately close, the separation hypothesis forces a
common target at a simultaneously usable source. This shrinks their distance to `4e`. -/
theorem word_gap (h : RoundData g S e) (hs : 1000*e < card V) (i j : Pair S)
    (hn : Near (100*e) (word g i) (word g j)) : Near (4*e) (word g i) (word g j) := by
  let p := word g i
  let q := word g j
  obtain ⟨a, ⟨ha, hb⟩, hps, hqs⟩ :=
    ((Often.and (tracks_pair h i) (tracks_pair h j)).and
      (((mem_often h).comp p).and ((mem_often h).comp q))).exists_of_lt (by omega)
  change Near (2*e) (p * g a) (g (p a)) at ha
  change Near (2*e) (q * g a) (g (q a)) at hb
  have heq : p a = q a := by
    by_contra hne
    have hlo := h.sep (p a) hps (q a) hqs hne
    have hup := (ha.symm.trans (hn.right (g a))).trans hb
    change ham (g (p a)) (g (q a)) ≤ _ at hup
    omega
  rw [heq] at ha
  exact (ha.trans hb.symm).cancel_right.weaken (by omega)

/-- Approximate product closure: track a four-letter word and use its two endpoints. -/
theorem word_mul (h : RoundData g S e) (hs : 1000*e < card V) (i j : Pair S) :
    ∃ k : Pair S, Near (4*e) (word g k) (word g i * word g j) := by
  let w := word g i * word g j
  have hw : Tracks g w (4*e) := by
    simpa only [show 2*e + 2*e = 4*e by omega] using (tracks_pair h i).mul (tracks_pair h j)
  obtain ⟨a, ht, ha, hwa⟩ :=
    (Often.and hw ((mem_often h).and ((mem_often h).comp w))).exists_of_lt (by omega)
  refine ⟨(⟨w a,hwa⟩, ⟨a,ha⟩), ?_⟩
  simpa [word, mul_assoc, w] using ht.symm.right (g a)⁻¹

end Rigidity713.Rounding
