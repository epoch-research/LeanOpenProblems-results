import Submission.Proof.Keys18

/-! A finite, commonly priced scheme on the genuine deletion keys. The size of the
word bank and of a single sampled palette, not the number of edges, pays for the
whole family. No realization made for one edge is used at other candidate keys. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Scheme20
open Finset Brun18.DelMeso Brun18.DelMeso.Keys

abbrev Index := Option (Finset ℕ × List ℕ)

/-- Test data shared by the entire box. `legal` is a static condition such as a
bin-count certificate; conditions depending on the candidate length go in `profile`. -/
structure Bank where
  masks : Finset (Finset ℕ)
  words : Finset (List ℕ)
  legal : Finset ℕ → List ℕ → Prop
  plain : Test
  profile : Finset ℕ → List ℕ → Test

/-- Actual joint period of the tiny and sampled prime coordinates. -/
def span (w : ℕ) (S : Finset ℕ) : ℕ := primorial w * ∏ p ∈ S, p

def Paid (w : ℕ) (S : Finset ℕ) : Prop :=
  0 < span w S ∧ (span w S : ℝ) ≤ Real.exp (4 * (w : ℝ))

lemma paid_of_price (w : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, 0 < p)
    (hc : (span w S : ℝ) ≤ Real.exp (4 * (w : ℝ))) : Paid w S :=
  ⟨Nat.mul_pos (primorial_pos _) (Finset.prod_pos hs), hc⟩

lemma core_price (w : ℕ) : (primorial w : ℝ) ≤ Real.exp (4 * (w : ℝ)) := by
  have h : (4:ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp 4]
  calc (primorial w : ℝ) ≤ (4:ℝ)^w := by exact_mod_cast primorial_le_four_pow w
       _ ≤ (Real.exp 4)^w := pow_le_pow_left₀ (by norm_num) h w
       _ = _ := by rw [← Real.exp_nat_mul, mul_comm]

namespace Bank

noncomputable def pairs (a : Bank) (w : ℕ) : Finset (Finset ℕ × List ℕ) := by
  classical exact (a.masks ×ˢ a.words).filter (fun z ↦ a.legal z.1 z.2 ∧ Paid w z.1)

lemma pair_iff (a : Bank) (w : ℕ) (S : Finset ℕ) (r : List ℕ) :
    (S,r) ∈ a.pairs w ↔ S ∈ a.masks ∧ r ∈ a.words ∧ a.legal S r ∧ Paid w S := by
  classical simp only [pairs, mem_filter, mem_product]; tauto

/-- The same option type is used for every grid and every signed interval. -/
def period (w : ℕ) : Index → ℕ
  | none => primorial w
  | some sr => span w sr.1

def eval (a : Bank) : Index → Test
  | none => a.plain
  | some sr => a.profile sr.1 sr.2

noncomputable def scheme (a : Bank) (w : ℕ) (I : Finset ι) (lev : ι → ℕ)
    (Q : ι → Finset ℕ) : Scheme ι Index where
  bands := I
  level := lev
  probes := Q
  tests := (a.pairs w).insertNone
  period _ := period w
  test _ i _ := a.eval i

lemma count_le (a : Bank) (w : ℕ) (I : Finset ι) (lev : ι → ℕ) (Q : ι → Finset ℕ) :
    (a.scheme w I lev Q).tests.card ≤ a.masks.card * a.words.card + 1 := by
  classical
  change (a.pairs w).insertNone.card ≤ _
  rw [Finset.card_insertNone]
  apply Nat.add_le_add_right
  exact (card_filter_le ..).trans_eq (card_product ..)

/-- Once a fixed word bank fits below `w`, just one extra power of `w` suffices.
In particular the exponent can be chosen before asking for any rarity power. -/
lemma count (a : Bank) (w : ℕ) (I : Finset ι) (lev : ι → ℕ) (Q : ι → Finset ℕ) (e : ℕ)
    (hm : a.masks.card ≤ w^e) (hw : a.words.card < w) :
    (a.scheme w I lev Q).tests.card ≤ w^(e+1) := by
  have hwpos : 0 < w := (Nat.zero_le _).trans_lt hw
  have hwp := Nat.pow_pos (n:=e) hwpos
  calc (a.scheme w I lev Q).tests.card ≤ a.masks.card * a.words.card + 1 := a.count_le ..
       _ ≤ w^e * a.words.card + w^e := Nat.add_le_add (Nat.mul_le_mul_right _ hm) hwp
       _ = w^e * (a.words.card+1) := (Nat.mul_succ ..).symm
       _ ≤ w^(e+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hw

lemma prices (a : Bank) (w : ℕ) (I : Finset ι) (lev : ι → ℕ) (Q : ι → Finset ℕ)
    (s : ι) : ∀ k ∈ (a.scheme w I lev Q).tests,
      0 < (a.scheme w I lev Q).period s k ∧
        ((a.scheme w I lev Q).period s k : ℝ) ≤ Real.exp (4 * (w : ℝ)) := by
  rintro (_ | ⟨S,r⟩) hr
  · exact ⟨primorial_pos _,core_price w⟩
  · exact ((a.pair_iff w S r).mp (some_mem_insertNone.mp hr)).2.2.2

/-- Evaluation on a *true* child row before choosing a pivot. -/
def Fires (x : Run) (T : Test) (M : ℕ) (y : ℕ × ℕ) : Prop :=
  T (length x.b x.Y (CloudBook.stride x.g y)) (trueRow x.b M (CloudBook.stride x.g y))

/-- Both alternatives refer to the same true edge. In the profiled alternative
membership, price, and evaluation are for one and the same mask and word. -/
def Witness (a : Bank) (x : Run) (w : ℕ) (y : ℕ × ℕ) : Prop :=
  Fires x a.plain (primorial w) y ∨ ∃ S ∈ a.masks, ∃ r ∈ a.words,
    a.legal S r ∧ Paid w S ∧ Fires x (a.profile S r) (span w S) y

lemma chosen (a : Bank) (x : Run) (w : ℕ) (I : Finset ι) (lev : ι → ℕ) (Q : ι → Finset ℕ)
    (y : ℕ × ℕ) (s : ι) (q : ℕ) (hy : a.Witness x w y) :
    ∃ k ∈ (a.scheme w I lev Q).tests,
      Fires x ((a.scheme w I lev Q).test s k q) ((a.scheme w I lev Q).period s k) y := by
  rcases hy with hz | ⟨S,hS,r,hr,hg,hp,hf⟩
  · exact ⟨none,none_mem_insertNone,hz⟩
  · exact ⟨some (S,r),some_mem_insertNone.mpr ((a.pair_iff ..).mpr ⟨hS,hr,hg,hp⟩),hf⟩

lemma hits (a : Bank) (x : Run) (w : ℕ) (I : Finset ι) (lev : ι → ℕ) (Q : ι → Finset ℕ)
    (h : ∀y∈x.B,a.Witness x w y) :
    ∀ y ∈ x.B, ∀ s ∈ (a.scheme w I lev Q).bands, ∀ q ∈ (a.scheme w I lev Q).probes s,
      q ∣ y.1 → ∃ k ∈ (a.scheme w I lev Q).tests, Fires x ((a.scheme w I lev Q).test s k q)
        ((a.scheme w I lev Q).period s k) y :=
  fun y hy s _ q _ _ ↦ a.chosen x w I lev Q y s q (h y hy)

/-- Rarity means a bound on the *actual* menu, including both candidate lengths. -/
def Few (x : Run) (T : Test) (M : ℕ) (y : ℕ × ℕ) (q fee : ℕ) : Prop :=
  (catalog T M q (key x.b x.Y M (CloudBook.stride x.g y))).card * fee ≤ q

/-- Branchwise rarity hypotheses only for physical active parents. `h₁` is not
asked to bound the test of one profile with a different profile's period. -/
lemma rare (a : Bank) (x : Run) (w : ℕ) (I : Finset ι) (lev : ι → ℕ) (Q : ι → Finset ℕ)
    (fee : ℕ)
    (h₀ : ∀ s ∈ I, ∀ y ∈ x.active (a.scheme w I lev Q) s none, ∀ q ∈ Q s,
      Few x a.plain (primorial w) y q fee)
    (h₁ : ∀ s ∈ I, ∀ S ∈ a.masks, ∀ r ∈ a.words, a.legal S r → Paid w S →
      ∀ y ∈ x.active (a.scheme w I lev Q) s (some (S,r)), ∀ q ∈ Q s,
        Few x (a.profile S r) (span w S) y q fee) :
    let d := a.scheme w I lev Q
    ∀ s ∈ d.bands, ∀ k ∈ d.tests, ∀ y ∈ x.active d s k, ∀ q ∈ d.probes s,
      (catalog (d.test s k q) (d.period s k) q (x.sig d s k y)).card * fee ≤ q := by
  intro d s hs
  rintro (_ | ⟨S,r⟩) hk
  · exact h₀ s hs
  · obtain ⟨hS,hr,hg,hp⟩ := (a.pair_iff _ _ _).1 (some_mem_insertNone.mp hk)
    exact h₁ s hs S hS r hr hg hp

end Bank
end Erdos970.Scheme20
