import Submission.Patterns
import Submission.Dyadic

/-!
A local test for square products using only the 2-adic characters and
prime supports. Once we fix the 2-adic state and the masks for primes
at least 7, the columns for 3 and 5 are determined, with no search.
-/

namespace Erdos672
namespace ShortSquares

open Masks

def coeffs (i j l r s t u : Bool) :=
  coeff 2 i * (coeff 3 j * (coeff 5 l * (coeff 7 r * (coeff 11 s * (coeff 13 t * coeff 17 u)))))

def vector (v a b r s t u : ℕ) (i : ℕ) := coeffs (v.testBit i) (a.testBit i)
  (b.testBit i) (r.testBit i) (s.testBit i) (t.testBit i) (u.testBit i)

private def bucket (x : ℕ) := x % 8191

private def mark : List ℕ → ℕ
  | [] => 0
  | t :: l => (1 <<< bucket t) ||| mark l

private theorem mark_ok {x : ℕ} {l : List ℕ} (h : x ∈ l) : (mark l).testBit (bucket x) := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [mark, Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl | hm
    · simp [Nat.testBit_shiftLeft]
    · simp [ih hm]

/-- Hash the possible sums of two columns. A set bit is necessary only,
so hash collisions do not affect soundness. -/
private def index (k : ℕ) :=
  mark ((rows k 5).flatMap fun b => (rows k 13).map fun t => b ^^^ t)

private theorem index_ok {k b t : ℕ} (hb : b ∈ rows k 5) (ht : t ∈ rows k 13) :
    (index k).testBit (bucket (b ^^^ t)) :=
  mark_ok (List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨t, ht, rfl⟩⟩)

def check (k : ℕ) : Bool := (states k).all fun h =>
  (rows k 7).all fun r =>
    !(index k).testBit (bucket (h.beta ^^^ r)) || (rows k 13).all fun t =>
      let b := h.beta ^^^ r ^^^ t
      !valid k 5 b || (rows k 11).all fun s =>
        let a := h.alpha ^^^ r ^^^ s
        !valid k 3 a || (rows k 17).all fun u =>
          Patterns.scan k (vector h.two a b r s t u)

private theorem local_code : ∀ i j l r s t u,
    core (coeffs i j l r s t u) = code i (j ^^ r ^^ s) (l ^^ r ^^ t) := by
  decide +kernel

variable {n d k q : ℕ}

private theorem vector_ok (hk' : k ≤ 19) (hn : 0 < n) (hc : n.Coprime d)
    (he : apProd n d k = q ^ 2) :
    let c := col n d k
    ∀ i < k, vector (c 2) (c 3) (c 5) (c 7) (c 11) (c 13) (c 17) i = label 2 (n + i*d) := by
  have hs : ∀ p : Fin 19, p.val.Prime → p.val ∈ ({2,3,5,7,11,13,17} : Finset ℕ) := by decide
  intro c i hi
  rw [as_prod (S := {2,3,5,7,11,13,17}) (fun p hp hp' => hs ⟨p, by omega⟩ hp) hn hc he hi]
  simp [vector, coeffs, c, Finset.prod_insert]

private theorem xor3 (a b c : ℕ) : a ^^^ b ^^^ c ^^^ b ^^^ c = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

private theorem filter_ok {a : ℕ} {A : List ℕ} {P : ℕ → Bool} {b : Bool}
    (h : !b || A.all P) (hb : b) (ha : a ∈ A) : P a := by
  rw [hb, Bool.not_true, Bool.false_or] at h
  exact List.all_eq_true.mp h _ ha

theorem check_ok (hk : 4 ≤ k) (hk' : k ≤ 19) (hchk : check k) : PrimeObstruction k 2 := by
  intro n d hn hd hc q he
  let c := col n d k
  have hv := vector_ok hk' hn hc he
  have hi : State.mk (c 2) (c 3 ^^^ c 7 ^^^ c 11) (c 5 ^^^ c 7 ^^^ c 13) ∈ states k := by
    have hs (p) : Short k (c p) := short_col _ _ _ _
    have hp (p) : par k (c p) = false := par_col p hn he
    refine mem_states (by omega) hn hc (hs _) (((hs _).xor (hs _)).xor (hs _))
      (((hs _).xor (hs _)).xor (hs _)) (hp _) (by simp [par_xor, hp]) (by simp [par_xor, hp]) ?_
    intro i h
    rw [← hv i h]
    simp only [Nat.testBit_xor]
    exact local_code _ _ _ _ _ _ _
  have H := List.all_eq_true.mp hchk _ hi
  have hr (p) (hp : Nat.Prime p) : c p ∈ rows k p := col_mem hp hn hc he
  have H7 := List.all_eq_true.mp H _ (hr 7 (by decide))
  have hidx : (index k).testBit (bucket ((c 5 ^^^ c 7 ^^^ c 13) ^^^ c 7)) := by
    have h1 : c 5 ^^^ c 7 ^^^ c 13 ^^^ c 7 = c 5 ^^^ c 13 := by
      rw [Nat.xor_assoc _ _ (c 7), Nat.xor_comm (c 13) (c 7), ← Nat.xor_assoc,
        Nat.xor_assoc (c 5), Nat.xor_self, Nat.xor_zero]
    rw [h1]
    exact index_ok (hr 5 (by decide)) (hr 13 (by decide))
  have H13 := filter_ok H7 hidx (hr 13 (by decide))
  dsimp only at H13
  rw [xor3] at H13
  have H11 := filter_ok H13 (valid_col k (by decide : Nat.Prime 5) hc) (hr 11 (by decide))
  rw [xor3] at H11
  exact Patterns.scan_ok hk hn hd hv
    (filter_ok H11 (valid_col k (by decide : Nat.Prime 3) hc) (hr 17 (by decide)))

end ShortSquares

end Erdos672
