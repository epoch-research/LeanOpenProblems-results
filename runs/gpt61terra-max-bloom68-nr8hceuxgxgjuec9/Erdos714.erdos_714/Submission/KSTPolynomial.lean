import FormalConjecturesUtil
import Submission.KSTCounting

/-!
# Kővári–Sós–Turán: finite polynomial bounds

Combining the star count with an elementary falling-factorial inequality and
convexity of `x ↦ x^s` proves a polynomial form of KST.  In particular,
for a `K_{s,t}`-free graph with `n` vertices and `m` edges,

`(2*m - n*(s-1))^s ≤ n^(s-1) * (t-1) * n.descFactorial s`.

The subtraction here is natural-number subtraction, so the bound is valid
without a hypothesis on the average degree and for all vertex counts.
-/

open Finset SimpleGraph

namespace Erdos714KST

variable {V : Type*}

/-- The finite power-mean inequality for natural-valued functions. -/
theorem sum_pow_le_card_pow_mul_sum_pow {α : Type*} [Fintype α]
    (f : α → ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (∑ i, f i)^s ≤ (Fintype.card α)^(s-1) * ∑ i, (f i)^s := by
  classical
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (univ : Finset α)
    (f := fun i ↦ (f i : ℝ)) (p := (s : ℝ))
    (by exact_mod_cast hs) (by intros; positivity)
  have hs' : (s : ℝ) - 1 = ((s - 1 : ℕ) : ℝ) := by
    simpa using (Nat.cast_sub (R := ℝ) hs).symm
  rw [hs'] at h
  simp only [card_univ, Real.rpow_natCast] at h
  exact_mod_cast h

/-- An elementary lower bound for a falling factorial, with the base clipped at zero. -/
theorem clipped_pow_le_descFactorial (d s : ℕ) (hs : 1 ≤ s) :
    (d - (s-1))^s ≤ d.descFactorial s := by
  calc
    (d - (s-1))^s ≤ (d + 1 - s)^s := Nat.pow_le_pow_left (by omega) s
    _ ≤ d.descFactorial s := Nat.pow_sub_le_descFactorial d s

/-- The power sum of clipped degrees is bounded by the star count. -/
theorem sum_clipped_degree_pow_le {s t : ℕ} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hs : 1 ≤ s)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (∑ v : V, (G.degree v - (s-1))^s) ≤
      (t-1) * (Fintype.card V).descFactorial s := by
  classical
  calc
    (∑ v : V, (G.degree v - (s-1))^s)
        ≤ ∑ v : V, (G.degree v).descFactorial s := by
          exact sum_le_sum fun v _ ↦ clipped_pow_le_descFactorial (G.degree v) s hs
    _ = s.factorial * (∑ v : V, (G.degree v).choose s) := by
      simp_rw [Nat.descFactorial_eq_factorial_mul_choose, Finset.mul_sum]
    _ ≤ s.factorial * ((t-1) * (Fintype.card V).choose s) :=
      Nat.mul_le_mul_left _ (sum_choose_degree_le G hfree)
    _ = (t-1) * (Fintype.card V).descFactorial s := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring

/-- Finite polynomial form of KST with the full falling factorial on the right. -/
theorem graph_kst_descFactorial {s t : ℕ} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hs : 1 ≤ s)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (2 * G.edgeFinset.card - (Fintype.card V) * (s-1))^s ≤
      (Fintype.card V)^(s-1) * ((t-1) * (Fintype.card V).descFactorial s) := by
  classical
  have hdegrees : 2 * G.edgeFinset.card ≤
      (∑ v : V, (G.degree v - (s-1))) + (Fintype.card V) * (s-1) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      (∑ v : V, G.degree v) ≤ ∑ v : V, ((G.degree v - (s-1)) + (s-1)) := by
        apply sum_le_sum
        intro v _
        omega
      _ = (∑ v : V, (G.degree v - (s-1))) + (Fintype.card V) * (s-1) := by
        simp [sum_add_distrib]
  have hclip : 2 * G.edgeFinset.card - (Fintype.card V) * (s-1) ≤
      ∑ v : V, (G.degree v - (s-1)) := by omega
  calc
    (2 * G.edgeFinset.card - (Fintype.card V) * (s-1))^s
        ≤ (∑ v : V, (G.degree v - (s-1)))^s := Nat.pow_le_pow_left hclip s
    _ ≤ (Fintype.card V)^(s-1) * ∑ v : V, (G.degree v - (s-1))^s :=
      sum_pow_le_card_pow_mul_sum_pow (fun v ↦ G.degree v - (s-1)) hs
    _ ≤ (Fintype.card V)^(s-1) * ((t-1) * (Fintype.card V).descFactorial s) :=
      Nat.mul_le_mul_left _ (sum_clipped_degree_pow_le G hs hfree)

/-- A simpler, slightly weaker polynomial form, valid for every graph order. -/
theorem graph_kst_polynomial {s t : ℕ} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hs : 1 ≤ s)
    (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (2 * G.edgeFinset.card - (Fintype.card V) * (s-1))^s ≤
      (t-1) * (Fintype.card V)^(2*s-1) := by
  calc
    _ ≤ (Fintype.card V)^(s-1) * ((t-1) * (Fintype.card V).descFactorial s) :=
      graph_kst_descFactorial G hs hfree
    _ ≤ (Fintype.card V)^(s-1) * ((t-1) * (Fintype.card V)^s) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
    _ = (t-1) * (Fintype.card V)^(2*s-1) := by
      have h : s-1+s = 2*s-1 := by omega
      rw [← h, pow_add]
      ring

/-- The same falling-factorial inequality for the exact extremal number. -/
theorem extremal_kst_descFactorial (n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (2 * extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) - n*(s-1))^s ≤
      n^(s-1) * ((t-1) * n.descFactorial s) := by
  classical
  let i : Fin s := ⟨0, hs⟩
  let j : Fin t := ⟨0, ht⟩
  have hK : completeBipartiteGraph (Fin s) (Fin t) ≠ ⊥ := by
    intro heq
    have ha : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inl i) (.inr j) := by simp
    rw [heq] at ha
    exact (bot_adj _ _).mp ha
  obtain ⟨G, hdec, hG⟩ := exists_isExtremal_free (V := Fin n) hK
  let : DecidableRel G.Adj := hdec
  have h := graph_kst_descFactorial G hs hG.1
  have he := card_edgeFinset_of_isExtremal_free hG
  simpa only [Fintype.card_fin, he] using h

/-- Polynomial KST inequality for the exact extremal number. -/
theorem extremal_kst_polynomial (n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (2 * extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) - n*(s-1))^s ≤
      (t-1) * n^(2*s-1) := by
  calc
    _ ≤ n^(s-1) * ((t-1) * n.descFactorial s) := extremal_kst_descFactorial n s t hs ht
    _ ≤ n^(s-1) * ((t-1) * n^s) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
    _ = (t-1) * n^(2*s-1) := by
      have h : s-1+s = 2*s-1 := by omega
      rw [← h, pow_add]
      ring

#print axioms sum_pow_le_card_pow_mul_sum_pow
#print axioms clipped_pow_le_descFactorial
#print axioms sum_clipped_degree_pow_le
#print axioms graph_kst_descFactorial
#print axioms graph_kst_polynomial
#print axioms extremal_kst_descFactorial
#print axioms extremal_kst_polynomial

end Erdos714KST
