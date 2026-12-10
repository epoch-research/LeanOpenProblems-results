import Submission.Proof.Work1.PairReplace
import Submission.Proof.Work7.SmoothWindow

/-! Exact f129 specialization to the physical smooth CRT rows on one common
signed translate `A+n`, `1 ≤ n ≤ X`. The replacement need not be decreasing
after prepending `q`: its suffix primes may lie between `q` and `Z`. Nodup,
not sortedness of that concatenation, justifies the product modulus. -/
noncomputable section
open Finset Pass31
open scoped Classical ArithmeticFunction.Moebius
namespace PairTree1

/-- All hits along a squarefree prime list are exactly divisibility of its product. -/
theorem row_eq_rowMass (A : ℤ) (X : ℕ) {l : List ℕ} (hnd : l.Nodup)
    (hpr : ∀ r ∈ l, r.Prime) :
    row (Icc 1 X) (fun n : ℕ => Smooth7.rw ((n:ℝ) / X)) (fun n p => (p : ℤ) ∣ A + n) l =
      Smooth7.rowMass A X l.prod := by
  have hprod : ∏ r ∈ l.toFinset, r = l.prod := by simpa using List.prod_toFinset id hnd
  have hiff (n : ℕ) : ((l.prod : ℕ) : ℤ) ∣ A + n ↔ ∀ r ∈ l, (r : ℤ) ∣ A + n := by
    simpa only [hprod, List.mem_toFinset] using
      Cof13.prod_dvd_iff l.toFinset (fun r hr => hpr r (List.mem_toFinset.mp hr)) (A + n)
  simp only [row, Smooth7.rowMass, Cof13.row, sum_filter, hits, ← hiff, mul_ite, mul_one, mul_zero]

/-- The collected replaced rows use literal squarefree prime products (although
`p :: q :: l` need not be an old passed path). -/
theorem Geometry.new_nodup_prime {s : State} {P Q : Finset ℕ} {D : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → ℕ}
    (g : Geometry s P Q D Z) {p q : ℕ} {l : List ℕ} (hp : p ∈ P) (hq : q ∈ Q)
    (hl : l ∈ tails (D p q) (Z p q) q) :
    (p :: q :: l).Nodup ∧ ∀ r ∈ (p :: q :: l), r.Prime := by
  have e := g.passed.edges hp hq
  have h := mem_paths.mp (mem_filter.mp hl).1
  have hpq : q < p := (mem_kids.mp e.2).1
  have hpl := tails_notMem_left (g.bounds p hp q hq).2.1 hl
  have hql := (mem_filter.mp hl).2
  constructor
  · exact List.nodup_cons.mpr ⟨by simpa only [List.mem_cons, not_or] using And.intro hpq.ne' hpl,
      List.nodup_cons.mpr ⟨hql,h.nodup⟩⟩
  · exact List.forall_mem_cons.mpr ⟨(mem_kids.mp e.1).2.1,
      List.forall_mem_cons.mpr ⟨(mem_kids.mp e.2).2.1,h.prime⟩⟩

/-- Weighted true root survivor in the original one-based physical interval. -/
def smoothSurvivor (A : ℤ) (X : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => ∀ p ∈ below (root X).w, ¬ (p:ℤ) ∣ A + n),
    Smooth7.rw ((n:ℝ) / X)

theorem smoothSurvivor_eq (A : ℤ) (X : ℕ) : smoothSurvivor A X =
    ∑ n ∈ Icc 1 X, Smooth7.rw ((n:ℝ)/X) * survive (fun p => (p:ℤ) ∣ A + n) (root X).w := by
  simp only [smoothSurvivor, sum_filter, survive, mul_ite, mul_one, mul_zero]

/-- Literal physical f129 §2 lower bound. The new cofactor sum is in `d`
coordinates, with its exact signed Möbius coefficient and its separate marker
mask `¬q ∣ d`; this is the order needed for fixed-cofactor dyadic pooling. -/
theorem smooth_le (A : ℤ) {X : ℕ} {P Q : Finset ℕ} {D : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → ℕ}
    (g : Geometry (root X) P Q D Z) :
    (∑ l ∈ untouched (root X) P Q, (-1 : ℝ)^l.length * Smooth7.rowMass A X l.prod) +
      (∑ p ∈ P, ∑ q ∈ Q, ∑ d ∈ (State.mk (D p q) (Z p q) false).pathProducts with ¬ q ∣ d,
        (μ d : ℝ) * Smooth7.rowMass A X (d*p*q)) ≤ smoothSurvivor A X := by
  rw [smoothSurvivor_eq]
  let H (n p : ℕ) : Prop := (p:ℤ) ∣ A + n
  let W (n : ℕ) : ℝ := Smooth7.rw ((n:ℝ)/X)
  apply le_trans (le_of_eq _) (weighted_le (root_safe _) rfl g (Icc 1 X) W (fun _ _ => Smooth7.rw_nonneg _) H)
  congr 1
  · apply sum_congr rfl; intro l hl
    have h := mem_paths.mp (untouched_subset _ _ _ hl)
    rw [← row_eq_rowMass A X h.nodup h.prime]
  · apply sum_congr rfl; intro p hp
    apply sum_congr rfl; intro q hq
    have hpr := (mem_kids.mp (g.passed.edges hp hq).2).2.1
    rw [← sum_tails_product (D p q) hpr (fun d => Smooth7.rowMass A X (d*p*q))]
    apply sum_congr rfl; intro l hl
    obtain ⟨hn,hpr'⟩ := g.new_nodup_prime hp hq hl
    have he := row_eq_rowMass A X hn hpr'
    have hm : (p :: q :: l).prod = l.prod * p * q := by simp [mul_left_comm, mul_comm]
    rw [hm] at he
    rw [← he]

/-- Exact natural-root main split in the same old state used by PairGain2. -/
theorem root_main_split {X : ℕ} {P Q : Finset ℕ} (h : PassedPairs (root X) P Q) :
    Budget18.main (root X) =
      (∑ l ∈ untouched (root X) P Q, (-1 : ℝ)^l.length / l.prod) +
      ∑ p ∈ P, ∑ q ∈ Q, (1 / ((p : ℝ)*q)) * Budget18.main ⟨(X:ℝ)/((p:ℝ)*q),q,false⟩ := by
  simpa only [root, old_eq] using split_main h

end PairTree1
