import Submission.Potential
import Submission.Eliminate
import Submission.Flow

/-! # One modular block from a branching program

We include the root potential and, for each state, the increase in potential along
its primary edge.  A signed modular relation between these integers is an integral
flow: at each state its two outgoing edge flows differ by the coefficient at that
state.  The large-drift conclusion follows from `flow_large`.
-/

namespace E1
namespace Core
open Finset

variable {H : ℕ} (G : Graph H)

/-- Coordinates of a destination: the reject vertex stands for the negative of the
root; the accept vertex stands for zero. -/
private def dest (t : ℕ) (j : Fin G.n) : ℤ :=
  (if t = j.val then 1 else 0) - (if t = G.n ∧ j.val = 0 then 1 else 0)

private theorem dest_internal (i j : Fin G.n) :
    dest G i j = if i=j then 1 else 0 := by
  have hn : i.val ≠ G.n := Nat.ne_of_lt i.isLt
  simp [dest, hn, Fin.val_inj]

private theorem dest_root (j : Fin G.n) : dest G 0 j = if j.val = 0 then 1 else 0 := by
  simp [dest, Nat.ne_of_lt G.hn, eq_comm]

private theorem dest_dot (S : System G) (t : ℕ) (ht : t ≤ G.n+1) :
    ∑ j : Fin G.n, dest G t j * S.c j = S.c t := by
  by_cases h : t < G.n
  · let i : Fin G.n := ⟨t,h⟩
    change ∑ j : Fin G.n, dest G i j * S.c j = S.c i
    simp [dest_internal, ite_mul]
  by_cases h' : t = G.n
  · subst t
    let o : Fin G.n := ⟨0,G.hn⟩
    have he (j : Fin G.n) : dest G G.n j = if j = o then -1 else 0 := by
      have hj : G.n ≠ j.val := Nat.ne_of_gt j.isLt
      simp only [dest, if_neg hj, true_and, zero_sub]
      by_cases hjo : j = o
      · subst j; simp [o]
      · have hjo' : j.val ≠ 0 := fun h => hjo (Fin.ext h)
        simp [hjo,hjo']
    simp [he,ite_mul, o, S.reject]
  have he : t = G.n+1 := by omega
  subst t
  have hj (j : Fin G.n) : G.n+1 ≠ j.val := by omega
  simp [dest,hj,S.accept]

private def rows (i j : Fin G.n) : ℤ :=
  2 * dest G i j - dest G (i.val+1) j - dest G (G.alt i) j

private theorem rows_dot (S : System G) (i : Fin G.n) :
    (∑ j, rows G i j * S.c j.val) = if i.val = 0 then (S.D : ℤ) else 0 := by
  simpa only [rows, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum,
    dest_dot G S i (by omega), dest_dot G S (i.val+1) (by omega), dest_dot G S (G.alt i) (G.h_alt _ i.isLt).2]
    using S.defect i i.isLt

private theorem rows_diag (i : Fin G.n) (hi : i.val ≠ 0) : rows G i i = 2 := by
  have ha := (G.h_alt i i.isLt).1
  have hn : i.val ≠ G.n := i.isLt.ne
  simp [rows, dest, hi, hn, show G.alt i ≠ i.val by omega]

private theorem rows_tri (i j : Fin G.n) (hj : 0 < j.val) (hji : j.val < i.val) :
    rows G i j = 0 := by
  have ha := (G.h_alt i i.isLt).1
  simp [rows, dest, hj.ne', hji.ne', show i.val+1 ≠ j.val by omega,
    show G.alt i ≠ j.val by omega]

/-- Collect coefficients of the same internal coordinate. -/
private def source (e : ℤ) (d : Fin G.n → ℤ) (j : Fin G.n) : ℤ :=
  e * dest G 0 j + ∑ i : Fin G.n, d i * (dest G (i.val+1) j - dest G i j)

private theorem source_dot (S : System G) (e : ℤ) (d : Fin G.n → ℤ) :
    (∑ j : Fin G.n, source G e d j * S.c j) = e * S.c 0 + ∑ i, d i * (S.c (i.val+1) - S.c i) := by
  simp only [source, add_mul, sum_add_distrib, sum_mul, mul_assoc]
  rw [sum_comm (f := fun j i : Fin G.n => d i * ((dest G (i.val + 1) j - dest G i j) * S.c j))]
  simp only [sub_mul, ← mul_sum, sum_sub_distrib]
  rw [dest_dot G S 0 (by omega)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [dest_dot G S (i.val+1) (by omega),dest_dot G S i (by omega)]

private def sent (f : Fin G.n → ℕ) (w : Fin G.n → ℤ) (t : ℕ) : ℤ :=
  ∑ i : Fin G.n, if f i = t then w i else 0

private theorem sent_add (f : Fin G.n → ℕ) (w w' : Fin G.n → ℤ) (t : ℕ) :
    sent G f (fun i => w i+w' i) t = sent G f w t + sent G f w' t := by
  simp only [sent, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

private theorem sum_dest (j : Fin G.n) (f : Fin G.n → ℕ) (w : Fin G.n → ℤ) :
    (∑ i, w i * dest G (f i) j) =
      sent G f w j - (if j.val = 0 then sent G f w G.n else 0) := by
  by_cases hj : j.val = 0 <;> simp [dest, sent, hj, mul_ite, mul_sub, sum_sub_distrib]

private theorem sum_self (j : Fin G.n) (w : Fin G.n → ℤ) :
    (∑ i, w i * dest G i j) = w j := by simp [dest_internal, mul_ite]

private theorem balance (e : ℤ) (d z : Fin G.n → ℤ)
    (hz : ∀ j, source G e d j = ∑ i, z i * rows G i j) (j : Fin G.n) :
    (z j + d j) + z j =
      (if j.val = 0 then e - (sent G (fun i => i.val+1) (fun i => z i + d i) G.n +
        sent G (fun i => G.alt i) z G.n) else 0) +
      sent G (fun i => i.val+1) (fun i => z i + d i) j.val +
      sent G (fun i => G.alt i) z j.val := by
  have eq := hz j
  simp only [rows, source, mul_sub, Finset.sum_sub_distrib, dest_root,
    show ∀ b c : ℤ, b * (2*c) = 2*(b*c) by intros; ring,
    ← Finset.mul_sum, sum_self] at eq
  rw [sum_dest G j (fun i => i.val+1) d, sum_dest G j (fun i => i.val+1) z,
    sum_dest G j (fun i => G.alt i) z] at eq
  simp only [sent_add]
  split_ifs at * <;> omega

/-- The alias theorem before reindexing the rogue root and the ordinary digits. -/
private theorem alias_raw (S : System G) (e : ℤ) (d : Fin G.n → ℤ) (he : |e| ≤ 1)
    (hd : ∀ i, |d i| ≤ 1) (dv : (S.D : ℤ) ∣ e * S.c 0 + ∑ i, d i * (S.c (i.val+1) - S.c i)) :
    (e=0 ∧ ∀ i, d i = 0) ∨ (H : ℤ) ≤ |∑ i, d i * G.h i| := by
  rw [← source_dot G S e d] at dv
  obtain ⟨z,hz⟩ := eliminate G S (rows G) (rows_dot G S) (rows_diag G) (rows_tri G) (source G e d) dv
  apply flow_large G e he d (fun i => z i+d i) z hd (fun i => by omega)
  exact balance G e d z hz

/-- The `Fin (n+1)` index zero is the additional root generator. -/
noncomputable def innerAux (S : System G) : Inner H where
  m := G.n+1
  D := S.D
  hD := S.pos
  gain := S.gain
  u := Fin.cases (S.c 0) (fun i => S.c (i.val+1)-S.c i)
  h := Fin.cases 0 (fun i => G.h i)
  ub := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (show |S.c 0| ≤ 2 * (S.D : ℤ) from by have := S.size 0 (by omega); omega)
    · change |S.c (j.val+1) - S.c j| ≤ 2*(S.D : ℤ)
      calc
        _ ≤ |S.c (j.val+1)| + |S.c j| := abs_sub _ _
        _ ≤ _ := by have := S.size (j.val+1) (by omega); have := S.size j (by omega); omega
  hb := by
    intro i
    exact Fin.cases (by simp) (fun j => G.small j j.isLt) i
  large_of_dvd := by
    intro δ hδ hd
    rw [Fin.sum_univ_succ] at hd
    have hx := alias_raw G S (δ 0) (fun j => δ j.succ) (hδ 0) (fun j => hδ _) (by simpa using hd)
    rcases hx with ⟨e,d⟩ | b
    · exact Or.inl (fun i => Fin.cases e d i)
    · right; simpa [Fin.sum_univ_succ] using b
end Core

noncomputable def inner_of_graph {H : ℕ} (G : Graph H) : Inner H :=
  Core.innerAux G (system_of_graph G)
end E1
