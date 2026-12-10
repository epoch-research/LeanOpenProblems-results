import FormalConjecturesUtil

/-!
# Counting disjoint arithmetic progressions in a time interval

In each full block of `L * u` times, the `u` residue classes give a partition
into `L`-term progressions. A lower bound on each progression therefore counts
all full blocks, with only `len % (L * u)` times left over.
-/

namespace LogCut

private theorem sum_fin_product {M : Type*} [AddCommMonoid M] (w : ℕ → M) (n m : ℕ) :
    (∑ i : Fin n, ∑ j : Fin m, w (i.val * m + j.val)) = ∑ t : Fin (n * m), w t.val := by
  simpa [Fintype.sum_prod_type, finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using
    (finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).sum_comp (fun t => w t.val)

/-- Exact weighted partition of `q` full blocks, by block `i`, residue `r`, and
progression position `j`. This identity needs no positivity or order assumptions. -/
theorem sum_block_residues {M : Type*} [AddCommMonoid M] (w : ℕ → M) (lo q L u : ℕ) :
    (∑ i : Fin q, ∑ r : Fin u, ∑ j : Fin L,
      w (lo + i.val * (L * u) + r.val + j.val * u)) =
      ∑ t : Fin (q * (L * u)), w (lo + t.val) := by
  calc
    _ = ∑ i : Fin q, ∑ t : Fin (L * u), w (lo + i.val * (L * u) + t.val) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        sum_fin_product (fun t => w (lo + i.val * (L * u) + t)) L u
    _ = _ := by
      simpa only [Nat.add_assoc] using sum_fin_product (fun t => w (lo + t)) q (L * u)

private theorem sum_interval_le (w : ℕ → ℕ) {lo n k : ℕ} (h : lo + n ≤ k) :
    (∑ t : Fin n, w (lo + t.val)) ≤ ∑ t : Fin k, w t.val := calc
  _ = ∑ t ∈ Finset.range n, w (lo + t) := Fin.sum_univ_eq_sum_range (fun t => w (lo + t)) n
  _ ≤ ∑ t ∈ Finset.range (lo + n), w t := by rw [Finset.sum_range_add]; omega
  _ ≤ ∑ t ∈ Finset.range k, w t := Finset.sum_le_sum_of_subset (Finset.range_mono h)
  _ = _ := (Fin.sum_univ_eq_sum_range w k).symm

/-- If every stride-`u` progression of length `L` in `[lo, lo+len)` has total
weight at least `L`, the weight on `[0,k)` covers all but at most the exact
suffix length `len % (L * u)`. -/
theorem block_weight_bound_mod (w : ℕ → ℕ) {k lo len L u : ℕ} (hfit : lo + len ≤ k)
    (hL : 0 < L) (hAP : ∀ b : ℕ, lo ≤ b → b + (L - 1) * u < lo + len →
      L ≤ ∑ j : Fin L, w (b + j.val * u)) :
    len ≤ (∑ t : Fin k, w t.val) + len % (L * u) := by
  let q := len / (L * u)
  have hq : q * (L * u) ≤ len := Nat.div_mul_le_self _ _
  have hspan : (L - 1) * u + u = L * u := by
    rw [← Nat.succ_mul, show (L - 1).succ = L by omega]
  have hlocal (i : Fin q) (r : Fin u) :
      L ≤ ∑ j : Fin L, w (lo + i.val * (L * u) + r.val + j.val * u) := by
    apply hAP _ (by omega)
    have hi : (i.val + 1) * (L * u) ≤ q * (L * u) := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at hi
    have hr := r.isLt
    omega
  have hbound : q * (L * u) ≤ ∑ t : Fin k, w t.val := calc
    _ = ∑ _i : Fin q, ∑ _r : Fin u, L := by simp [Nat.mul_comm L u]
    _ ≤ ∑ i : Fin q, ∑ r : Fin u, ∑ j : Fin L, w (lo + i.val * (L * u) + r.val + j.val * u) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => hlocal i r
    _ = ∑ t : Fin (q * (L * u)), w (lo + t.val) := sum_block_residues w lo q L u
    _ ≤ _ := sum_interval_le w ((Nat.add_le_add_left hq lo).trans hfit)
  calc
    len = q * (L * u) + len % (L * u) := (Nat.div_add_mod' len (L * u)).symm
    _ ≤ _ := Nat.add_le_add_right hbound _

/-- Quarter-balance for each color, with loss only from the actual remainder. -/
theorem block_balance_mod (f : ℕ → Bool) {k lo len L u : ℕ} (hfit : lo + len ≤ k)
    (hL : 0 < L) (hAP : ∀ b : ℕ, lo ≤ b → b + (L - 1) * u < lo + len → ∀ c : Bool,
      L ≤ 4 * (Finset.univ.filter (fun j : Fin L => f (b + j.val * u) = c)).card) (c : Bool) :
    len ≤ 4 * (Finset.univ.filter (fun t : Fin k => f t.val = c)).card + len % (L * u) := by
  let w (n : ℕ) : ℕ := if f n = c then 1 else 0
  have h := block_weight_bound_mod (fun n => 4 * w n) hfit hL (u := u) (fun b hb he => by
    simpa only [← Finset.mul_sum, w, Finset.sum_boole, Nat.cast_id] using hAP b hb he c)
  simpa only [← Finset.mul_sum, w, Finset.sum_boole, Nat.cast_id] using h

/-- Balance on each length-`L`, stride-`u` progression inside `[lo,lo+len)`
forces balance among the times in `[0,k)`, up to one truncated block. -/
theorem block_balance (f : ℕ → Bool) {k lo len L u : ℕ} (hfit : lo + len ≤ k)
    (hL : 0 < L) (hu : 0 < u)
    (hAP : ∀ b : ℕ, lo ≤ b → b + (L - 1) * u < lo + len → ∀ c : Bool,
      L ≤ 4 * (Finset.univ.filter (fun j : Fin L => f (b + j.val * u) = c)).card) (c : Bool) :
    len ≤ 4 * (Finset.univ.filter (fun t : Fin k => f t.val = c)).card + L * u :=
  (block_balance_mod f hfit hL hAP c).trans
    (Nat.add_le_add_left (Nat.mod_lt len (Nat.mul_pos hL hu)).le _)

end LogCut
