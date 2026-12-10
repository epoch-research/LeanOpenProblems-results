import Submission.E713.RowCoverage

/-! Propagating the decoded product at one anchor column to a fresh input.
Sampling a fresh row only happens *after* decoding, so each comparison below is
with a fixed bounded test when a column sampling estimate is applied. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin.RowRounding
noncomputable section

variable {R X : Type*}

/-- Pointwise commutation error. -/
def swapErr (p : R → Equiv.Perm X) (a b : R) (x : X) : ℝ :=
  disc (p a (p b x)) (p b (p a x))

theorem swapErr_symm (p : R → Equiv.Perm X) (a b : R) (x : X) :
    swapErr p a b x = swapErr p b a x := disc_symm _ _

/-- Row decoded from reading the product at anchor `x`. -/
def key [Nonempty R] (p : R → Equiv.Perm X) (x : X) (r s : R) : R :=
  decode (col p x) ((p r * p s) x)

def failed [Nonempty R] (p : R → Equiv.Perm X) (x : X) (r s : R) : ℝ :=
  disc ((p r * p s) x) (p (key p x r s) x)

private theorem chain {T : Type*} (a b c d e : T) :
    disc a e ≤ disc a b + disc b c + disc c d + disc d e := by
  linarith only [disc_tri a b e, disc_tri b c e, disc_tri c d e]

/-- Transport the value at the anchor along `p u`. The four terms commute the two
factors past `p u`, replace the anchor value by its decoded entry, and commute back. -/
theorem propagated [Nonempty R] (p : R → Equiv.Perm X) (x : X) (r s u : R) :
    disc ((p r * p s) (p u x)) (p (key p x r s) (p u x)) ≤
      swapErr p u s x + swapErr p r u (p s x) + failed p x r s + swapErr p u (key p x r s) x := by
  rw [swapErr_symm p u s]
  simpa only [swapErr, failed, Equiv.Perm.mul_apply, disc_perm] using
    chain (p r (p s (p u x))) (p r (p u (p s x))) (p u (p r (p s x)))
      (p u (p (key p x r s) x)) (p (key p x r s) (p u x))

variable [Fintype R] [Fintype X] [Nonempty R] [Nonempty X]

/-- A test on the output of the two-factor product at an anchor. Only the inner
factor is sampled: the outer permutation preserves a uniform input. -/
theorem product_sample (p : R → Equiv.Perm X) (hs : sz X ≤ 2 * sz R) (x : X) (r : R)
    (F : X → ℝ) (hn : ∀ y, 0 ≤ F y) (ho : ∀ y, F y ≤ 1) :
    av (fun s => F ((p r * p s) x)) ≤ 2 * av F + extra (col p x) := by
  have h := sample_upper (col p x) (fun y => F (p r y)) (fun y => hn _) (fun y => ho _) hs
  rwa [av_perm] at h

theorem fail_bound (p : R → Equiv.Perm X) (hs : sz X ≤ 2 * sz R) (x : X) (r : R) :
    av (failed p x r) ≤ 2 * missing (col p x) + extra (col p x) := by
  have h := product_sample p hs x r (fun y => disc y (col p x (decode (col p x) y)))
    (fun _ => disc_nn _ _) (fun _ => disc_le _ _)
  rwa [decode_fail] at h

theorem key_bound (p : R → Equiv.Perm X) (hs : sz X ≤ 2 * sz R) (ht : sz R ≤ 2 * sz X)
    (x : X) (r : R) (F : R → ℝ) (hn : ∀ a, 0 ≤ F a) (ho : ∀ a, F a ≤ 1) :
    av (fun s => F (key p x r s)) ≤ 4 * av F + 2 * missing (col p x) + extra (col p x) := by
  have h := product_sample p hs x r (fun y => F (decode (col p x) y))
    (fun _ => hn _) (fun _ => ho _)
  change av (fun s => F (key p x r s)) ≤ _ at h
  linarith only [h, decode_upper (col p x) F hn ho ht]

/-- Fixed nearest row to the product, independent of any anchor. -/
def nearIndex (p : R → Equiv.Perm X) (r s : R) : R :=
  Classical.choose (exists_minimizer (fun k => dh (p r * p s) (p k)))

def cost (p : R → Equiv.Perm X) (r s : R) : ℝ := dh (p r * p s) (p (nearIndex p r s))

omit [Nonempty X] in
theorem cost_le (p : R → Equiv.Perm X) (r s k : R) : cost p r s ≤ dh (p r * p s) (p k) :=
  Classical.choose_spec (exists_minimizer (fun k => dh (p r * p s) (p k))) k

/-- Conditional on the anchor and the two factors, one may test at a fresh row
applied to the anchor, at the cost of the missing outputs in that column. -/
theorem cost_test (p : R → Equiv.Perm X) (ht : sz R ≤ 2 * sz X) (x : X) (r s : R) :
    cost p r s ≤ 2 * av (fun u => swapErr p u s x + swapErr p r u (p s x) + failed p x r s +
      swapErr p u (key p x r s) x) + missing (col p x) := by
  let F (y : X) := disc ((p r * p s) y) (p (key p x r s) y)
  have h : dh (p r * p s) (p (key p x r s)) = av F := dh_av _ _
  have hlo := sample_lower (col p x) F (fun _ => disc_nn _ _) (fun _ => disc_le _ _) ht
  have hpoint := av_mono (propagated p x r s)
  calc
    cost p r s ≤ dh (p r * p s) (p (key p x r s)) := cost_le ..
    _ = av F := h
    _ ≤ 2 * av (fun u => F (p u x)) + missing (col p x) := hlo
    _ ≤ _ := by gcongr

/-- Mean commutation failure for a fixed anchor. -/
def commAt (p : R → Equiv.Perm X) (x : X) : ℝ := av (fun a => av (fun b => swapErr p a b x))

/-- Mean commutation failure with all three inputs independent. -/
def commMean (p : R → Equiv.Perm X) : ℝ := av (fun a => av (fun b => av (swapErr p a b)))

omit [Nonempty X] [Nonempty R] in
theorem commAt_mean (p : R → Equiv.Perm X) : av (commAt p) = commMean p := by
  unfold commAt commMean
  rw [av_swap (fun (x : X) (a : R) => av (fun b => swapErr p a b x))]
  exact av_congr fun a => av_swap (fun x b => swapErr p a b x)

/-- Bound the averaged nearest-product cost in terms of global and local defects.
The estimate is valid at each anchor separately, even a poorly covered one. -/
theorem anchored_cost (p : R → Equiv.Perm X) (hs : sz X ≤ 2 * sz R) (ht : sz R ≤ 2 * sz X)
    (x : X) : av (fun r => av (cost p r)) ≤
      10 * commAt p x + 4 * commMean p + 9 * missing (col p x) + 6 * extra (col p x) := by
  let T (r s u : R) := swapErr p u s x + swapErr p r u (p s x) + failed p x r s +
    swapErr p u (key p x r s) x
  let M := missing (col p x)
  let E := extra (col p x)
  have hc (r s : R) : cost p r s ≤ 2 * av (T r s) + M := cost_test p ht x r s
  have htest : av (fun r => av (cost p r)) ≤ 2 * av (fun r => av (fun u => av (fun s => T r s u))) + M := by
    have h := av_mono (fun r => av_mono (hc r))
    simp only [av_add, av_smul, av_const] at h
    exact h.trans_eq (by rw [show av (fun r => av (fun s => av (T r s))) =
      av (fun r => av (fun u => av (fun s => T r s u))) from av_congr (fun r => av_swap (T r))])
  have hrow (r u : R) : av (fun s => T r s u) ≤
      av (fun s => swapErr p u s x) + (2 * av (swapErr p r u) + E) + (2 * M + E) +
      (4 * av (fun k => swapErr p u k x) + 2 * M + E) := by
    unfold T
    simp only [av_add]
    apply add_le_add (add_le_add (add_le_add le_rfl ?_) (fail_bound p hs x r))
    · exact key_bound p hs ht x r (fun k => swapErr p u k x) (fun _ => disc_nn _ _) (fun _ => disc_le _ _)
    · exact sample_upper (col p x) (swapErr p r u) (fun _ => disc_nn _ _) (fun _ => disc_le _ _) hs
  have hall := av_mono (fun r => av_mono (hrow r))
  simp only [av_add, av_const, av_smul] at hall
  change _ ≤ 10 * commAt p x + 4 * commMean p + 9 * M + 6 * E
  unfold commAt commMean
  linarith only [htest, hall]

/-- Independent uniform rows have small mean distance from their product to a row. -/
theorem closure (p : R → Equiv.Perm X) (hs : sz X ≤ 2 * sz R) (ht : sz R ≤ 2 * sz X) :
    av (fun r => av (cost p r)) ≤ 14 * commMean p + 9 * av (fun x => missing (col p x)) +
      6 * av (fun x => extra (col p x)) := by
  have h := av_mono (anchored_cost p hs ht)
  simp only [av_const, av_add, av_smul, commAt_mean] at h
  linarith only [h]

end
end E713.Latin.RowRounding
