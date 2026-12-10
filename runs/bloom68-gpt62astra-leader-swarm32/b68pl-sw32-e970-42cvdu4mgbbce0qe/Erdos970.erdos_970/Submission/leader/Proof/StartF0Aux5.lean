import Submission.Proof.Affine5

/-!
# Transfer of conditional phase averages to actual starts

The modulus is the product of the primes in two disjoint finsets. On one
complete wheel CRT gives *all* pairs of phase vectors exactly once, even
after an arbitrary permutation of the labels at each prime. On a longer
interval each wheel residue has multiplicity at most twice its uniform share.

`transfer_fin` and `transfer_Ico` require a conditional mean bound for every
low phase. The labels may depend on an external parameter (e.g. a row step);
they need only be fixed for the sum over starts. Neither finset must be nonempty.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.StartF0Aux5

open Finset
open Affine5 (avg)

noncomputable section

/-- Phase vectors on `P`; an empty prime set has one phase vector. -/
abbrev U (P : Finset ℕ) := (p : P) → ZMod p.val

/-- Relabelings need not preserve the ring operations, nor fix zero. -/
abbrev Labels (P : Finset ℕ) := (p : P) → Equiv.Perm (ZMod p.val)

/-- A unit slope and an arbitrary intercept give an admissible label permutation. -/
def affinePerm {q : ℕ} (a : (ZMod q)ˣ) (b : ZMod q) : Equiv.Perm (ZMod q) :=
  a.mulLeft.trans (Equiv.addRight b)

@[simp] lemma affinePerm_apply {q : ℕ} (a : (ZMod q)ˣ) (b z : ZMod q) :
    affinePerm a b z = (a : ZMod q) * z + b := rfl

/-- The actual labeled phase of a natural start. -/
abbrev phase {P : Finset ℕ} (σ : Labels P) (j : ℕ) : U P := fun p => σ p (j : ZMod p.val)

/-- One joint period. -/
abbrev wheel (P Q : Finset ℕ) : ℕ := ∏ p ∈ P ∪ Q, p

variable {P Q : Finset ℕ}

/-- Use `let : ∀ p : P, NeZero p.val := neZero_of_primes hP` before taking averages over `U P`. -/
lemma neZero_of_primes (hP : ∀ p ∈ P, Nat.Prime p) : ∀ p : P, NeZero p.val :=
  fun p => ⟨(hP p.val p.property).ne_zero⟩

lemma wheel_pos (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) :
    0 < wheel P Q := prod_pos fun p hp => (mem_union.mp hp).elim
      (fun h => (hP p h).pos) (fun h => (hQ p h).pos)

private def singleCRT (hP : ∀ p ∈ P, Nat.Prime p) : ZMod (∏ p ∈ P, p) ≃+* U P :=
  (ZMod.ringEquivCongr (prod_coe_sort P id).symm).trans <|
    ZMod.prodEquivPi (fun p : P => p.val) fun i j hij =>
      (Nat.coprime_primes (hP i i.property) (hP j j.property)).mpr (Subtype.val_injective.ne hij)

variable (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q) (hPQ : Disjoint P Q)
variable (σ : Labels P) (τ : Labels Q)

private def jointCRT : ZMod (wheel P Q) ≃+* U P × U Q :=
  have hc : (∏ p ∈ P, p).Coprime (∏ q ∈ Q, q) :=
    Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hP p hp) (hQ q hq)).mpr (disjoint_iff_ne.mp hPQ p hp q hq)
  ((ZMod.ringEquivCongr (prod_union (f := id) hPQ)).trans (ZMod.chineseRemainder hc)).trans
    ((singleCRT hP).prodCongr (singleCRT hQ))

/-- The labeled CRT bijection; the joint phases are independent on a complete wheel. -/
def wheelEquiv : ZMod (wheel P Q) ≃ U P × U Q :=
  (jointCRT hP hQ hPQ).toEquiv.trans ((Equiv.piCongrRight σ).prodCongr (Equiv.piCongrRight τ))

@[simp] lemma wheelEquiv_natCast (j : ℕ) :
    wheelEquiv hP hQ hPQ σ τ (j : ZMod (wheel P Q)) = (phase σ j, phase τ j) := by
  exact congrArg ((Equiv.piCongrRight σ).prodCongr (Equiv.piCongrRight τ))
    (map_natCast (jointCRT hP hQ hPQ) j)

private lemma avg_via_pair {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
    (e : A ≃ X × Y) (F : X → Y → ℝ) :
    avg (fun a => F (e a).1 (e a).2) = avg (fun x => avg (F x)) := by
  let g := fun z : X × Y => F z.1 z.2
  calc
    _ = avg g := by
      change avg (fun a => g (e a)) = avg g
      simp only [avg, e.sum_comp g, Fintype.card_congr e]
    _ = _ := by simp [avg, g, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div]; ring

/-- The natural representatives `0, ..., d-1`, as a bijection into `ZMod d`. -/
private def reps (d : ℕ) [NeZero d] : Fin d ≃ ZMod d where
  toFun j := (j.val : ZMod d)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv j := Fin.ext <| (ZMod.val_natCast d j.val).trans (Nat.mod_eq_of_lt j.isLt)
  right_inv := ZMod.natCast_zmod_val

/-- Every residue has at most twice its uniform multiplicity on `[m, m + L)`.
The assumption `W ≤ L` absorbs the possible extra occurrence at an endpoint. -/
lemma multiplicity_le {W L : ℕ} [NeZero W] (m : ℕ) (hWL : W ≤ L) (r : ZMod W) :
    (((Ico m (m + L)).filter fun j : ℕ => (j : ZMod W) = r).card : ℝ) ≤ 2 * ((L : ℝ) / W) := by
  have he (j : ℕ) : (j : ZMod W) = r ↔ j ≡ r.val [MOD W] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have hc : ((Ico m (m + L)).filter fun j : ℕ => (j : ZMod W) = r).card =
      Affine5.count m L W r.val := by
    simp only [he, Affine5.count, ← Nat.cast_add, ← Nat.Ico_filter_modEq_cast, card_map]
  have h₁ := (abs_le.mp (Affine5.count_close m L (NeZero.pos W) r.val)).2
  have h₂ : (1 : ℝ) ≤ L / (W : ℝ) := (one_le_div (by exact_mod_cast NeZero.pos W)).mpr
    (by exact_mod_cast hWL)
  rw [hc]
  linarith only [h₁, h₂]

/-- Transfer a nonnegative weight on `ZMod W` to a natural interval at least a wheel long. -/
lemma zmod_avg_Ico_le {W L : ℕ} [NeZero W] (m : ℕ) (hWL : W ≤ L)
    (g : ZMod W → ℝ) (hg : ∀ z, 0 ≤ g z) :
    (∑ j ∈ Ico m (m + L), g (j : ZMod W)) / L ≤ 2 * avg g := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast (NeZero.pos W).trans_le hWL
  apply (div_le_iff₀ hL).mpr
  calc
    _ = ∑ z : ZMod W, (((Ico m (m + L)).filter fun j : ℕ => (j : ZMod W) = z).card : ℝ) * g z := by
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_fiberwise' (Ico m (m + L)) (fun j : ℕ => (j : ZMod W)) g).symm
    _ ≤ ∑ z : ZMod W, (2 * ((L : ℝ) / W)) * g z := sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_right (multiplicity_le m hWL z) (hg z)
    _ = _ := by rw [← mul_sum, avg, ZMod.card]; ring

private lemma avg_le_of_forall {X : Type*} [Fintype X] [Nonempty X] {f : X → ℝ} {α : ℝ}
    (h : ∀ x, f x ≤ α) : avg f ≤ α := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := X)))).mpr
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm α] using
    (sum_le_sum (s := (univ : Finset X)) fun x _ => h x)

variable [hPn : ∀ p : P, NeZero p.val] [∀ q : Q, NeZero q.val]
include hP hQ hPQ hPn

/-- Exact product-space average over one wheel, for signed observables as well. -/
theorem wheel_avg (F : U P → U Q → ℝ) :
    (∑ j : Fin (wheel P Q), F (phase σ j.val) (phase τ j.val)) / (wheel P Q : ℝ) =
      avg (fun x => avg (F x)) := by
  let : NeZero (wheel P Q) := ⟨(wheel_pos hP hQ).ne'⟩
  let e := (reps (wheel P Q)).trans (wheelEquiv hP hQ hPQ σ τ)
  have he (j : Fin (wheel P Q)) : e j = (phase σ j.val, phase τ j.val) :=
    wheelEquiv_natCast hP hQ hPQ σ τ j.val
  simpa only [he, avg, Fintype.card_fin] using avg_via_pair e F

/-- Conditional-to-true transfer on `[m, m + L)`. Only the high phases are
averaged in the hypothesis; the bound must hold for every low phase. -/
theorem transfer_Ico (m : ℕ) {L : ℕ} (hL : wheel P Q ≤ L)
    (F : U P → U Q → ℝ) (hF : ∀ x y, 0 ≤ F x y) {α : ℝ} (hα : ∀ x, avg (F x) ≤ α) :
    (∑ j ∈ Ico m (m + L), F (phase σ j) (phase τ j)) / L ≤ 2 * α := by
  let : NeZero (wheel P Q) := ⟨(wheel_pos hP hQ).ne'⟩
  let e := wheelEquiv hP hQ hPQ σ τ
  let g := fun z : ZMod (wheel P Q) => F (e z).1 (e z).2
  have hg (j : ℕ) : g (j : ZMod (wheel P Q)) = F (phase σ j) (phase τ j) := by
    simp only [g, e, wheelEquiv_natCast]
  calc
    _ = (∑ j ∈ Ico m (m + L), g (j : ZMod (wheel P Q))) / L := by simp only [hg]
    _ ≤ 2 * avg g := zmod_avg_Ico_le m hL g fun z => hF (e z).1 (e z).2
    _ ≤ 2 * α := by
      rw [show avg g = avg (fun x => avg (F x)) from avg_via_pair e F]
      exact mul_le_mul_of_nonneg_left (avg_le_of_forall hα) (by norm_num)

/-- Initial-interval version with a `Finset.range` sum. -/
theorem transfer_range {L : ℕ} (hL : wheel P Q ≤ L)
    (F : U P → U Q → ℝ) (hF : ∀ x y, 0 ≤ F x y) {α : ℝ} (hα : ∀ x, avg (F x) ≤ α) :
    (∑ j ∈ range L, F (phase σ j) (phase τ j)) / L ≤ 2 * α := by
  simpa only [zero_add, Nat.Ico_zero_eq_range] using transfer_Ico hP hQ hPQ σ τ 0 hL F hF hα

/-- Initial-interval version with starts indexed by `Fin L`. -/
theorem transfer_fin {L : ℕ} (hL : wheel P Q ≤ L)
    (F : U P → U Q → ℝ) (hF : ∀ x y, 0 ≤ F x y) {α : ℝ} (hα : ∀ x, avg (F x) ≤ α) :
    (∑ j : Fin L, F (phase σ j.val) (phase τ j.val)) / L ≤ 2 * α := by
  rw [Fin.sum_univ_eq_sum_range (fun j => F (phase σ j) (phase τ j))]
  exact transfer_range hP hQ hPQ σ τ hL F hF hα

end
end Erdos970.StartF0Aux5
