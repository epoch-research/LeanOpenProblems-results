import Mathlib
import Submission.PrimeSigns

/-! # One finite offset grid for an entire physical-width cohort

Identifiers are *ordered physical edges*, not permutations, epoch numbers, or just x-slots.
One private prime on an old edge absent on the new cycle witnesses inequality of the integer
products. A single size cutoff transfers every bounded-length witness to the same `ZMod p`.
-/

set_option autoImplicit false
namespace E66SlopeIDs
open Finset

/-- Permanent sign-row code. Within a width exactly the same ordered pair has the same code.
The low bit distinguishes two simultaneous consecutive binary width generations. -/
def rowCode (g x y : ℕ) : ℕ := 2 * Nat.pair x y + g % 2

theorem rowCode_eq_iff {g x y h u v : ℕ} : rowCode g x y = rowCode h u v ↔
    g % 2 = h % 2 ∧ x = u ∧ y = v := by
  constructor
  · intro he
    unfold rowCode at he
    have hp : Nat.pair x y = Nat.pair u v := by omega
    have hxy := congrArg Nat.unpair hp
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hxy
    exact ⟨by omega, hxy⟩
  · rintro ⟨h₁, rfl, rfl⟩; simp [rowCode, h₁]

theorem rowCode_lt {g x y Q : ℕ} (hx : x < Q) (hy : y < Q) : rowCode g x y < 2 * Q^2 := by
  have h := (Nat.pair_lt_max_add_one_sq x y).trans_le
    (Nat.pow_le_pow_left (show max x y + 1 ≤ Q by omega) 2)
  unfold rowCode; omega

/-- `Q` is the maximal tag pitch during the lifetime, even for lookups at smaller stages. -/
def grid (B Q : ℕ) {R : ℕ} (i : Fin R × Fin Q) : ℕ := (B + Q*i.1.val) + i.2.val

/-- One private grid, and a *single* reduced AP class realizing every entry at once.
The grid and common AP modulus are chosen before the signs. -/
theorem exists_grid (R Q Bmin : ℕ) : ∃ B ≥ Bmin, ∃ ℓ : Fin R × Fin Q → ℕ,
    PrimeSigns.PrivatePrimes (grid B Q) ℓ ∧ ∃ M > 0, 8 ∣ M ∧
    ∀ σ : Fin R × Fin Q → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) →
      ∃ u, PrimeSigns.SignClass (grid B Q) σ M u := by
  obtain ⟨B,hB,L,_,_,hL⟩ := PrimeSigns.exists_private_slopes (R*Q) Bmin
  let e : Fin R × Fin Q ≃ Fin (R*Q) := finProdFinEquiv
  have he (i : Fin R × Fin Q) : grid B Q i = B + (e i).val := by
    change B + Q * i.1.val + i.2.val = B + (i.2.val + Q * i.1.val); omega
  have hp : PrimeSigns.PrivatePrimes (grid B Q) (L ∘ e) := by
    refine ⟨fun i ↦ hL.prime _, fun i ↦ hL.ne_two _, fun i ↦ ?_, fun hij ↦ ?_⟩
    · rw [he]; exact hL.valuation _
    · rw [he]; exact hL.exclusive (e.injective.ne hij)
  let P := PrimeSigns.oddPrimeDivisors (grid B Q (R:=R))
  have hpos : 0 < ∏ p ∈ P, p := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p h ↦
    (PrimeSigns.prime_of_mem_oddPrimeDivisors h).1.ne_zero)
  exact ⟨B,hB,L ∘ e,hp,PrimeSigns.modulus P,Nat.mul_pos (by decide) hpos,
    dvd_mul_right 8 _, fun σ hσ ↦ (hp.exists_sign_class σ hσ).imp fun _ hu ↦ hu.1⟩

/-- One unmatched integer-slope ID is sufficient. Tags can be completely arbitrary. -/
theorem prod_ne_of_private {D I : Type*} [Fintype I] {a ℓ : D → ℕ}
    (h : PrimeSigns.PrivatePrimes a ℓ) (l r : I → D) (i : I) (hi : ∀ j, l i ≠ r j) :
    (∏ j, a (r j)) ≠ ∏ j, a (l j) := by
  intro he
  have hd := (h.dvd (l i)).trans (dvd_prod_of_mem (fun j ↦ a (l j)) (mem_univ i))
  rw [← he] at hd
  obtain ⟨j,_,hj⟩ := ((h.prime (l i)).prime.dvd_finsetProd_iff _).mp hd
  exact h.exclusive (hi j) hj

/-- Small positive natural slopes have no opposite modulo `p` (not even themselves). -/
theorem cast_add_ne_zero {p a b : ℕ} (hpos : 0 < a+b) (hlt : a+b < p) :
    (a : ZMod p) + (b : ZMod p) ≠ 0 := by
  rw [← Nat.cast_add]; exact fun e ↦ Nat.not_dvd_of_pos_of_lt hpos hlt ((ZMod.natCast_eq_zero_iff _ _).mp e)

/-- This is exactly the hypothesis `hdet` of `E66Cycle.ncard_cycle`. The single bound on `p`
works for every pair of ID maps and every cycle of at most `K` edges on either side. -/
theorem cycle_det {D I : Type*} [Fintype I] {a ℓ : D → ℕ}
    (h : PrimeSigns.PrivatePrimes a ℓ) (l r : I → D) (i : I) (hi : ∀ j, l i ≠ r j)
    {H K p : ℕ} (hH : 1 ≤ H) (ha : ∀ t, a t ≤ H) (hk : Fintype.card I ≤ K)
    (hp : 2 * H^K < p) :
    (∏ j, (a (r j) : ZMod p)) ≠ (-1 : ZMod p)^Fintype.card I * ∏ j, (a (l j) : ZMod p) := by
  classical
  let P (z : I → D) := ∏ j, a (z j)
  have hle z : P z ≤ H^K := by
    refine (prod_le_pow_card univ (fun j ↦ a (z j)) H (fun _ _ ↦ ha _)).trans ?_
    simpa using Nat.pow_le_pow_right (by omega : 0 < H) hk
  have hz z : 0 < P z := prod_pos (fun j _ ↦ Nat.pos_of_ne_zero (h.ne_zero (z j)))
  have hcast (z : I → D) : (P z : ZMod p) = ∏ j, (a (z j) : ZMod p) := Nat.cast_prod ..
  rw [← hcast, ← hcast]
  rcases neg_one_pow_eq_or (ZMod p) (Fintype.card I) with he|he <;> rw [he]
  · rw [one_mul]; intro e
    exact prod_ne_of_private h l r i hi (((ZMod.natCast_eq_natCast_iff _ _ _).mp e).eq_of_lt_of_lt
      (by have := hle r; omega) (by have := hle l; omega))
  · rw [neg_one_mul]; intro e
    exact cast_add_ne_zero (Nat.add_pos_left (hz r) _) (by have := hle r; have := hle l; omega)
      (eq_neg_iff_add_eq_zero.mp e : (P r : ZMod p) + (P l : ZMod p) = 0)

/-- If `σ i ≠ i`, then the old physical edge `(x i,y i)` is absent from *all* the new
edges `(x j,y (σ j))`. The ID separation need only hold on the two layouts in question. -/
theorem unmatched_of_move {I X Y D : Type*} {x : I → X} {y : I → Y}
    (hx : Function.Injective x) (hy : Function.Injective y) (σ : Equiv.Perm I)
    (l r : I → D) (hid : ∀ i j, l i = r j → (x i,y i) = (x j,y (σ j)))
    {i : I} (hi : σ i ≠ i) (j : I) : l i ≠ r j := by
  intro he
  obtain ⟨hx',hy'⟩ := Prod.mk.inj (hid i j he)
  obtain rfl := hx hx'
  exact hi (hy hy').symm

/-- Grid tags need not match: equality of grid *indices* entails row equality, thus
physical edge equality provided by `hid`. Covers arbitrary permutations, not just swaps. -/
theorem det_of_move {I X Y : Type*} [Fintype I] {R Q B H K p : ℕ}
    {ℓ : Fin R × Fin Q → ℕ} (h : PrimeSigns.PrivatePrimes (grid B Q) ℓ)
    {x : I → X} {y : I → Y} (hx : Function.Injective x) (hy : Function.Injective y)
    (σ : Equiv.Perm I) (l r : I → Fin R × Fin Q)
    (hid : ∀ i j, (l i).1 = (r j).1 → (x i,y i) = (x j,y (σ j))) {i : I} (hi : σ i ≠ i)
    (hH : 1 ≤ H) (ha : ∀ t, grid B Q (R:=R) t ≤ H) (hk : Fintype.card I ≤ K)
    (hp : 2 * H^K < p) :
    (∏ j, (grid B Q (r j) : ZMod p)) ≠ (-1 : ZMod p)^Fintype.card I *
      ∏ j, (grid B Q (l j) : ZMod p) :=
  cycle_det h l r i (unmatched_of_move hx hy σ l r (fun u v he ↦ hid u v (congrArg Prod.fst he)) hi)
    hH ha hk hp

/-- An anchor width exponent, for `s_n=2^n` and `d_n=2^(level n)`. -/
def widthExp (level : ℕ → ℕ) (n : ℕ) : ℕ := n-level n

/-- A width available in snapshots of round `n` is either its input or its output width.
If there are no consecutive no-merge rounds, the *whole width cohort* (including adjacent
partial rounds and all sorts) is confined to round indices at distance at most two. Merely
bounding individual graph-edge lifetimes would not imply this fact. -/
theorem cohort_span (level : ℕ → ℕ) (hfit : ∀ n, level n ≤ n)
    (hstep : ∀ n, level (n+1) ≤ level n + 1) (hspace : ∀ n, level (n+2) ≤ level n + 1)
    {i j g : ℕ} (hi : widthExp level i = g ∨ widthExp level (i+1) = g)
    (hj : widthExp level j = g ∨ widthExp level (j+1) = g) : j ≤ i+2 := by
  have hm : Monotone (widthExp level) := by
    apply monotone_nat_of_le_succ; intro t
    have := hstep t; dsimp [widthExp]; omega
  have h₁ : g ≤ widthExp level (i+1) := by
    rcases hi with h|h
    · simpa only [← h] using hm (show i ≤ i+1 by omega)
    · exact h.ge
  have h₂ : widthExp level j ≤ g := by
    rcases hj with h|h
    · exact h.le
    · simpa only [← h] using hm (show j ≤ j+1 by omega)
  by_contra! h
  have h₃ := hm (show i+1+2 ≤ j by omega)
  have h₄ := hspace (i+1)
  have h₅ := hfit (i+1)
  dsimp [widthExp] at h₁ h₂ h₃; omega

/-- Future pitches needed before selecting the immutable prime are bounded by the birth tag
precision plus the (bounded) cohort span. -/
theorem advance_le (r : ℕ → ℕ) (hs : ∀ t, r (t+1) ≤ r t + 1) (i L : ℕ) :
    r (i+L) ≤ r i + L := by
  induction L with
  | zero => simp
  | succ n ih => exact (hs (i+n)).trans (by omega)

end E66SlopeIDs
