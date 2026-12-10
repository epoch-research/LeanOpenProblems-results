import Submission.WireCheapInterface
import Submission.StarWire.BinUse

/-! # Original-degree load estimates from a certified rectangle

The two entry points `SupplyLoads.smallX` and `smallY` take the mass and support
counts for the *original* atom finset, not a selected bin. No graph-specific
meaning is assigned to its endpoints `f` or its label exposure predicate `hit`.
The count of states is `Fintype.card X`, as in `BinUse.SmallLoads`; in a star
application `X` is the type of **supported** states on the relevant shore.
-/

namespace Erdos713.SupplyLoads

open WireCheap WireNumerics BinUse
open scoped Classical

/-- The real average is affordable at any state passing the bin trim test. -/
theorem threshold_average {δ E X D Q : ℝ} (hδ : 0 < δ) (hQ : 4/δ ≤ Q)
    (hX : 0 < X) (hD : 0 ≤ D) (htrim : δ*E ≤ 4*X*D) : E/X ≤ D*Q := by
  apply (div_le_iff₀ hX).2
  apply le_of_mul_le_mul_left _ hδ
  calc
    δ*E ≤ 4*X*D := htrim
    _ ≤ (Q*δ)*X*D := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).1 hQ) hX.le) hD
    _ = δ*(D*Q*X) := by ring

/-- Center contribution plus all four leaf contributions, in the undoubled rank
convention. The flexible denominator uses real subtraction from the actual floor. -/
noncomputable def rawCap (n Δ rank D : ℝ) : ℝ :=
  rank^4 + 4*(Δ*(16*(flexCut n : ℝ))^3 + D/((flexCut n : ℝ)-3))

theorem rawCap_le_loadCap (n Δ D : ℝ) {rank : ℝ} (hr : 0 ≤ rank) :
    rawCap n Δ rank D ≤ loadCap n Δ rank D := by
  unfold rawCap loadCap
  exact add_le_add_left (pow_le_pow_left₀ hr (show rank ≤ 2*rank by linarith) 4) _

/-- Convert the natural center-or-leaf maximum into `rawCap`. Both `Nat.div`
and truncated natural subtraction occur in the counting theorem. -/
theorem le_rawCap_of_nat_max {n Δ rank : ℝ} {N p d D : ℕ} (hcut : 3 ≤ flexCut n)
    (hp : (p : ℝ) ≤ rank) (hd : (d : ℝ) ≤ Δ)
    (h : N ≤ max (p^4) (4*(d*(16*flexCut n)^3 + D/(flexCut n-3)))) :
    (N : ℝ) ≤ rawCap n Δ rank D := by
  have hΔ : 0 ≤ Δ := (Nat.cast_nonneg d).trans hd
  have hden : 0 ≤ (flexCut n : ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast hcut)
  have hdiv : ((D/(flexCut n-3) : ℕ) : ℝ) ≤ (D : ℝ)/((flexCut n : ℝ)-3) := by
    simpa only [Nat.cast_sub hcut, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := D) (n := flexCut n-3))
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  unfold rawCap
  refine h'.trans (max_le ?_ ?_)
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg p) hp 4).trans (le_add_of_nonneg_right (by positivity))
  · apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ rank^4 by positivity))
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
      hdiv) (by norm_num)

variable {M X L : Type*} [DecidableEq X] [Fintype X]

/-- The combinatorial input. In particular neither the atom nor the label type
needs a `Fintype`, and the alphabet need not have decidable equality. -/
abbrev BoundedLoads (E : Finset M) (f : M → X) (hit : M → L → Prop)
    (cap : ℝ → ℝ) : Prop :=
  ∀ x ∈ E.image f, ∀ a, (incoming E f hit x a : ℝ) ≤ cap (degree E f x)

/-- One-shore scalar-to-bin adapter at the full numerical load cap. `mass / size`
is the certified mean floor; `size` upper-bounds the number of possible states.
There are no lower bounds for every original degree. -/
theorem small_of_side {E : Finset M} (f : M → X) (hit : M → L → Prop)
    {n Q mass size Δ rank δ : ℝ} (side : Side n Q (mass/size) Δ rank)
    (hn : 1 < n) (hc : 16 ≤ n^(0.001 : ℝ)) (hQ : 0 < Q) (hΔ : 0 ≤ Δ)
    (hδ : 0 < δ) (hQδ : 4/δ ≤ Q) (hm : 0 ≤ mass) (hE : mass ≤ E.card)
    (hX : (Fintype.card X : ℝ) ≤ size)
    (hcap : BoundedLoads E f hit (loadCap n Δ rank)) :
    SmallLoads E f hit δ (n^(-(0.01 : ℝ))) := by
  intro x hx htrim a
  have card_pos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hmean : mass/size ≤ (E.card : ℝ)/Fintype.card X :=
    (div_le_div_of_nonneg_left hm card_pos hX).trans (div_le_div_of_nonneg_right hE card_pos.le)
  have hret := threshold_average hδ hQδ card_pos (Nat.cast_nonneg (degree E f x)) htrim
  exact (hcap x hx a).trans (side.load_le hn hc hQ hΔ (Nat.cast_nonneg _) (hmean.trans hret))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)} {base δ : ℝ}

private theorem supply_base (C : Supply G A B base) : 1 < (n : ℝ) := by
  by_contra! hn
  have h := Real.rpow_le_one (Nat.cast_nonneg n) hn (show (0 : ℝ) ≤ 0.001 by norm_num)
  linarith only [h, C.Q16, C.Qhi]

/-- The natural cutoff is admissible for the combinatorial flexible-link estimate,
using only the bounds already present in the supply. -/
theorem flexCut_gt_three (C : Supply G A B base) : 3 < flexCut (n : ℝ) := by
  have hn := supply_base C
  have hcut := flex_den hn (C.Q16.trans C.Qhi)
  have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans hn) (0.011 : ℝ)
  exact_mod_cast (show (3 : ℝ) < (flexCut n : ℝ) by linarith only [hcut, hpos])

private theorem supply_mass_nonneg (C : Supply G A B base) : 0 ≤ C.F.mass C.Q := by
  obtain ⟨hU,hV,_,_,hP⟩ := C.F.pos
  have hQ : 0 < C.Q := lt_of_lt_of_le (by norm_num) C.Q16
  unfold Box.mass
  positivity

/-- Left incidence map: use the `dx, r` caps of the supply. To choose the base
in advance, pass `hQδ := hbase.trans C.Qge` for `hbase : 4/δ ≤ base`. -/
theorem smallX (C : Supply G A B base) {E : Finset M} (f : M → X) (hit : M → L → Prop)
    (hδ : 0 < δ) (hQδ : 4/δ ≤ C.Q) (hE : C.F.mass C.Q ≤ E.card)
    (hX : (Fintype.card X : ℝ) ≤ C.F.U*C.F.dx^4)
    (hraw : BoundedLoads E f hit (rawCap n C.F.dx C.r)) :
    SmallLoads E f hit δ ((n : ℝ)^(-(0.01 : ℝ))) :=
  small_of_side f hit C.cert.sideX (supply_base C) (C.Q16.trans C.Qhi)
    (lt_of_lt_of_le (by norm_num) C.Q16) C.F.pos.2.2.1.le hδ hQδ (supply_mass_nonneg C) hE hX
    (fun x hx a => (hraw x hx a).trans (rawCap_le_loadCap _ _ _ C.r0))

/-- Right incidence map: use `dy, s` instead, without any symmetry assumption. -/
theorem smallY (C : Supply G A B base) {E : Finset M} (g : M → X) (hit : M → L → Prop)
    (hδ : 0 < δ) (hQδ : 4/δ ≤ C.Q) (hE : C.F.mass C.Q ≤ E.card)
    (hY : (Fintype.card X : ℝ) ≤ C.F.V*C.F.dy^4)
    (hraw : BoundedLoads E g hit (rawCap n C.F.dy C.s)) :
    SmallLoads E g hit δ ((n : ℝ)^(-(0.01 : ℝ))) :=
  small_of_side g hit C.cert.sideY (supply_base C) (C.Q16.trans C.Qhi)
    (lt_of_lt_of_le (by norm_num) C.Q16) C.F.pos.2.2.2.1.le hδ hQδ (supply_mass_nonneg C) hE hY
    (fun y hy a => (hraw y hy a).trans (rawCap_le_loadCap _ _ _ C.s0))

end Erdos713.SupplyLoads
