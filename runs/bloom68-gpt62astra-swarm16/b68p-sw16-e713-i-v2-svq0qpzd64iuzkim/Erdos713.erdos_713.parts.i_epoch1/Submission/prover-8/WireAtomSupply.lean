import Submission.StarMass
import Submission.WireCheapInterface
import Submission.WireNumerics
import Submission.RectToStars

/-! # A certified rectangle supplies a single graph of four-star atoms

`Supply.exists_atom_sublink` keeps both original subtype shores and chooses one
sublink of the eligible arms. Its supported state graph has the certified mass,
state counts and degree splits. `AtomBounds.rawX` and `rawY` bound the exposure
of each label at the **original** degree, before any degree bin is selected.
-/

namespace Erdos713.WireCheap.Supply

open WireNumerics WireRect StarAtom StarBip Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)} {base : ℝ}

/-- Common link cap for matching counts, not the one-sided rank used for a load. -/
noncomputable abbrev rankCap (C : Supply G A B base) : ℕ := max ⌊C.r⌋₊ ⌊C.s⌋₊

/-- The two bounds on `Q` alone rule out orders zero and one. -/
theorem two_le_order (C : Supply G A B base) : 2 ≤ n := by
  have hn : 1 < (n : ℝ) := by
    by_contra! h
    have hpow := Real.rpow_le_one (Nat.cast_nonneg n) h (show (0 : ℝ) ≤ 0.001 by norm_num)
    linarith only [hpow, C.Q16, C.Qhi]
  exact_mod_cast hn

private theorem cut_gt_three (C : Supply G A B base) : 3 < flexCut n := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.le_of_lt C.two_le_order)
  exact Nat.le_floor <| calc
    (4 : ℝ) ≤ 16 := by norm_num
    _ ≤ (n : ℝ)^(0.001 : ℝ) := C.Q16.trans C.Qhi
    _ ≤ (n : ℝ)^(0.02 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

/-- The properties used by the degree-bin and the seven-submatching arguments
hold for the very same `L`. The degree-bin state cap counts the *sum* of shores. -/
structure AtomBounds (C : Supply G A B base) (L : Links (↥A) (↥B)) : Prop where
  sub : L ≤ lowLinks G.Adj A B C.s C.r
  hx : LeftDegreeSplit L (16 * flexCut n) (flexCut n)
  hy : LeftDegreeSplit (transpose L) (16 * flexCut n) (flexCut n)
  wide : Wide L C.rankCap
  caps : Caps L C.rankCap
  mass : C.F.mass C.Q ≤ (Fintype.card (StarBip.F L) : ℝ)
  pos : 0 < Fintype.card (StarBip.F L)
  sizeX : (Fintype.card (Left L) : ℝ) ≤ C.F.U * C.F.dx^4
  sizeY : (Fintype.card (Right L) : ℝ) ≤ C.F.V * C.F.dy^4
  edgeCap : Fintype.card (StarBip.F L) ≤ n^10
  stateCap : Fintype.card (Left L) + Fintype.card (Right L) ≤ n^6

private theorem rev_sub {X Y : Type*} {R : X → Y → Prop} {S : Finset X} {T : Finset Y}
    {r s : ℝ} {L : Links (↥S) (↥T)} (h : L ≤ lowLinks R S T s r) :
    transpose L ≤ lowLinks (tr R) T S r s :=
  rev_sublinks_of_mem h (fun _ _ _ _ he => mem_transpose.mp he)

/-- Fix a left state, count incident atoms exposing a given label at their right endpoint. -/
theorem AtomBounds.rawX {C : Supply G A B base} {L : Links (↥A) (↥B)} (a : C.AtomBounds L)
    (x : Left L) (z : (↥A) ⊕ (↥B)) :
    hitX L x z ≤ max (⌊C.r⌋₊^4)
      (4 * (⌊C.F.dx⌋₊ * (16 * flexCut n)^3 + degX L x / (flexCut n - 3))) :=
  hitX_le L x z (card_leftFiber_le_floor a.sub _) a.hx
    (fun y => (card_leafCenters_le_deg a.sub _ y).trans (Nat.le_floor (C.dx y y.property)))
    (cut_gt_three C)

/-- Fix a right state. The transpose uses the other rank and the other maximum degree. -/
theorem AtomBounds.rawY {C : Supply G A B base} {L : Links (↥A) (↥B)} (a : C.AtomBounds L)
    (y : Right L) (z : (↥A) ⊕ (↥B)) :
    hitY L y z ≤ max (⌊C.s⌋₊^4)
      (4 * (⌊C.F.dy⌋₊ * (16 * flexCut n)^3 + degY L y / (flexCut n - 3))) :=
  hitY_le L y z (card_leftFiber_le_floor (rev_sub a.sub) _) a.hy
    (fun x => (card_leafCenters_le_deg (rev_sub a.sub) _ x).trans (Nat.le_floor (C.dy x x.property)))
    (cut_gt_three C)

private theorem support_size {X Y : Type*} {R : X → Y → Prop} {S : Finset X} {T : Finset Y}
    {s r d : ℝ} {L : Links (↥S) (↥T)} (hL : L ≤ lowLinks R S T s r)
    (hd : ∀ u ∈ S, (deg R T u : ℝ) ≤ d) : (Fintype.card (Left L) : ℝ) ≤ #S * d^4 := by
  have host (x : Left L) : x.val ∈ hostStars R S T 4 := by
    obtain ⟨y, hy⟩ := x.property
    exact (hostStars_of_rel hL (mem_targets.mp hy)).1
  have hi := Fintype.card_le_of_injective
    (fun x : Left L => (⟨x.val, host x⟩ : ↥(hostStars R S T 4)))
    (fun _ _ h => Subtype.ext (congrArg (fun t : ↥(hostStars R S T 4) => t.val) h))
  rw [Fintype.card_coe] at hi
  exact (Nat.cast_le.mpr hi).trans (card_hostStars_le_real R S T 4 hd)

private theorem state_size (A B : Finset (Fin n)) :
    Fintype.card (State (↥A) (↥B) 4) ≤ n^5 := by
  have h (S : Finset (Fin n)) : #S ≤ n := by simpa only [Fintype.card_fin] using S.card_le_univ
  calc
    _ = #A * #B ^ 4 := by simp only [State, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe]
    _ ≤ n * n ^ 4 := Nat.mul_le_mul (h A) (Nat.pow_le_pow_left (h B) 4)
    _ = _ := by ring

private theorem poly_caps (C : Supply G A B base) (L : Links (↥A) (↥B)) :
    Fintype.card (StarBip.F L) ≤ n^10 ∧ Fintype.card (Left L) + Fintype.card (Right L) ≤ n^6 := by
  constructor
  · calc
      Fintype.card (StarBip.F L) ≤ Fintype.card (State (↥A) (↥B) 4 × State (↥B) (↥A) 4) :=
        Fintype.card_subtype_le _
      _ ≤ n^5 * n^5 := by rw [Fintype.card_prod]; exact Nat.mul_le_mul (state_size A B) (state_size B A)
      _ = _ := by ring
  · have hx : Fintype.card (Left L) ≤ n^5 := (Fintype.card_subtype_le _).trans (state_size A B)
    have hy : Fintype.card (Right L) ≤ n^5 := (Fintype.card_subtype_le _).trans (state_size B A)
    calc
      _ ≤ n^5 + n^5 := Nat.add_le_add hx hy
      _ = 2 * n^5 := by ring
      _ ≤ n * n^5 := Nat.mul_le_mul_right _ C.two_le_order
      _ = _ := by ring

/-- Extract an actual subfamily of `lowLinks`, without assuming nonempty shores,
a lower bound on `n`, or auxiliary combinatorial size or load estimates. -/
theorem exists_atom_sublink (C : Supply G A B base) (hbase : 131072 ≤ base) :
    ∃ L : Links (↥A) (↥B), C.AtomBounds L := by
  let R := lowLinks G.Adj A B C.s C.r
  have many : C.F.P ≤ (armMass R : ℝ) := by
    simpa only [R, armMass, Fintype.sum_prod_type, sum_card_lowLinks] using C.many
  obtain ⟨hU, hV, _, _, hP⟩ := C.F.pos
  have hUV := mul_pos hU hV
  have hQ := hbase.trans C.Qge
  have qpos : 0 < C.Q := lt_of_lt_of_le (by norm_num) hQ
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from Nat.le_of_lt C.two_le_order)
  have hD : (C.rankCap : ℝ) ≤ 2*C.r + 2*C.s := by
    rw [rankCap, Nat.cast_max]
    exact max_le ((Nat.floor_le C.r0).trans (by linarith only [C.r0, C.s0]))
      ((Nat.floor_le C.s0).trans (by linarith only [C.r0, C.s0]))
  have havg : (C.rankCap : ℝ) ≤ C.F.link C.Q := calc
    _ ≤ 2*C.r + 2*C.s := hD
    _ ≤ (n : ℝ)^(0.15 : ℝ) * (2*C.r + 2*C.s) :=
      le_mul_of_one_le_left (by linarith only [C.r0, C.s0]) (Real.one_le_rpow hn (by norm_num))
    _ ≤ _ := C.cert.rich_link le_rfl
  have paid : 4096*(C.rankCap : ℝ)*(C.F.U*C.F.V) ≤ C.F.P := calc
    _ = (C.rankCap : ℝ)*(4096*(C.F.U*C.F.V)) := by ring
    _ ≤ (C.rankCap : ℝ)*(C.Q*(C.F.U*C.F.V)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((by norm_num : (4096 : ℝ) ≤ 131072).trans hQ) hUV.le)
      (Nat.cast_nonneg _)
    _ ≤ _ := (le_div_iff₀ (mul_pos qpos hUV)).mp havg
  have hsize : 4096*C.rankCap*Fintype.card (↥A × ↥B) ≤ armMass R := by
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, Nat.cast_ofNat, C.Ueq, C.Veq]
      using paid.trans many
  have hc : Caps R C.rankCap :=
    ⟨fun u v x => (card_leftFiber_le_floor (L := R) le_rfl u v x).trans (le_max_left ..),
     fun u v y => (card_rightFiber_le_floor (L := R) le_rfl u v y).trans (le_max_right ..)⟩
  obtain ⟨L, hL, hx, hy, hw, hcL, count⟩ := exists_atom_supply R (flexCut n) C.rankCap hc hsize
  have count' : (armMass R : ℝ)^4 ≤ 131072*(C.F.U*C.F.V)^3*(Fintype.card (StarBip.F L) : ℝ) := by
    simpa only [Fintype.card_coe, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, C.Ueq, C.Veq]
      using (Nat.cast_le (α := ℝ)).mpr count
  have mass : C.F.mass C.Q ≤ (Fintype.card (StarBip.F L) : ℝ) := by
    apply (div_le_iff₀ (mul_pos qpos (pow_pos hUV 3))).mpr
    calc
      _ ≤ (armMass R : ℝ)^4 := pow_le_pow_left₀ hP.le many 4
      _ ≤ _ := count'
      _ ≤ C.Q*(C.F.U*C.F.V)^3*(Fintype.card (StarBip.F L) : ℝ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hQ (pow_nonneg hUV.le 3)) (Nat.cast_nonneg _)
      _ = _ := mul_comm ..
  have mass_pos : 0 < C.F.mass C.Q := div_pos (pow_pos hP 4) (mul_pos qpos (pow_pos hUV 3))
  obtain ⟨he, hs⟩ := poly_caps C L
  refine ⟨L, hL, hx, hy, hw, hcL, mass, Nat.cast_pos.mp (mass_pos.trans_le mass), ?_, ?_, he, hs⟩
  · rw [C.Ueq]; exact support_size hL C.dx
  · rw [C.Veq]; exact support_size (rev_sub hL) C.dy

end Erdos713.WireCheap.Supply
