import Submission.CFSRouteIface
import Submission.CFSHitting
import Submission.Reservoir

/-!
# Short paths through a small reservoir in cut-dense parts

A form of the Conlon–Fox–Sudakov short-path reservoir bound with parameters suitable for a
polynomially cut-dense graph. Vertices in the reservoir can be forbidden explicitly. Edges
supported on it can be deleted subject to a global edge-count bound.
-/

open SimpleGraph Finset Filter
open scoped Classical

namespace Erdos184.CFS

open Erdos184.Reservoir
variable {V : Type*} [Fintype V]

private lemma core_of_hits {G : SimpleGraph V} (m D wc ec : ℕ) (hn : m = Fintype.card V) (hm2 : 2 ≤ m)
    (Dpos : 0 < D) (Dc : CutDense G D) (Dlen : (4*D^2:ℕ) ≤ (m:ℝ)^(2/9:ℝ))
    (hwc : (wc:ℝ) ≤ (m:ℝ)^(65/100:ℝ)) (hec : (ec:ℝ) ≤ (m:ℝ)^(13/10:ℝ))
    (sampl : ∀ fam : Finset (Finset V), fam.card ≤ m^3 →
      (∀ s∈fam, (m:ℝ)^(7/9:ℝ) ≤ s.card) →
      ∃ U : Finset V, (U.card : ℝ) ≤ 4*(m:ℝ)^(8/9:ℝ) ∧
        ∀ s∈fam, 6*(m:ℝ)^(65/100:ℝ) ≤ (s∩U).card) :
    ∃ U : Finset V, (U.card:ℝ) ≤ 4*(m:ℝ)^(8/9:ℝ) ∧ CoreRoute G U wc ec (4*D^2+3) := by
  classical
  obtain ⟨fam, fcard, fsize, good⟩ := core_family G D Dpos Dc (hn ▸ hm2)
  have npos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have nbig : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hprod : (m:ℝ)^(2/9:ℝ)*(m:ℝ)^(7/9:ℝ) = m := by
    rw [← Real.rpow_add npos]
    norm_num
  obtain ⟨U,hU,hUs⟩ := sampl fam (hn.symm ▸ fcard) (by
    intro s hs
    have hle := fsize s hs
    rw [← hn] at hle
    have hle' : (m:ℝ) ≤ ((4*D^2:ℕ):ℝ) * s.card := by exact_mod_cast hle
    have := hle'.trans (mul_le_mul_of_nonneg_right Dlen (Nat.cast_nonneg _))
    nth_rw 1 [← hprod] at this
    exact le_of_mul_le_mul_left this (Real.rpow_pos_of_pos npos _))
  refine ⟨U,hU,?_⟩
  let t := (m:ℝ)^(65/100:ℝ)
  let b := ⌈t⌉₊
  let q := ⌈6*t⌉₊
  have hit (s) (hs : s ∈ fam) : q ≤ (U∩s).card := by
    rw [inter_comm]
    exact Nat.ceil_le.mpr (hUs s hs)
  have ht : 1 ≤ t := Real.one_le_rpow nbig (by norm_num)
  have hbt : t ≤ b := Nat.le_ceil t
  have hb : (b:ℝ) ≤ 2*t := by linarith [Nat.ceil_lt_add_one (a:=t) (by positivity : 0 ≤ t)]
  have hbpos : 0 < b := by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh] at hbt; norm_num at hbt; linarith
  intro x y _ hx hy W F _ hW hF he
  have he : (F.card:ℝ) ≤ (m:ℝ)^(13/10:ℝ) := (by exact_mod_cast he : (F.card:ℝ) ≤ ec).trans hec
  have he' : (F.card : ℝ) ≤ t*t := he.trans_eq (by
    dsimp [t]
    rw [← Real.rpow_add npos]
    norm_num)
  have hdiv : ((2*F.card/b : ℕ) : ℝ) ≤ 2*t := by
    have h0 : (0:ℝ) < b := Nat.cast_pos.mpr hbpos
    apply (mul_le_mul_iff_of_pos_right h0).mp
    calc
      _ ≤ (↑(2*F.card : ℕ):ℝ) := by exact_mod_cast (Nat.div_mul_le_self (2*_) b)
      _ ≤ 2*(t*t) := by exact_mod_cast (show (2:ℝ)* F.card ≤ 2*(t*t) by linarith)
      _ ≤ 2*t*b := by nlinarith [mul_le_mul_of_nonneg_left hbt (by positivity : 0 ≤ t)]
  have hw' : (W.card:ℝ) ≤ t := (by exact_mod_cast hW : (W.card:ℝ) ≤ wc).trans hwc
  have hm : W.card + b + 2*F.card/b < q := by
    have hq : 6*t ≤ q := Nat.le_ceil _
    exact_mod_cast (show (W.card:ℝ) + (b:ℝ) + (↑(2*F.card/b : ℕ):ℝ) < (q:ℝ) by linarith)
  obtain ⟨p,hp,hlen,hpu,hed,htouch⟩ := good U q hit x y hx hy W F b hF hbpos hm
  exact ⟨p,hp,by omega,hpu,hed,htouch⟩


private lemma eventually_const_mul_rpow_le (c a b : ℝ) (h : a < b) :
    ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^a ≤ (n:ℝ)^b := by
  have H := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop c
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n hn n1
  change c ≤ (n:ℝ)^(b-a) at hn
  calc
    _ ≤ (n:ℝ)^(b-a)*(n:ℝ)^a := by gcongr
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast (show 0 < n by omega)), sub_add_cancel]

private lemma ceil_pow_upper {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) :
    (⌈x^a⌉₊:ℝ) ≤ 2*x^a := by
  have := Nat.ceil_lt_add_one (a:=x^a) (by positivity : 0 ≤ x^a)
  linarith [Real.one_le_rpow hx ha]

/-- Apply the small-reservoir theorem simultaneously at all admissible part sizes. -/
theorem eventually_exists_coreRoute.{u} : ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), (n:ℝ)^(99/100:ℝ) ≤ (Fintype.card V : ℝ) → Fintype.card V ≤ n →
      (∀ X : Finset V, X.card*Xᶜ.card ≤ powerD n*(G.interedges Xᶜ X).card) →
      ∃ U : Finset V, (U.card:ℝ) ≤ 4*(Fintype.card V:ℝ)^(8/9:ℝ) ∧
        CoreRoute G U (2*(12+portalR n)) (12*n*routeLength n) (routeLength n) := by
  obtain ⟨N,hN⟩ := exists_reservoir_sampling.{u}
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < (99/100:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((max N 2 : ℕ):ℝ)
  have heL := eventually_const_mul_rpow_le 16 (4/100) ((99/100)*(2/9)) (by norm_num)
  have heW := eventually_const_mul_rpow_le 28 (45/100) ((99/100)*(65/100)) (by norm_num)
  have heE := eventually_const_mul_rpow_le 228 (104/100) ((99/100)*(13/10)) (by norm_num)
  filter_upwards [hlarge,heL,heW,heE,eventually_ge_atTop (1:ℕ)] with n hN0 hL0 hW0 hE0 hn1
  intro V _ deq G hM _ hcut
  have hdeq : deq = (fun a b ↦ Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst deq
  let m := Fintype.card V
  have hm : max N 2 ≤ m := by exact_mod_cast (hN0.trans hM)
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hpos : (0:ℝ) < n := by linarith
  have hrat (a : ℝ) (ha : 0 ≤ a) : (n:ℝ)^((99/100:ℝ)*a) ≤ (m:ℝ)^a := by
    rw [Real.rpow_mul hpos.le]
    exact Real.rpow_le_rpow (by positivity) hM ha
  have hD : (powerD n : ℝ) ≤ 2*(n:ℝ)^(2/100:ℝ) := ceil_pow_upper hx (by norm_num)
  have hDpos : 0 < powerD n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hpos _)
  have hDs : ((4*(powerD n)^2 : ℕ):ℝ) ≤ 16*(n:ℝ)^(4/100:ℝ) := by
    have ht := mul_le_mul hD hD (Nat.cast_nonneg _) (by positivity)
    rw [show (4/100:ℝ)=2/100+2/100 by norm_num, Real.rpow_add hpos]
    push_cast
    nlinarith
  have hlen : (routeLength n : ℝ) ≤ 19*(n:ℝ)^(4/100:ℝ) := by
    have hz := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 4/100)
    change ((4*(powerD n)^2+3:ℕ):ℝ) ≤ _
    push_cast at hDs ⊢
    linarith
  have hEcap : ((12*n*routeLength n : ℕ):ℝ) ≤ 228*(n:ℝ)^(104/100:ℝ) := by
    push_cast
    calc
      _ ≤ 12*(n:ℝ)*(19*(n:ℝ)^(4/100:ℝ)) := by gcongr
      _ = _ := by rw [show (104/100:ℝ)=1+4/100 by norm_num, Real.rpow_add hpos, Real.rpow_one]; ring
  have hWcap : ((2*(12+portalR n):ℕ):ℝ) ≤ 28*(n:ℝ)^(45/100:ℝ) := by
    have hR : (portalR n : ℝ) ≤ 2*(n:ℝ)^(45/100:ℝ) := ceil_pow_upper hx (by norm_num)
    push_cast
    linarith [Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 45/100)]
  have hcut' : CutDense G (powerD n) := by
    intro X
    exact hcut X
  apply core_of_hits m _ _ _ rfl (by omega) hDpos hcut'
      (hDs.trans (hL0.trans (hrat _ (by norm_num)))) (hWcap.trans (hW0.trans (hrat _ (by norm_num))))
      (hEcap.trans (hE0.trans (hrat _ (by norm_num))))
  classical
  intro fam hf hs
  exact hN m rfl (by omega) fam hf hs

end Erdos184.CFS
