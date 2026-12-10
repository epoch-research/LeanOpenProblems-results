import Submission.PaletteAdapter
import Submission.LocalBudget
import Submission.ConcreteProtected
import Submission.DamageRates
import Submission.Protection

/-! # Avoiding long monochromatic arithmetic progressions

For a sufficiently large `n` the progression length is `n^13`, the number of
digits is `n^6`, and the radix is a prime of size exponential in `n^7`.
The baseline is balanced on the compressed word family, and the two radial
table corrections are chosen by finite counting.
-/

namespace Erdos138.MainProof
open Filter ProjectionLayout

private theorem changeSpace {α : Type*} {i j : Fintype α} {t : ℝ} {E : α → Prop}
    (h : t ≤ @RowCondition.prob α i E) : t ≤ @RowCondition.prob α j E := by
  have hij := Subsingleton.elim j i
  cases hij
  exact h

set_option maxHeartbeats 600000 in
theorem words (b : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∃ N : ℕ, b^((n+1)^13) < N ∧ ∃ f : ℕ → Bool,
      ∀ a d : ℕ, 0 < d → a+(n^13-1)*d < N →
        ¬ ∃ c : Bool, ∀ t : Fin (n^13), f (a+t.val*d) = c := by
  classical
  let C := PureRadix.rate b
  let A : ℝ := 2*(C:ℝ)+2
  let B : ℝ := 2*(C:ℝ)+4
  obtain ⟨L,M,hL,hLM,hrates⟩ := DamageRates.choose_damage_rates A
  have hL' : 2 ≤ L := by omega
  have hM' : 2 ≤ M := by omega
  filter_upwards [PureRadix.large b C le_rfl, PaletteAdapter.ready b C,
    LocalBudget.ready B (by dsimp [B]; positivity) L M hL' hM'] with n hn hpal hloc
  obtain ⟨p, sc⟩ := hn
  have hn' := sc.nlarge
  have hnpos : 0 < n := by omega
  have hk : 2 ≤ n^13 := (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
  letI : Fact p.Prime := ⟨sc.prime⟩
  obtain ⟨ell,hell,hbad⟩ := hpal p sc
  letI (z : ZMod p) : Fact (ell z).Prime := ⟨(hell z).1⟩
  obtain ⟨_,base,hbase⟩ := actualWords_pure_base sc
  let H := (n^6)*p^2
  let X := layout p (n^6) (n^13) ell
  let GoodH (z : ZMod p) (h : X.HT L z) := LocalQuad.GoodH (ell z) (n^5) (n^13) L h
  let GoodJ (z : ZMod p) (w : X.Row L M z) := LocalJ.GoodJ H (n^8)
    (fun x => LocalQuad.hit w.1 (x.val : ZMod (ell z))) w.2
  have hH : (H : ℝ) ≤ Real.exp (B*(n:ℝ)^7) := by
    have hx : H ≤ PureRadix.heightCap p (n^6) (n^13) := by
      dsimp [PureRadix.heightCap,H]
      apply Nat.le_succ_of_le
      calc
        _ ≤ (64 * (n^13)^2) * (n^6 * p^2) := Nat.le_mul_of_pos_left _ (by positivity)
        _ = _ := by ring
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,B] using
      PureRadix.cast_le_exp_of_le_two_pow (hx.trans sc.heightCap_le)
  have hgood (z : ZMod p) : 1 - 1/(4*((n^13:ℕ):ℝ)) ≤
      RowCondition.prob (fun w : X.Row L M z => GoodH z w.1 ∧ GoodJ z w) :=
    hloc H (ell z) hH (hell z).2.1 (hell z).2.2
  have hprot : ∀ a, Protection.Protected X base GoodH GoodJ a :=
    ConcreteProtected.ready sc ell base (by omega) hell hbad (fun a => hbase _ (mem_actualWords a))
  have hcnt : (Fintype.card (ActualAP (p^(n^6)) (n^13)) : ℝ) ≤ Real.exp (A*((n^13:ℕ):ℝ)) := by
    simpa only [Nat.cast_pow, A] using
      (show (Fintype.card (ActualAP (p^(n^6)) (n^13)):ℝ) ≤ (((p^(n^6))^2:ℕ):ℝ) by
        exact_mod_cast ActualAP.card_le (p^(n^6)) (n^13)).trans
        (PureRadix.count_exp (n:=n) (p:=p) (C:=C) hnpos sc.upper)
  obtain ⟨r₁,r₂⟩ := hrates (n^13) (by positivity)
  have hP : (Fintype.card (ActualAP (p^(n^6)) (n^13)) : ℝ) * 8 *
      (2 / Real.sqrt ((min L M : ℕ) : ℝ)) ^ (((n^13:ℕ):ℝ) / 40) < 1 := by
    rw [min_eq_left hLM]
    calc
      _ ≤ 8 * Real.exp (A*((n^13:ℕ):ℝ)) * (2 * Real.sqrt (1/(L:ℝ))) ^ (((n^13:ℕ):ℝ)/40) := by
        rw [one_div,Real.sqrt_inv,div_eq_mul_inv,mul_comm 8]; gcongr
      _ < 1 := lt_trans r₁ (by norm_num)
  have hJ : (Fintype.card (ActualAP (p^(n^6)) (n^13)) : ℝ) * 8 *
      (1 / (M : ℝ)) ^ (((n^13:ℕ):ℝ) / (40 * L)) < 1 := by
    calc
      _ ≤ 8 * Real.exp (A*((n^13:ℕ):ℝ)) * (1/(M:ℝ)) ^ (((n^13:ℕ):ℝ)/(40*L)) := by
        rw [mul_comm 8]; gcongr
      _ < 1 := lt_trans r₂ (by norm_num)
  have hExist := Protection.exists_avoiding (L:=L) (M:=M) X base GoodH GoodJ
    (by positivity) (hL'.trans' (by decide)) (hM'.trans' (by decide))
    (by rw [min_eq_left hLM]; omega) (fun z => changeSpace (hgood z)) hprot hP hJ
  obtain ⟨w,hw⟩ := hExist
  exact ⟨p^(n^6), sc.domain, color ell base w, avoiding_on_ground hk ell base w hw⟩

end Erdos138.MainProof
