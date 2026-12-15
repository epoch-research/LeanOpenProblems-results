import Submission.Uniform
import Submission.Count

/-!
# Lower bound for a single power

For each sufficiently large field, pigeonhole the off-diagonal pairs among
levels. The resulting lower bound on extremal density also holds at all
smaller orders. We use powers of two as field sizes so this gives the desired
estimate at every sufficiently large order.
-/
namespace Erdos571
open SimpleGraph Finset Filter Generic
open scoped Classical
noncomputable section

namespace Tile

lemma level_count (P : Tile) {E : Type} [Field E] [Fintype E] (c : P.Params → E)
    (p : ℕ) (h : ∀ d, ¬P.Occurs p (P.level c d)) :
    (Fintype.card E ^ P.b).choose 2 ≤
      Fintype.card E ^ P.a * extremalNumber (Fintype.card E ^ P.b) (P.graph p) := by
  let s := (univ : Finset (P.Point E)).offDiag
  let f (z : P.Point E × P.Point E) := P.value c z.1 z.2
  obtain ⟨d,_,hd⟩ := large_fiber f (s := s) (t := univ) (fun _ _ => mem_univ _) univ_nonempty
  let G := P.level c d
  have he : #(s.filter (fun z => f z = d)) ≤ ec G := by
    refine le_ec _ Prod.fst Prod.snd ?_ (fun _ _ _ _ => Prod.ext)
    intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    exact ⟨(mem_offDiag.mp h1).2.2,.inl h2⟩
  have free : (P.graph p).Free G := fun hG => h d (P.occurs_iff.mpr hG)
  have edge := card_edgeFinset_le_extremalNumber free
  have hc : Fintype.card (P.Point E) = Fintype.card E ^ P.b := Fintype.card_fun
  have ha : Fintype.card (P.F → E) = Fintype.card E ^ P.a := Fintype.card_fun
  rw [hc] at edge
  have cs : 2 * (Fintype.card E ^ P.b).choose 2 ≤ #s := by
    rw [offDiag_card,card_univ,hc,Nat.choose_two_right]
    exact (Nat.mul_div_le _ 2).trans_eq (by rw [Nat.mul_sub, Nat.mul_one])
  rw [card_univ,ha] at hd
  rw [ec_eq] at he
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
  exact (cs.trans hd).trans ((Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left 2 edge))).trans_eq
    (by ring))

end Tile

private lemma descend {W : Type} (H : SimpleGraph W) {n N m : ℕ}
    (hn : 2 ≤ n) (hle : n ≤ N) (he : N.choose 2 ≤ m * extremalNumber N H) :
    (n:ℝ) ^ 2 ≤ 4 * m * extremalNumber n H := by
  have hn0 : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hn1 : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hle)
  have hd := (div_le_div_iff₀ hn1 hn0).mp
    (antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hle) hle)
  have he' : (N.choose 2 : ℝ) ≤ m * (extremalNumber N H : ℝ) := by exact_mod_cast he
  have hc : (n.choose 2 : ℝ) ≤ m * (extremalNumber n H : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hn1
    calc
      _ ≤ n.choose 2 * (m * (extremalNumber N H : ℝ)) := mul_le_mul_of_nonneg_left he' hn0.le
      _ = m * ((extremalNumber N H : ℝ) * n.choose 2) := by ring
      _ ≤ m * ((extremalNumber n H : ℝ) * N.choose 2) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by ring
  rw [Nat.cast_choose_two] at hc
  have : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

private lemma to_exponent {a b n q : ℕ} (hb : 0 < b) (hn : 0 < n) (hle : q^b ≤ n * 2^b)
    {e : ℝ} (he : 0 ≤ e) (h : (n:ℝ)^2 ≤ 4 * (↑(q^a : ℕ) : ℝ) * e) :
    (n:ℝ) ^ (2 - (a:ℝ) / b) ≤ (4 * (2:ℝ)^a) * e := by
  let r := (a:ℝ) / b
  have hr : 0 ≤ r := by unfold r; positivity
  have hp (x : ℝ) (hx : 0 ≤ x) : (x ^ b) ^ r = x ^ a := by
    rw [← Real.rpow_natCast_mul hx, show (b:ℝ)*r = a by
      unfold r; field_simp,Real.rpow_natCast]
  have hd : (q:ℝ)^a ≤ (n:ℝ)^r * 2^a := by
    have hh : (q:ℝ)^b ≤ (n:ℝ) * (2:ℝ)^b := by exact_mod_cast hle
    have hh' := Real.rpow_le_rpow (by positivity) hh hr
    rwa [hp _ (by positivity),Real.mul_rpow (by positivity) (by positivity), hp _ (by positivity)] at hh'
  rw [Real.rpow_sub (by positivity), Real.rpow_two,div_le_iff₀ (by positivity)]
  rw [Nat.cast_pow] at h
  refine h.trans ?_
  calc
    _ ≤ 4 * ((n:ℝ)^r * 2^a) * e := by gcongr
    _ = _ := by unfold r; ring

theorem Tile.lower (P : Tile) (ha : 0 < P.a) (hb : 0 < P.b) :
    ∃ p : ℕ, 0 < p ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ) ^ (2 - (P.a:ℝ) / P.b) ≤ (4 * (2:ℝ)^P.a) * extremalNumber n (P.graph p) := by
  obtain ⟨p,hp,h⟩ := P.uniform_power ha
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨p,hp,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop ((2^P.b)^M)] with n hn hnm
  have h1 : (1:ℕ) < 2^P.b := Nat.one_lt_pow hb.ne' (by decide)
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near (show 1 ≤ n by omega) h1
  have hmi : M < i+1 := (Nat.pow_lt_pow_iff_right h1).mp (hnm.trans_lt hi')
  obtain ⟨c,hfree⟩ := hM (i+1) hmi.le
  let _ : Fintype (FF (i+1)) := Fintype.ofFinite _
  have hc := P.level_count c p hfree
  have hq : Fintype.card (FF (i+1)) ^ P.b = (2^P.b)^(i+1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (by omega),← pow_mul,
      Nat.mul_comm, pow_mul]
  have he := descend (P.graph p) hn (hi'.le.trans_eq hq.symm) hc
  refine to_exponent hb (by omega) ?_ (by positivity) he
  rw [hq,pow_succ]
  exact Nat.mul_le_mul_right _ hi

end
end Erdos571
