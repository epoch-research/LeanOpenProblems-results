import Submission.EHeight
import Submission.ECluster
import Submission.EClass
import Submission.ELog
import Submission.EWitness

/-! A cubic upper bound on the size of a set whose restricted sumset has few prime
divisors. Take two endpoints at maximal height. Each point must be far from one
of the endpoints, and therefore belongs to a large-valuation cluster at some
prime.  The kernel bound limits the size of each such cluster. -/

namespace E126

set_option maxHeartbeats 1200000 in
theorem poly_all (A : Finset ℕ) : A.card ≤ 300 * ((supp A).card+1)^3 := by
  classical
  let S := supp A
  let B := A.erase 0
  have hpos : ∀ a ∈ B, 0 < a := fun a ha => Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hsub : B ⊆ A := Finset.erase_subset _ _
  have hpf : ∀ a∈B, ∀ b∈B, a ≠ b → (plus a b).primeFactors ⊆ S :=
    fun a ha b hb hab => plus_support (hsub ha) (hsub hb) hab
  have hAB : A.card ≤ B.card + 1 := by
    by_cases h0 : 0 ∈ A
    · exact (Finset.card_erase_add_one h0).ge
    · simp [B, Finset.erase_eq_of_notMem h0]
  change A.card ≤ 300 * (S.card + 1)^3
  have h300 : 300 ≤ 300 * (S.card + 1)^3 := Nat.le_mul_of_pos_right _ (by positivity)
  rcases B.eq_empty_or_nonempty with h0 | hne
  · simp [h0] at hAB
    omega
  obtain ⟨⟨c,d⟩, hcd, hmax⟩ := Finset.exists_max_image (B ×ˢ B) (fun x => ht x.1 x.2) (hne.product hne)
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
  have hmax' {a b} (ha:a ∈ B) (hb:b ∈ B) : ht a b ≤ ht c d := hmax (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)
  by_cases hsmall : ht c d ≤ 16
  · have h := card_small_ht B c (hpos _ hc) hpos fun a ha => (hmax' hc ha).trans hsmall
    omega
  have h16 : (16:ℝ) ≤ ht c d := by exact_mod_cast le_of_lt (Nat.lt_of_not_ge hsmall)
  let D := Real.log (ht c d)
  have hD : 4 * Real.log 2 ≤ D := by
    show _ ≤ Real.log (ht c d)
    have h : (2:ℝ)^4 ≤ ht c d := by exact_mod_cast h16
    simpa [Real.log_pow] using (Real.log_le_log (by norm_num : 0 < (2:ℝ)^4) h)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDpos : 0 < D := by linarith
  have hself {x : ℕ} (hx:x∈B) : ht x x = 1 := by simp [ht, Nat.div_self (hpos _ hx)]
  have hcdne : c ≠ d := by rintro rfl; simp [hself hc] at hsmall
  have hneS : S.Nonempty := by
    by_contra h
    have hh := sum_W_neg B S hpf hc hd (hpos _ hc) (hpos _ hd) hcdne
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hh
  have hSpos : (0:ℝ) < S.card := by exact_mod_cast hneS.card_pos
  let t := D / (4 * (S.card : ℝ))
  have htpos : 0 < t := by positivity
  let H := D + Real.log 2
  have hH : 0 ≤ H := add_nonneg hDpos.le hlog2.le
  let T (v p : ℕ) := B.filter (fun a => t ≤ ((wp p a v:ℝ) - (if p = 2 then (1:ℝ) else 0)) * L p)
  let Q := ({c, d}:Finset ℕ) ×ˢ S
  have hQ {q : ℕ × ℕ} (hq : q ∈ Q) : q.1 ∈ B ∧ q.2 ∈ S := by
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hq
    exact ⟨by
      rcases Finset.mem_insert.mp h1 with h|h
      · exact h ▸ hc
      · exact (Finset.mem_singleton.mp h) ▸ hd, h2⟩
  have hcover : B ⊆ Q.biUnion (fun q => T q.1 q.2) := by
    intro a ha
    have htri := ht_tri (hpos _ hc) (hpos _ ha) (hpos _ hd)
    rw [ht_comm c a] at htri
    have hL : D ≤ Real.log (ht a c) + Real.log (ht a d) := calc
      _ ≤ Real.log ((ht a c : ℝ) * ht a d) := Real.log_le_log (by exact_mod_cast ht_pos (hpos _ hc) (hpos _ hd)) (by exact_mod_cast htri)
      _ = _ := Real.log_mul (by exact_mod_cast (ht_pos (hpos _ ha) (hpos _ hc)).ne')
        (by exact_mod_cast (ht_pos (hpos _ ha) (hpos _ hd)).ne')
    have hchoice : ∃ v∈({c,d}:Finset ℕ), D/2 ≤ Real.log (ht a v) := by
      by_cases h:D/2 ≤ Real.log (ht a c)
      · exact ⟨c, by simp, h⟩
      · exact ⟨d, by simp, by linarith⟩
    rcases hchoice with ⟨v,hv,hv'⟩
    have hvB : v∈B := by
      rcases Finset.mem_insert.mp hv with h|h
      · exact h ▸ hc
      · exact (Finset.mem_singleton.mp h) ▸ hd
    have hav : a ≠ v := by rintro rfl; simp [hself ha] at hv'; linarith
    have H1 : D/2 ≤ ∑ p∈S, (wp p a v:ℝ) * L p := by
      rw [sum_wp_log S (hpos _ ha) (hpos _ hvB) (hpf _ ha _ hvB hav)]
      exact hv'.trans (Real.log_le_log (by exact_mod_cast ht_pos (hpos _ ha) (hpos _ hvB))
        (by exact_mod_cast ht_le_plus (hpos _ ha) (hpos _ hvB)))
    obtain ⟨p,hp,hv''⟩ := exists_excess hneS hD H1
    exact Finset.mem_biUnion.mpr ⟨(v,p), Finset.mem_product.mpr ⟨hv,hp⟩, Finset.mem_filter.mpr ⟨ha, hv''⟩⟩
  have hWis {a b} (ha:a ∈ B) (hb:b ∈ B) (hab:a≠b) {p} (hp:p∈S) :
      (wp p a b : ℝ)*L p ≤ H ∧ (wm p a b : ℝ)*L p ≤ H := by
    have hl : Real.log (plus a b) ≤ H := calc
      _ ≤ Real.log ((2:ℝ)*ht c d) := Real.log_le_log (by exact_mod_cast plus_pos (hpos _ ha) (hpos _ hb)) (by
        exact_mod_cast (plus_le (hpos _ ha) (hpos _ hb)).trans (Nat.mul_le_mul_left 2 (hmax' ha hb)))
      _ = _ := by rw [Real.log_mul (by norm_num) (by exact_mod_cast (ht_pos (hpos _ hc) (hpos _ hd)).ne')]; dsimp [H,D]; ring
    have hl' : Real.log (minus a b) ≤ Real.log (plus a b) :=
      Real.log_le_log (by exact_mod_cast minus_pos (hpos _ ha) (hpos _ hb) hab)
        (by exact_mod_cast (minus_lt_plus (hpos _ ha) (hpos _ hb)).le)
    exact ⟨(wp_log_le (supp_prime hp) (hpos _ ha) (hpos _ hb)).trans hl,
      (wm_log_le (supp_prime hp) (hpos _ ha) (hpos _ hb) hab).trans (hl'.trans hl)⟩
  have hnum : (S.card : ℝ) * H / t ≤ 6 * (S.card : ℝ)^2 := by
    apply (div_le_iff₀ htpos).mpr
    dsimp only [t]
    rw [mul_div_assoc' _ D, le_div_iff₀ (by positivity : 0 < 4 * (S.card:ℝ))]
    dsimp only [H]; nlinarith only [mul_nonneg (by positivity : (0:ℝ) ≤ S.card^2) (show 0 ≤ 2*D - 4*Real.log 2 by linarith)]
  have hsize {q} (hq:q∈Q) : (T q.1 q.2).card ≤ 1 + 6 * S.card^2 := by
    let U := T q.1 q.2
    have hU : U ⊆ B := Finset.filter_subset _ _
    obtain ⟨hv,hp⟩ := hQ hq
    have HH := cluster_le U S hp htpos (fun _ => supp_prime) (fun a ha => hpos a (hU ha))
      (fun a ha b hb hab => W_ge_of_near (supp_prime hp) (hpos _ (hU ha)) (hpos _ (hU hb)) (hpos _ hv) hab htpos
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      (fun a ha b hb hab => (sum_W_neg B S hpf (hU ha) (hU hb) (hpos _ (hU ha)) (hpos _ (hU hb)) hab).le)
      (fun p hp a ha b hb hab => hWis (hU ha) (hU hb) hab hp) hH
    have hl := HH.trans (add_le_add_right hnum 1)
    exact_mod_cast hl
  have hcardQ : Q.card ≤ 2 * S.card := by simp only [Q, Finset.card_product]; gcongr; exact Finset.card_le_two
  have hB := calc
    B.card ≤ (Q.biUnion (fun q => T q.1 q.2)).card := Finset.card_le_card hcover
    _ ≤ ∑ q ∈ Q, (T q.1 q.2).card := Finset.card_biUnion_le
    _ ≤ Q.card * (1 + 6 * S.card^2) := by simpa using Finset.sum_le_card_nsmul Q (fun q => (T q.1 q.2).card) _ (fun _ => hsize)
    _ ≤ (2 * S.card) * (1 + 6 * S.card^2) := Nat.mul_le_mul_right _ hcardQ
  nlinarith only [hAB,hB, Nat.zero_le (S.card^3), Nat.zero_le (S.card^2), Nat.zero_le S.card]

end E126
