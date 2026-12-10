import Submission.FanBookCount713
import Submission.FanPalette713

/-!
# Finite hereditary cap cleaning for the fan-and-book guest

The host is an ordinary graph on its original vertex type throughout.
First isolate the vertices of degree above `C * √n`, charging their incident
edges to the degree second moment. At a common threshold `δ * √n`, both the
forward and reverse lists then have bounded size. Delete the rich pairs once;
in every further spanning subgraph recompute the lists at that same threshold.
-/

namespace Erdos713.FanCapTrim

open Finset SimpleGraph Erdos713.FanGuest Erdos713.Wire Erdos713.Stab
open scoped Classical

universe u
variable {V : Type u} [Fintype V]

/-- Isolate all vertices above a real degree cutoff. Each removed edge has a
high-degree endpoint; the factor two in the cost counts both flags. -/
theorem exists_degree_trim (G : SimpleGraph V) {q : ℝ} (hq : 0 ≤ q) :
    ∃ J : SimpleGraph V, J ≤ G ∧ (∀ v, d J v ≤ q) ∧
      q * (flags G - flags J) ≤ 2 * ∑ v, d G v ^ 2 := by
  let S := univ.filter fun v => q < d G v
  let E := S.biUnion fun v => G.incidenceFinset v
  let J := G.deleteEdges E
  let _ : DecidableRel J.Adj := fun _ _ => Classical.propDecidable _
  have hJG : J ≤ G := G.deleteEdges_le _
  have hS (v : V) : v ∈ S ↔ q < d G v := by simp [S]
  refine ⟨J, hJG, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ S
    · have hi : J.IsIsolated v := by
        intro w hw
        obtain ⟨he, hn⟩ := deleteEdges_adj.mp hw
        exact hn (mem_biUnion.mpr ⟨v, hv, (G.mem_incidenceFinset _ _).mpr ((G.mem_incidenceSet _ _).mpr he)⟩)
      change (J.degree v : ℝ) ≤ q
      simpa only [hi.degree_eq_zero, Nat.cast_zero] using hq
    · have hdeg : d J v ≤ d G v := by exact_mod_cast degree_le_of_le (v := v) hJG
      exact hdeg.trans (le_of_not_gt (mt (hS v).mpr hv))
  · have he : E.card ≤ ∑ v ∈ S, G.degree v := by
      simpa only [E, card_incidenceFinset_eq_degree] using card_biUnion_le (s := S) (t := fun v => G.incidenceFinset v)
    have hcharge : q * (E.card : ℝ) ≤ ∑ v, d G v ^ 2 := calc
      _ ≤ q * ∑ v ∈ S, d G v := mul_le_mul_of_nonneg_left (by exact_mod_cast he) hq
      _ ≤ ∑ v ∈ S, d G v ^ 2 := by
        rw [mul_sum]; apply sum_le_sum; intro v hv
        rw [sq]; exact mul_le_mul_of_nonneg_right ((hS v).mp hv).le (by positivity)
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hdel : G.edgeFinset.card ≤ J.edgeFinset.card + E.card := by
      dsimp only [J]; rw [edgeFinset_deleteEdges]; exact card_le_card_sdiff_add_card
    have hflags : flags G - flags J ≤ 2 * (E.card : ℝ) := by
      rw [FanBook.flags_eq_twice_card_edges, FanBook.flags_eq_twice_card_edges]
      have : (G.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + E.card := by exact_mod_cast hdel
      linarith only [this]
    linarith only [mul_le_mul_of_nonneg_left hflags hq, hcharge]

/-- The first half of the requested flag budget pays for the degree trim. -/
private theorem degree_trim_of_bookFree {G : SimpleGraph V} {T : ℕ} {C ζ : ℝ}
    (hbook : (book (Fin T)).Free G) (hC : 0 < C) (hs : 0 < Real.sqrt (nr V))
    (hpay : 4 * (3*(T:ℝ)+2) ≤ C*ζ) :
    ∃ J : SimpleGraph V, J ≤ G ∧ (∀ v, d J v ≤ C * Real.sqrt (nr V)) ∧
      flags G - ζ * nr V * Real.sqrt (nr V) / 2 ≤ flags J := by
  let n := nr V
  let s := Real.sqrt n
  have hs2 : s^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨J, hJG, hdeg, hloss⟩ := exists_degree_trim G (mul_pos hC hs).le
  refine ⟨J, hJG, hdeg, ?_⟩
  have hl : flags G - flags J ≤ ζ*n*s/2 := by
    apply le_of_mul_le_mul_left (a := C*s) _ (mul_pos hC hs)
    calc
      _ ≤ 2 * ∑ v, d G v ^ 2 := hloss
      _ ≤ 2 * ((3*(T:ℝ)+2)*n^2) := mul_le_mul_of_nonneg_left (FanBook.degree_sq_le hbook) (by norm_num)
      _ ≤ (C*ζ/2) * n^2 := by linarith only [mul_le_mul_of_nonneg_right hpay (sq_nonneg n)]
      _ = (C*ζ/2) * n * s^2 := by rw [hs2]; ring
      _ = _ := by ring
  linarith only [hl]

/-- At this scale the flag estimate bounds the list-containment error
uniformly in *every* book-free spanning subgraph, not only the first trim. -/
private theorem bad_budget {G : SimpleGraph V} {T : ℕ} {δ ζ : ℝ} (hbook : (book (Fin T)).Free G)
    (hsmall : 8*T*Real.sqrt (3*(T:ℝ)+2)*δ ≤ ζ) (hL : 2*(T:ℝ)+2 ≤ δ*Real.sqrt (nr V)) :
    4*T*flags G*(δ*Real.sqrt (nr V)+1) ≤ ζ*(nr V)^2 := by
  let n := nr V
  let s := Real.sqrt n
  let F := Real.sqrt (3*(T:ℝ)+2)
  have hs2 : s^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hL' : 1 ≤ δ*s := by linarith only [hL, Nat.cast_nonneg (α := ℝ) T]
  have hf : flags G ≤ F*n*s := FanBook.flags_le hbook
  calc
    _ ≤ (4*T*(F*n*s)) * (2*(δ*s)) := mul_le_mul
      (mul_le_mul_of_nonneg_left hf (by positivity)) (by linarith only [hL'])
      (by linarith only [hL']) (by dsimp only [F,n,s]; positivity)
    _ = (8*T*F*δ)*n*s^2 := by ring
    _ = (8*T*F*δ)*n^2 := by rw [hs2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg n)

/-- All constants are chosen before the order. The two lower bounds on `√n`
make the heavy threshold admissible and absorb the linear rich-pair cost. -/
private theorem exists_scales (T k m t : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C δ : ℝ, ∃ B n₀ : ℕ,
      0 < C ∧ 0 < δ ∧ δ ≤ 1/2 ∧ 4*(3*(T:ℝ)+2) ≤ C*ζ ∧
      8*T*Real.sqrt (3*(T:ℝ)+2)*δ ≤ ζ ∧ 1+((T-1:ℕ):ℝ)*C/δ ≤ (B:ℝ) ∧
      ∀ n : ℕ, n₀ ≤ n → 2*(T:ℝ)+2 ≤ δ * Real.sqrt n ∧
        4*(FanPalette.bound B k m t : ℝ) ≤ ζ * Real.sqrt n := by
  let C : ℝ := 4*(3*(T:ℝ)+2)/ζ
  let F := Real.sqrt (3*(T:ℝ)+2)
  let δ := min (1/2 : ℝ) (ζ/(8*T*F+1))
  let B := ⌈1+((T-1:ℕ):ℝ)*C/δ⌉₊
  let U := max ((2*(T:ℝ)+2)/δ) (4*(FanPalette.bound B k m t : ℝ)/ζ)
  have hden : 0 < 8*T*F+1 := by dsimp only [F]; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hζ hden)
  refine ⟨C, δ, B, ⌈U^2⌉₊, ?_, hδ, min_le_left .., ?_, ?_, Nat.le_ceil _, ?_⟩
  · dsimp only [C]; positivity
  · exact (div_mul_cancel₀ _ hζ.ne').symm.le
  · have h : δ*(8*T*F+1) ≤ ζ := (le_div_iff₀ hden).mp (min_le_right ..)
    change 8*T*F*δ ≤ ζ
    linarith only [h, hδ.le]
  · intro n hn
    have hs : U ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (Nat.le_of_ceil_le hn)
    have h₁ := (div_le_iff₀ hδ).mp ((le_max_left _ _).trans hs)
    have h₂ := (div_le_iff₀ hζ).mp ((le_max_right _ _).trans hs)
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Strong finite form: a *single* positive `δ` and order threshold work for
all hosts. The witness in each further subgraph is its actual recomputed
heavy-mate list; it works simultaneously for every `D ≥ √n`. -/
theorem exists_list_caps_le_eventually (T k m t : ℕ) (ζ : ℝ) (hζ : 0 < ζ)
    (ht : t+1 ≤ 2*Fintype.card (AP k m)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (W k m t).Free G → (book (Fin T)).Free G → n₀ ≤ Fintype.card V →
        ∃ H : SimpleGraph V, H ≤ G ∧ flags G - ζ * nr V * Real.sqrt (nr V) ≤ flags H ∧
          ∀ H' : SimpleGraph V, H' ≤ H → ∀ D : ℝ, Real.sqrt (nr V) ≤ D →
            Caps H' (FanBook.list H' (δ*Real.sqrt (nr V))) (Fintype.card (AP k m) : ℝ) D ζ := by
  obtain ⟨C, δ, B, n₀, hC, hδ, hhalf, hpay, hsmall, hB, hlarge⟩ := exists_scales T k m t hζ
  refine ⟨δ, hδ, hhalf, n₀, ?_⟩
  intro V _ G hfree hbook hn
  let n := nr V
  let s := Real.sqrt n
  obtain ⟨hL, hcost⟩ := hlarge _ hn
  have hs : 0 < s := pos_of_mul_pos_right ((show 0 < 2*(T:ℝ)+2 by positivity).trans_le hL) hδ.le
  obtain ⟨J, hJG, hdeg, hloss₁⟩ := degree_trim_of_bookFree hbook hC hs hpay
  have hJbook : (book (Fin T)).Free J := fun hc => hbook (hc.trans (.of_le hJG))
  have hJfree : (W k m t).Free J := fun hc => hfree (hc.trans (.of_le hJG))
  let L := FanBook.list J (δ*s)
  have hsize (v : V) : (L v).card ≤ B := by
    have hratio : ((T-1:ℕ):ℝ)*d J v/(δ*s) ≤ ((T-1:ℕ):ℝ)*C/δ := calc
      _ ≤ ((T-1:ℕ):ℝ)*(C*s)/(δ*s) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hdeg v) (by positivity)) (mul_nonneg hδ.le hs.le)
      _ = _ := by field_simp
    exact_mod_cast (FanBook.list_card_le hJbook hL v).trans ((add_le_add_right hratio 1).trans hB)
  have hinv (v : V) : (univ.filter fun w => v ∈ L w).card ≤ B := by
    dsimp only [L]; rw [FanBook.inverse_list_eq]; exact hsize v
  let H := FanPalette.pruneRich J L k m t
  have hHJ : H ≤ J := FanPalette.pruneRich_le ..
  have he := FanPalette.pruneRich_cost J L B k m t (FanBook.self_mem_list J (δ*s)) hsize hinv hJfree
  have he' : (J.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + (FanPalette.bound B k m t : ℝ)*n := by
    dsimp only [H, n, nr]; exact_mod_cast he
  have hloss₂ : flags J ≤ flags H + 2*(FanPalette.bound B k m t : ℝ)*n := by
    rw [FanBook.flags_eq_twice_card_edges, FanBook.flags_eq_twice_card_edges]
    linarith only [he']
  refine ⟨H, hHJ.trans hJG, ?_, ?_⟩
  · have hlin := mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    change flags G - ζ*n*s ≤ flags H
    change flags G - ζ*n*s/2 ≤ flags J at hloss₁
    change 4*(FanPalette.bound B k m t : ℝ)*n ≤ ζ*s*n at hlin
    linarith only [hloss₁, hloss₂, hlin]
  · intro H' hH' D hD
    have hH'J : H' ≤ J := hH'.trans hHJ
    have hH'book : (book (Fin T)).Free H' := fun hc => hJbook (hc.trans (.of_le hH'J))
    refine FanBook.caps_of_sum_le hH'book hL ?_ ?_ (bad_budget hH'book hsmall hL)
    · change δ*s ≤ D/2
      change s ≤ D at hD
      linarith only [mul_le_mul_of_nonneg_right hhalf hs.le, hD]
    · intro v x hvx
      exact_mod_cast FanPalette.sum_star_le_of_le_prune hH' (FanBook.list_mono hH'J _) ht hvx

/-- **Hereditary finite cleaning tier** at the stability scales `R = |AP k m|`
and `D = √(R n)`. All guest parameters and the real tolerance are fixed
before the order threshold, independently of the finite host type or graph. -/
theorem exists_caps_le_eventually (T k m t : ℕ) (ζ : ℝ) (hζ : 0 < ζ)
    (ht : t+1 ≤ 2*Fintype.card (AP k m)) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (W k m t).Free G → (book (Fin T)).Free G → n₀ ≤ Fintype.card V →
        ∃ H : SimpleGraph V, H ≤ G ∧ flags G - ζ * nr V * Real.sqrt (nr V) ≤ flags H ∧
          ∀ H' : SimpleGraph V, H' ≤ H → ∃ L : V → Finset V,
            Caps H' L (Fintype.card (AP k m) : ℝ)
              (Real.sqrt ((Fintype.card (AP k m) : ℝ) * nr V)) ζ := by
  obtain ⟨δ, -, -, n₀, clean⟩ := exists_list_caps_le_eventually.{u} T k m t ζ hζ ht
  refine ⟨n₀, ?_⟩
  intro V _ G hfree hbook hn
  obtain ⟨H, hHG, hloss, hered⟩ := clean G hfree hbook hn
  have hAP : 1 ≤ Fintype.card (AP k m) := by rw [card_AP]; omega
  have hR : (1:ℝ) ≤ Fintype.card (AP k m) := by exact_mod_cast hAP
  have hD : Real.sqrt (nr V) ≤ Real.sqrt ((Fintype.card (AP k m) : ℝ)*nr V) :=
    Real.sqrt_le_sqrt (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (Fintype.card V)))
  exact ⟨H, hHG, hloss, fun H' hH' => ⟨_, hered H' hH' _ hD⟩⟩

end Erdos713.FanCapTrim
