import Submission.E773.TwoFreq

/-!
# From two true Wigner peaks to simultaneous square readings

The heights and the graph density are both measured using the **input** integer `K`.
The two cuts use independent padded intervals of length `18*N+1`. Thus `1/(2048*K³)`
is a valid cut height, uniformly even for `Y=1`. All grades below are explicit naturals.
The returned graph is a subset of the input graph, so no other edge data is lost.
-/
noncomputable section
namespace E773.FromTriads
open Finset

/-- Existential coherence modulo the integers, in the convention `|x-k| ≤ ρ`. -/
abbrev AlmostInt := TwoFreq.near

/-- Reciprocal of the common cut height. -/
def cutCost (K : ℕ) : ℕ := 2048 * K^3

/-- Both the absolute density cost and a bound for the error numerator. -/
def cost (K : ℕ) : ℕ := 2 * K * (cutCost K)^4

lemma cost_eq (K : ℕ) : cost K = 35184372088832 * K^13 := by
  unfold cost cutCost; ring

lemma cost_pos {K : ℕ} (hK : 1 ≤ K) : 0 < cost K := by rw [cost_eq]; positivity

/-- Real frequencies; in particular no division by two is performed in `ℝ/ℤ`. -/
def tp (u : ℤ → ℤ → ℝ) (m n : ℤ) : ℝ := ((m:ℝ)^2+(n:ℝ)^2) * u m n / 2
def tm (u : ℤ → ℤ → ℝ) (m n : ℤ) : ℝ := ((m:ℝ)^2-(n:ℝ)^2) * u m n / 2

@[simp] theorem tp_add_tm (u : ℤ → ℤ → ℝ) (m n : ℤ) :
    tp u m n + tm u m n = (m:ℝ)^2 * u m n := by unfold tp tm; ring

@[simp] theorem tp_sub_tm (u : ℤ → ℤ → ℝ) (m n : ℤ) :
    tp u m n - tm u m n = (n:ℝ)^2 * u m n := by unfold tp tm; ring

/-- Simultaneous readings on the same subgraph with the same tolerance. -/
abbrev Separated (Y K : ℕ) (G : Finset (ℤ × ℤ)) (X Z : ℤ → ℤ → ℝ) : Prop :=
  ∃ E ⊆ G, Y^2 ≤ cost K * E.card ∧ ∃ A B C D : ℤ → ℝ, ∀ m n, (m,n) ∈ E →
    AlmostInt ((cost K : ℝ) / rootN Y) (X m n - A m - B n) ∧
    AlmostInt ((cost K : ℝ) / rootN Y) (Z m n - C m - D n)

abbrev Squares (Y K : ℕ) (G : Finset (ℤ × ℤ)) (u : ℤ → ℤ → ℝ) : Prop :=
  Separated Y K G (fun m n => (m:ℝ)^2 * u m n) (fun m n => (n:ℝ)^2 * u m n)

lemma card_box {Y : ℕ} {M : Finset ℤ} (hY : 1 ≤ Y) (hM : M ⊆ Icc (0:ℤ) Y) :
    M.card ≤ 2 * Y := by
  have h := card_le_card hM
  rw [Int.card_Icc] at h
  omega

lemma nonempty_sides {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)} (hY : 1 ≤ Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) : M.Nonempty ∧ S.Nonempty := by
  have hy : 0 < Y^2 := by positivity
  have hg : G.Nonempty := card_pos.mp <| Nat.pos_of_ne_zero (by rintro h; simp [h] at hd; omega)
  obtain ⟨⟨m,n⟩,he⟩ := hg
  obtain ⟨hm,hn⟩ := mem_product.mp (hG he)
  exact ⟨⟨m,hm⟩,⟨n,hn⟩⟩

/-- Conversion from an absolute graph count to a relative density in the product. -/
lemma density_le_ratio {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) :
    1 / (4*(K:ℝ)) ≤ (G.card:ℝ) / ((M.card:ℝ)*S.card) := by
  obtain ⟨hm,hs⟩ := nonempty_sides hY hG hd
  have hm' : 0 < (M.card:ℝ) := by exact_mod_cast hm.card_pos
  have hs' : 0 < (S.card:ℝ) := by exact_mod_cast hs.card_pos
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul]
  exact_mod_cast (calc
    M.card * S.card ≤ (2*Y)*(2*Y) := Nat.mul_le_mul (card_box hY hM) (card_box hY hS)
    _ = 4*Y^2 := by ring
    _ ≤ 4*(K*G.card) := Nat.mul_le_mul_left 4 hd
    _ = G.card*(4*K) := by ring)

/-- Full cut estimate, including both padded-interval normalization factors. -/
private lemma cut_budget {Y K : ℕ} {r : ℝ} (hY : 1 ≤ Y) (hK : 1 ≤ K)
    (hr : 1 / (4*(K:ℝ)) ≤ r) :
    1 / (cutCost K:ℝ) ≤ r * (1/(K:ℝ))^2 *
      ((rootN Y:ℝ) / (WigCut.len Y (8*rootN Y):ℝ))^2 := by
  have hN : 0 < rootN Y := pow_pos (by omega : 0 < Y) _
  have hL : (0:ℝ) < WigCut.len Y (8*rootN Y) := by exact_mod_cast WigCut.len_pos ..
  have hlen : (WigCut.len Y (8*rootN Y):ℝ) ≤ 19*(rootN Y:ℝ) := by
    exact_mod_cast (WigCut.len_le (C:=8) hN (B:=8*rootN Y) le_rfl)
  have hfrac : 1/(19:ℝ) ≤ (rootN Y:ℝ) / WigCut.len Y (8*rootN Y) := by
    apply (div_le_div_iff₀ (by norm_num) hL).2; linarith only [hlen]
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hr₀ : 0 ≤ r := (by positivity : (0:ℝ) ≤ 1/(4*(K:ℝ))).trans hr
  calc
    _ ≤ 1/(4*(K:ℝ)) * (1/(K:ℝ))^2 * (1/19)^2 := by
      unfold cutCost; push_cast; field_simp; norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
      (pow_le_pow_left₀ (by norm_num) hfrac 2) (by positivity) (by positivity)

/-- Quantitative first rectangle for any pair of real frequencies, with split shifts.
Taking their sum and difference involves no division of integer witnesses. -/
theorem of_frequencies {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) {fp fm : Wave}
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    (Hp Hm Kp Km : ℤ → ℤ)
    (hKp : ∀ n ∈ S, |Kp n| ≤ 8*(rootN Y:ℤ)) (hKm : ∀ n ∈ S, |Km n| ≤ 8*(rootN Y:ℤ))
    (p q : ℤ → ℤ → ℝ)
    (hp : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fp (Hp m + Kp n) (p m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fm (Hm m + Km n) (q m n)‖) :
    Separated Y K G (fun m n => p m n + q m n) (fun m n => p m n - q m n) := by
  obtain ⟨hmne,hsne⟩ := nonempty_sides hY hG hd
  have hN : 0 < rootN Y := pow_pos (by omega : 0 < Y) _
  have hNr : (0:ℝ) < rootN Y := by exact_mod_cast hN
  have hJ : (0:ℝ) < cutCost K := by unfold cutCost; positivity
  have hL : (0:ℝ) < WigCut.len Y (8*rootN Y) := by exact_mod_cast WigCut.len_pos ..
  have hNL : (rootN Y:ℝ) ≤ WigCut.len Y (8*rootN Y) := by
    unfold WigCut.len; push_cast; linarith only [hNr]
  obtain ⟨m₀,_,n₀,_,E,_,hcard,hhits⟩ := TwoFreq.of_W M S G hmne hsne hG hN fp fm hfp hfm
    hup hum Hp Hm Kp Km (B:=8*rootN Y) (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hKp)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hKm) p q (by positivity) hp hm
    (by positivity : 0 < 1/(cutCost K:ℝ)) (cut_budget hY hK (density_le_ratio hY hK hM hS hG hd))
  obtain ⟨A,B,C,D,hsep⟩ := TwoFreq.separate hhits
  have hms : M.card*S.card ≤ (2*(cutCost K)^4)*E.card := by
    have he : (M.card:ℝ)*S.card / (2*(cutCost K:ℝ)^4) ≤ E.card := by
      convert hcard using 1; ring
    exact_mod_cast (by simpa only [mul_comm (E.card:ℝ)] using
      (div_le_iff₀ (by positivity)).mp he : (M.card:ℝ)*S.card ≤ (2*(cutCost K:ℝ)^4)*E.card)
  have hgms : G.card ≤ M.card*S.card := by simpa only [card_product] using card_le_card hG
  have hc : 2*(cutCost K)^4 ≤ cost K := calc
    _ ≤ K * (2*(cutCost K)^4) := Nat.le_mul_of_pos_left _ hK
    _ = _ := by unfold cost; ring
  have herr : 2*(1/((WigCut.len Y (8*rootN Y):ℝ)*(1/(cutCost K:ℝ))^4)) ≤
      (cost K:ℝ)/rootN Y := calc
    _ = (2*(cutCost K:ℝ)^4)/(WigCut.len Y (8*rootN Y):ℝ) := by field_simp
    _ ≤ (2*(cutCost K:ℝ)^4)/(rootN Y:ℝ) := div_le_div_of_nonneg_left (by positivity) hNr hNL
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc) hNr.le
  refine ⟨E, ?_, ?_, A,B,C,D, ?_⟩
  · rintro ⟨m,n⟩ he; exact (hsep m n he).1
  · calc
      Y^2 ≤ K*G.card := hd
      _ ≤ K*((2*(cutCost K)^4)*E.card) := Nat.mul_le_mul_left _ (hgms.trans hms)
      _ = cost K*E.card := by unfold cost; ring
  · intro m n he
    obtain ⟨_,⟨a,ha⟩,⟨b,hb⟩⟩ := hsep m n he
    exact ⟨⟨a,ha.trans herr⟩,⟨b,hb.trans herr⟩⟩

/-- Square frequencies on split shifts. The real edge function `u` is completely arbitrary. -/
theorem of_split {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) {fp fm : Wave}
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    (Hp Hm Kp Km : ℤ → ℤ)
    (hKp : ∀ n ∈ S, |Kp n| ≤ 8*(rootN Y:ℤ)) (hKm : ∀ n ∈ S, |Km n| ≤ 8*(rootN Y:ℤ))
    (u : ℤ → ℤ → ℝ)
    (hp : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fp (Hp m + Kp n) (tp u m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fm (Hm m + Km n) (tm u m n)‖) :
    Squares Y K G u := by
  simpa only [tp_add_tm, tp_sub_tm] using of_frequencies hY hK hM hS hG hd hfp hfm hup hum
    Hp Hm Kp Km hKp hKm (tp u) (tm u) hp hm

/-- The column displacement bound uses `98+2=100`, not a bound on the full row+column shift. -/
lemma col_bound {Y : ℕ} {d σ n : ℤ} (hd : |d| ≤ 8*(gapH Y:ℤ)) (hσ : |σ| ≤ 1)
    (hn : n ∈ Icc (0:ℤ) Y) : |σ*n^2*d| ≤ 8*(rootN Y:ℤ) := by
  obtain ⟨hn₀,hnY⟩ := mem_Icc.mp hn
  have hs := pow_le_pow_left₀ hn₀ hnY 2
  calc
    _ = |σ| * n^2 * |d| := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg n)]
    _ ≤ 1*(Y:ℤ)^2*(8*(gapH Y:ℤ)) := mul_le_mul (mul_le_mul hσ hs (sq_nonneg _) zero_le_one)
      hd (abs_nonneg _) (by positivity)
    _ = _ := by unfold gapH rootN; push_cast; ring

/-- Actual signed square-triad shifts for fixed `d`, permitting either orientation of each shift. -/
theorem of_actual {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) {fp fm : Wave}
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    {d σp σm : ℤ} (hd' : |d| ≤ 8*(gapH Y:ℤ)) (hσp : |σp| ≤ 1) (hσm : |σm| ≤ 1)
    (u : ℤ → ℤ → ℝ)
    (hp : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fp (σp*(m^2+n^2)*d) (tp u m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fm (σm*(m^2-n^2)*d) (tm u m n)‖) :
    Squares Y K G u := by
  apply of_split hY hK hM hS hG hd hfp hfm hup hum (fun m => σp*m^2*d) (fun m => σm*m^2*d)
    (fun n => σp*n^2*d) (fun n => -(σm*n^2*d)) (fun _ hn => col_bound hd' hσp (hS hn))
    (fun n hn => (abs_neg (σm*n^2*d)).le.trans (col_bound hd' hσm (hS hn))) u
  · intro m n h; simpa only [mul_add, add_mul] using hp m n h
  · intro m n h
    simpa only [show σm*(m^2-n^2)*d = σm*m^2*d + -(σm*n^2*d) by ring] using hm m n h

private lemma neg_read {ρ x a b : ℝ} (h : AlmostInt ρ (-x-a-b)) : AlmostInt ρ (x-(-a)-(-b)) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨-j, ?_⟩
  rw [Int.cast_neg, show x-(-a)-(-b)-(-(j:ℝ)) = -(-x-a-b-j) by ring, abs_neg]
  exact hj

/-- Simultaneously un-negate the two frequency readings without assuming any wave symmetry. -/
lemma squares_of_neg {Y K : ℕ} {G : Finset (ℤ × ℤ)} {u : ℤ → ℤ → ℝ}
    (h : Squares Y K G (fun m n => -u m n)) : Squares Y K G u := by
  obtain ⟨E,hEG,hd,A,B,C,D,hs⟩ := h
  refine ⟨E,hEG,hd,-A,-B,-C,-D,?_⟩
  intro m n he
  obtain ⟨h1,h2⟩ := hs m n he
  exact ⟨neg_read (by simpa only [mul_neg] using h1), neg_read (by simpa only [mul_neg] using h2)⟩

/-- Both incoming coefficients negative (the lattice convention); the conclusion reads the
original `u`, not `-u`. The signs of the physical shifts are independent of these signs. -/
theorem of_negative {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) {fp fm : Wave}
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    {d σp σm : ℤ} (hd' : |d| ≤ 8*(gapH Y:ℤ)) (hσp : |σp| ≤ 1) (hσm : |σm| ≤ 1)
    (u : ℤ → ℤ → ℝ)
    (hp : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fp (σp*(m^2+n^2)*d) (-tp u m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fm (σm*(m^2-n^2)*d) (-tm u m n)‖) :
    Squares Y K G u := by
  apply squares_of_neg
  apply of_actual hY hK hM hS hG hd hfp hfm hup hum hd' hσp hσm (fun m n => -u m n)
  · simpa only [tp, mul_neg, neg_div] using hp
  · simpa only [tm, mul_neg, neg_div] using hm

/-- Literal signed chart from the ternary lattice. Oddness is used only to cast the two
integer quotients exactly. The derivative displacement on the fourth leg is `(n²-m²)*d`
regardless of which of `m,n` is larger. No parity selection or wave modification is made here. -/
theorem of_odd_chart {Y K : ℕ} {M S : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hM : M ⊆ Icc (0:ℤ) Y) (hS : S ⊆ Icc (0:ℤ) Y)
    (hG : G ⊆ M ×ˢ S) (hd : Y^2 ≤ K*G.card) {fp fm : Wave}
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    {d : ℤ} (hd' : |d| ≤ 8*(gapH Y:ℤ)) (hodd : ∀ m n, (m,n) ∈ G → Odd m ∧ Odd n)
    (u : ℤ → ℤ → ℝ)
    (hp : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fp ((m^2+n^2)*d)
      ((-((m^2+n^2)/2) : ℤ) * u m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → 1/(K:ℝ) ≤ ‖WigCut.W Y fm ((n^2-m^2)*d)
      ((-((m^2-n^2)/2) : ℤ) * u m n)‖) : Squares Y K G u := by
  apply of_negative hY hK hM hS hG hd hfp hfm hup hum hd' (σp:=1) (σm:=-1) (by decide)
    (by decide) u
  · intro m n he
    have ⟨ho,hn⟩ := hodd m n he
    have hcast := Int.cast_div (α:=ℝ) ((ho.pow (n:=2)).add_odd (hn.pow (n:=2))).two_dvd
      (by norm_num)
    have hh := hp m n he
    push_cast [hcast] at hh
    simpa only [one_mul, tp, show -(((m:ℝ)^2+n^2)/2) * u m n = -(((m:ℝ)^2+n^2)*u m n/2) by ring]
      using hh
  · intro m n he
    have ⟨ho,hn⟩ := hodd m n he
    have hcast := Int.cast_div (α:=ℝ) ((ho.pow (n:=2)).sub_odd (hn.pow (n:=2))).two_dvd
      (by norm_num)
    have hh := hm m n he
    push_cast [hcast] at hh
    simpa only [show (-1:ℤ)*(m^2-n^2) = n^2-m^2 by ring, tm,
      show -(((m:ℝ)^2-n^2)/2) * u m n = -(((m:ℝ)^2-n^2)*u m n/2) by ring] using hh

end E773.FromTriads
