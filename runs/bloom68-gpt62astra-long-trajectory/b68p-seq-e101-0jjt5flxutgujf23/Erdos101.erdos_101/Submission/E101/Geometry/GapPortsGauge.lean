import Submission.E101.Geometry.Mobius

/-!
# A common reciprocal chart for comparable speed gaps

Only the *marked rows* need three bounded speeds and six lower gap bounds.
Test poles in `(d+2,d+3)` and `(d+6,d+7)`, both generic for the **full** wire
alphabet. At most one pole can be too close to a row's exceptional speed.
`FourDiagram.exists_gap_gauge` keeps at least half the marks in one chart.
-/

namespace E101

open Finset
noncomputable section

namespace Gauge

/-- The chart `x ↦ 1 / (x - β)`. -/
def reciprocal (β : ℝ) : Gauge := ⟨0, 1, 1, -β, by norm_num⟩

@[simp] theorem reciprocal_den (β x : ℝ) : (reciprocal β).den x = x - β := by
  simp [reciprocal, den, sub_eq_add_neg]

theorem reciprocal_act (β x : ℝ) : (reciprocal β).act x = 1 / (x - β) := by
  rw [act, reciprocal_den]; simp [reciprocal]

theorem abs_reciprocal_act (β x : ℝ) : |(reciprocal β).act x| = 1 / |x - β| := by
  rw [reciprocal_act, abs_div, abs_one]

private theorem abs_reciprocal_sub {β x y : ℝ} (hx : (reciprocal β).den x ≠ 0)
    (hy : (reciprocal β).den y ≠ 0) :
    |(reciprocal β).act x - (reciprocal β).act y| = |x - y| / (|x - β| * |y - β|) := by
  rw [(reciprocal β).act_sub hx hy, reciprocal_den, reciprocal_den]
  simp [reciprocal, abs_div, abs_mul, abs_sub_comm y x]

end Gauge

namespace GapPorts

/-- Uniform upper bound for the pole distance of a bounded speed. -/
def scale (d : ℝ) : ℝ := 4 * d + 10

/-- Lower bound on the transformed speed gap, before discretization. -/
def separation (d : ℝ) : ℝ := (1 / d) / (scale d * (2 * scale d))

theorem separation_pos {d : ℝ} (hd : 1 ≤ d) : 0 < separation d := by
  have : 0 < d := zero_lt_one.trans_le hd
  dsimp [separation, scale]
  positivity

private theorem bounded_den {d β x : ℝ} (hd : 1 ≤ d) (hβ : β ∈ Set.Icc (d + 1) (d + 7))
    (hx : |x| ≤ d) : 1 ≤ |x - β| ∧ |x - β| ≤ scale d := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  rw [abs_of_nonpos (by linarith only [hhi, hβ.1] : x - β ≤ 0)]
  dsimp [scale]
  constructor <;> linarith only [hd, hlo, hhi, hβ.1, hβ.2]

/-- With `x` bounded, a distant `y` has reciprocal speed close to zero.
For a nearer `y`, both denominators in the bracket identity are controlled. -/
private theorem separated_left {d β x y : ℝ} (hd : 1 ≤ d)
    (hx : (Gauge.reciprocal β).den x ≠ 0) (hy : (Gauge.reciprocal β).den y ≠ 0)
    (hxb : |x - β| ≤ scale d) (hxy : 1 / d ≤ |x - y|) :
    separation d ≤ |(Gauge.reciprocal β).act x - (Gauge.reciprocal β).act y| := by
  let K := scale d
  have hK : 1 ≤ K := by dsimp [K, scale]; linarith only [hd]
  have hKpos := zero_lt_one.trans_le hK
  have hxpos : 0 < |x - β| := abs_pos.mpr (by simpa only [Gauge.reciprocal_den] using hx)
  have hypos : 0 < |y - β| := abs_pos.mpr (by simpa only [Gauge.reciprocal_den] using hy)
  by_cases hnear : |y - β| ≤ 2 * K
  · rw [Gauge.abs_reciprocal_sub hx hy]
    exact div_le_div₀ (abs_nonneg _) hxy (mul_pos hxpos hypos)
      (mul_le_mul hxb hnear hypos.le hKpos.le)
  · have hxlarge : 1 / K ≤ |(Gauge.reciprocal β).act x| := by
      rw [Gauge.abs_reciprocal_act]; exact one_div_le_one_div_of_le hxpos hxb
    have hysmall : |(Gauge.reciprocal β).act y| ≤ 1 / (2 * K) := by
      rw [Gauge.abs_reciprocal_act]; exact one_div_le_one_div_of_le (by positivity) (le_of_not_ge hnear)
    calc
      separation d ≤ 1 / (2 * K) := div_le_div₀ zero_le_one
        ((div_le_one (zero_lt_one.trans_le hd)).mpr hd) (by positivity)
        (le_mul_of_one_le_left (by positivity) hK)
      _ = 1 / K - 1 / (2 * K) := by rw [div_mul_eq_div_div_swap]; ring
      _ ≤ |(Gauge.reciprocal β).act x| - |(Gauge.reciprocal β).act y| := sub_le_sub hxlarge hysmall
      _ ≤ _ := abs_sub_abs_le_abs_sub _ _

/-- Counting by heads, with no rounding loss and no finiteness assumption on `R`. -/
theorem exists_large_fiber {R T : Type*} [Fintype T] [Nonempty T] [DecidableEq T]
    (A : Finset R) (key : R → T) :
    ∃ q, A.card ≤ Fintype.card T * (A.filter fun r => key r = q).card := by
  obtain ⟨q, _, hq⟩ := univ.exists_max_image (fun q => (A.filter fun r => key r = q).card) univ_nonempty
  exact ⟨q, by simpa only [card_univ, mul_comm] using
    card_le_mul_card_image_of_maps_to (fun r _ => mem_univ (key r)) _ hq⟩

private theorem exists_exception (p : Fin 4 → Prop) [DecidablePred p] (h : 3 ≤ (univ.filter p).card) :
    ∃ e : Fin 4, ∀ i, i ≠ e → p i := by
  have hc : (univ.filter p)ᶜ.card ≤ 1 := by
    rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨e, he⟩ := card_le_one_iff_subset_singleton.mp hc
  refine ⟨e, fun i hi => ?_⟩
  by_contra hn
  exact hi (mem_singleton.mp (he (mem_compl.mpr fun hm => hn (mem_filter.mp hm).2)))

end GapPorts

namespace FourDiagram

open GapPorts
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

private theorem exists_test_pole {a b : ℝ} (hab : a < b) :
    ∃ β ∈ Set.Ioo a b, ∀ w, (Gauge.reciprocal β).den (D.vel w) ≠ 0 := by
  classical
  obtain ⟨β, hI, hβ⟩ := (Set.Ioo_infinite hab).exists_notMem_finset (univ.image D.vel)
  refine ⟨β, hI, fun w => ?_⟩
  rw [Gauge.reciprocal_den, sub_ne_zero]
  intro he
  exact hβ (he ▸ mem_image_of_mem D.vel (mem_univ w))

/-- A single admissible reciprocal gauge bounds and separates the four
*actual slots* at each retained mark. The factor two is on rows, not on wires. -/
theorem exists_gap_gauge (A : Finset R) {d : ℝ} (hd : 1 ≤ d)
    (hthree : ∀ r ∈ A, 3 ≤ (univ.filter fun i => |D.vel (D.slot r i)| ≤ d).card)
    (hgap : ∀ r ∈ A, ∀ i j, i ≠ j → 1 / d ≤ |D.vel (D.slot r i) - D.vel (D.slot r j)|) :
    ∃ (β : ℝ) (hn : ∀ w, (Gauge.reciprocal β).den (D.vel w) ≠ 0) (B : Finset R),
      B ⊆ A ∧ A.card ≤ 2 * B.card ∧
      (∀ r ∈ B, ∀ i, |(D.gauge (Gauge.reciprocal β) hn).vel (D.slot r i)| ≤ 1) ∧
      ∀ r ∈ B, ∀ i j, i ≠ j → separation d ≤
        |(D.gauge (Gauge.reciprocal β) hn).vel (D.slot r i) -
         (D.gauge (Gauge.reciprocal β) hn).vel (D.slot r j)| := by
  classical
  obtain ⟨β₀, h₀, hn₀⟩ := D.exists_test_pole (show d + 2 < d + 3 by linarith)
  obtain ⟨β₁, h₁, hn₁⟩ := D.exists_test_pole (show d + 6 < d + 7 by linarith)
  let β (b : Bool) := if b then β₁ else β₀
  have bounds (b : Bool) : β b ∈ Set.Icc (d + 1) (d + 7) := by
    cases b <;> constructor <;> dsimp [β] <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2]
  have hn (b : Bool) : ∀ w, (Gauge.reciprocal (β b)).den (D.vel w) ≠ 0 := by
    cases b <;> first | exact hn₀ | exact hn₁
  let x (r : R) (i : Fin 4) := D.vel (D.slot r i)
  have except r (hr : r ∈ A) : ∃ e : Fin 4, ∀ i, i ≠ e → |x r i| ≤ d :=
    exists_exception _ (hthree r hr)
  let safe (b : Bool) (r : R) := ∀ i, 1 ≤ |x r i - β b|
  have cover r (hr : r ∈ A) : safe false r ∨ safe true r := by
    obtain ⟨e, he⟩ := except r hr
    have lift (b : Bool) (h : 1 ≤ |x r e - β b|) : safe b r := by
      intro i
      rcases eq_or_ne i e with rfl | hi
      · exact h
      · exact (bounded_den hd (bounds b) (he i hi)).1
    by_cases h : 1 ≤ |x r e - β₀|
    · exact Or.inl (lift false h)
    · refine Or.inr (lift true ?_)
      change 1 ≤ |x r e - β₁|
      linarith only [(abs_lt.mp (lt_of_not_ge h)).2, h₀.2, h₁.1, neg_le_abs (x r e - β₁)]
  let pick (r : R) := if safe false r then false else true
  have ok r (hr : r ∈ A) : safe (pick r) r := by
    dsimp only [pick]; split <;> rename_i h
    · exact h
    · exact (cover r hr).resolve_left h
  obtain ⟨b, hcard⟩ := exists_large_fiber A pick
  let B := A.filter fun r => pick r = b
  have sub : B ⊆ A := filter_subset _ _
  refine ⟨β b, hn b, B, sub, by simpa only [Fintype.card_bool] using hcard, ?_, ?_⟩
  · intro r hr i
    have hh : safe b r := (mem_filter.mp hr).2 ▸ ok r (sub hr)
    change |(Gauge.reciprocal (β b)).act (x r i)| ≤ 1
    rw [Gauge.abs_reciprocal_act]
    exact (div_le_one (zero_lt_one.trans_le (hh i))).mpr (hh i)
  · intro r hr i j hij
    obtain ⟨e, he⟩ := except r (sub hr)
    have sep (a c : Fin 4) (ha : a ≠ e) (hac : a ≠ c) :=
      separated_left hd (hn b (D.slot r a)) (hn b (D.slot r c))
        (bounded_den hd (bounds b) (he a ha)).2 (hgap r (sub hr) a c hac)
    by_cases hi : i = e
    · rw [abs_sub_comm]; exact sep j i (hi ▸ hij.symm) hij.symm
    · exact sep i j hi hij

end FourDiagram
end
end E101
