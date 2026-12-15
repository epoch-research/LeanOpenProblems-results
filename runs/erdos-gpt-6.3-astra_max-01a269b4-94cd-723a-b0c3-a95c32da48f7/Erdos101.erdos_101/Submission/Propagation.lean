import Submission.Templates

/-!
# A simultaneous majority principle

If a binary test on wires is nearly constant on every good window, there are few
bichromatic crossings in their interiors. On bad windows use the entire crossing cost.
A maximal inequality gives regular centers with small averaged bad cost at all scales.
Double counting controls the number of bichromatic pairs in every larger aperture
there. Comparison across scales and centers forces agreement, for every such test.
-/

/- Propagation of nearly monochromatic tests by counting crossings. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

abbrev Paint := Wire → Prop

def Near (L : Finset Wire) (f : Paint) (b : Prop) (r : ℝ) :=
  ((L.filter fun l => f l ≠ b).card:ℝ) ≤ r

/-- A deterministic property of a family of local windows. The binary test
is arbitrary and need not be measurable or translation invariant. -/
def Agree (W : Z → Finset Wire) (G H : Set Z) (r : ℝ) :=
  ∀ f : Paint, (∀ i ∈ G, ∃ b : Prop, Near (W i) f b r) →
    ∀ i ∈ H, ∀ j ∈ H, ∀ a b : Prop, Near (W i) f a r → Near (W j) f b r → a = b

/-- Ordered pairs of opposing colors and different slots. -/
def clashes (L : Finset Wire) (f : Paint) :=
  (L ×ˢ L).filter fun p => p.1.k ≠ p.2.k ∧ f p.1 ≠ f p.2

/-- Lattice site nearest the crossing. -/
def crossing (g : ℝ) (p : Wire × Wire) : Z :=
  let y := meet g p.1.deck p.2.deck
  (round y.1,round y.2)

def SpanLemma := ∀ (g : ℝ), 0 < g → ∃ A : ℕ, 1 ≤ A ∧
  ∀ {x : Scene g}, x.Fine → ∀ i n, 0 < n → ∀ f : Paint, ∀ p ∈ clashes (x.sight i n) f,
    crossing g p ∈ sqAt i (A*n)

def InsideLemma := ∀ {g : ℝ}, 0 < g → ∀ {x : Scene g}, x.Fine →
  ∀ L : Finset Wire, (L:Set Wire) ⊆ x.lines → ∀ f i n, 0 < n →
    (clashes L f).filter (fun p => crossing g p ∈ sqAt i n) ⊆ clashes (x.sight i n) f

def DebitLemma := ∀ {g : ℝ}, 0 < g → ∀ {x : Scene g}, x.Fine →
  ∀ L : Finset Wire, (L:Set Wire) ⊆ x.lines → ∀ f i n,
    (((clashes L f).filter (fun p => crossing g p ∈ sqAt i n)).card:ℝ) ≤
      8 * (sq n).card * ((Scene.act g).avg n Scene.debit ((Scene.act g).shift i x))

def ClashUpper := ∀ {L : Finset Wire} {f : Paint} {b : Prop} {r : ℝ},
  Near L f b r → ((clashes L f).card:ℝ) ≤ 2*r*L.card

def ClashLower := ∀ {L : Finset Wire} {f : Paint} {r : ℝ},
  0 < r → Plenty L r → ((clashes L f).card:ℝ) < (r/8)^2 → ∃ b, Near L f b (r/4)

def DoubleLemma := ∀ {ι : Type} (E : Finset ι) (pos : ι → Z) (i : Z) (m n A : ℕ),
    m ≤ n → (∀ p ∈ E, pos p ∈ sqAt i (A*n)) → ∀ w : Z → ℝ, (∀ j, 0 ≤ w j) →
    (∀ j, ((E.filter (fun p => pos p ∈ sqAt j m)).card : ℝ) ≤ (sq m).card * w j) →
    (E.card:ℝ) ≤ ∑ j ∈ sqAt i ((A+1)*n), w j

namespace Scene
variable {g : ℝ}

def centers (x : Scene g) (E : Set (Scene g)) := {i | (act g).shift i x ∈ E}

def badBill (m : ℕ) (G : Set (Scene g)) := Gᶜ.indicator ((act g).avg m debit)

def Modest (m : ℕ) (G : Set (Scene g)) (τ : ℝ) (x : Scene g) :=
  ∀ n, |(act g).avg n (badBill m G) x| ≤ τ

def ModestLemma := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ →
  ∀ τ η : ℝ, 0 < τ → 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop,
    ∀ G, High μ ρ G → High μ η {x | Modest m G τ x}

def ReachLemma := ∀ {g : ℝ}, 0 < g → ∀ c C : ℝ, 0 < c → 1 ≤ C →
    ∃ η : ℝ, 0 < η ∧ η ≤ c/4 ∧ ∀ (m : ℕ), 0 < m →
    ∀ (x : Scene g), x.Fine → ∀ (G : Set (Scene g)) (f : Paint),
    (∀ i ∈ x.centers G, ((x.sight i m).card:ℝ) ≤ C*m ∧
      ∃ b : Prop, Near (x.sight i m) f b (η*m)) →
    ∀ i, Modest m G η ((act g).shift i x) → ∀ n ≥ m,
      ((clashes (x.sight i n) f).card:ℝ) < (c*n/8)^2

def AgreeLemma := ∀ {g : ℝ} {x : Scene g}, x.Fine →
  ∀ {c η : ℝ}, 0 < c → η ≤ c/4 → ∀ {m : ℕ}, 0 < m →
  ∀ (G H : Set Z), (∀ i ∈ H, ∀ n ≥ m, Plenty (x.sight i n) (c*n)) →
  (∀ f : Paint, (∀ i ∈ G, ∃ b : Prop, Near (x.sight i m) f b (η*m)) →
    ∀ i ∈ H, ∀ n ≥ m, ((clashes (x.sight i n) f).card:ℝ) < (c*n/8)^2) →
  Agree (fun i => x.sight i m) G H (η*m)

end Scene
end
end Four

/- Compare the location of a rounded crossing with the apertures containing
its two wires. -/
namespace Four
noncomputable section
open Finset

lemma round_near (g : ℝ) (p : Wire × Wire) :
    ‖meet g p.1.deck p.2.deck - up (crossing g p)‖ ≤ 1/2 := by
  let y := meet g p.1.deck p.2.deck
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_sub_round y.1) (abs_sub_round y.2)

/-- The lower bound on relative speed controls the meeting time, and the
unit velocity bound then controls the second coordinate. -/
private lemma meet_span {g : ℝ} (hg : 0 < g) (s t : Deck) {n : ℕ}
    (hs : |s.2| ≤ 4*n) (ht : |t.2| ≤ 4*n) :
    ‖meet g s t‖ ≤ (4 + 8 / min g 1) * n := by
  have ha : |(meet g s t).1| ≤ 8 / min g 1 * n := by
    change |(s.2 - t.2) / speed g s.1 t.1| ≤ _
    rw [abs_div, div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ (lt_min hg zero_lt_one) (speed_gap hg _ _)
    linarith only [abs_sub s.2 t.2, hs, ht]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  refine max_le (ha.trans (le_add_of_nonneg_left (by positivity))) ?_
  change |s.2 + (meet g s t).1 * s.1.v| ≤ _
  refine (abs_add_le _ _).trans (add_le_add hs ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) s.1.bound).trans ha

theorem spanLemma : SpanLemma := by
  intro g hg
  obtain ⟨A, hA⟩ := exists_nat_ge (5 + 8 / min g 1)
  have hA' : (1 : ℝ) ≤ A := by
    linarith only [hA, show 0 ≤ 8 / min g 1 by positivity]
  refine ⟨A, by exact_mod_cast hA', ?_⟩
  intro x hx i n hn f p hp
  obtain ⟨hp, hk, _⟩ := mem_filter.mp hp
  obtain ⟨hl, hm⟩ := mem_product.mp hp
  obtain ⟨hl, hs⟩ := hx.sight_mem.mp hl
  obtain ⟨hm, ht⟩ := hx.sight_mem.mp hm
  have hy := meet_span hg (p.1.move i).deck (p.2.move i).deck hs ht
  rw [x.meet_shift hg hl hm hk i] at hy
  rw [mem_sqAt, mem_sq, ← up_norm, up_sub, Nat.cast_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (meet g p.1.deck p.2.deck) _).trans ?_
  rw [norm_sub_rev (up (crossing g p))]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [round_near g p, hy, hn', mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg n)]

/-- The offset of a wire at `q` is controlled by the distance to any
point `p` on the wire. -/
private lemma off_of_hits {l : Wire} {p q : P} (h : Hits l.pt p) :
    |l.off q| ≤ 2 * ‖p - q‖ := by
  change p.2 = l.b + p.1 * l.v at h
  have he : l.off q = (p - q).2 - (p - q).1 * l.v := by
    simp only [Wire.off, Prod.fst_sub, Prod.snd_sub, h]
    ring
  rw [he, two_mul]
  refine (abs_sub _ _).trans (add_le_add (norm_snd_le (p - q)) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) l.hue.bound).trans (norm_fst_le (p - q))

theorem insideLemma : InsideLemma := by
  intro g hg x hx L hL f i n hn p hp
  obtain ⟨hp, hs⟩ := mem_filter.mp hp
  obtain ⟨hp, hc⟩ := mem_filter.mp hp
  obtain ⟨hl, hm⟩ := mem_product.mp hp
  obtain ⟨hpl, hpm⟩ := x.meet_eq hg (hL hl) (hL hm) hc.1
  rw [mem_sqAt, mem_sq, ← up_norm, up_sub] at hs
  have hy : ‖meet g p.1.deck p.2.deck - up i‖ ≤ 1/2 + n :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (round_near g p) hs)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 2 * ‖meet g p.1.deck p.2.deck - up i‖ ≤ 4*n := by linarith only [hy, hn']
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨hx.sight_mem.mpr ⟨hL hl, (off_of_hits hpl).trans hb⟩,
     hx.sight_mem.mpr ⟨hL hm, (off_of_hits hpm).trans hb⟩⟩, hc⟩

end
end Four

/- Counting clashes by the debit at the lattice sites nearest their crossings. -/
namespace Four
noncomputable section
open Finset

private lemma debit_min {g : ℝ} (hg : 0 < g) {l m : Wire} (hk : l.k ≠ m.k)
    {y : P} (hy : ‖y‖ ≤ 1/2) : 1/8 ≤ lamp y * toll g l.hue m.hue := by
  have ht (b : ℝ) (hb : |b| ≤ 1/2) : 1/2 ≤ tent b := by
    apply le_max_of_le_right
    linarith only [hb]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hy
  have htoll : 1/2 ≤ toll g l.hue m.hue := by
    have hm : mask l.hue m.hue = 1 := if_neg hk
    rw [toll, hm]
    exact one_div_le_one_div_of_le (abs_pos.mpr (speed_ne hg _ _)) (speed_le ..)
  calc
    (1:ℝ)/8 = (1/2 * (1/2)) * (1/2) := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul (ht _ hy.1) (ht _ hy.2) (by norm_num) (tent_nn _))
      htoll (by norm_num) (lamp_nn _)

/-- All clashes assigned to a site can be charged in a single common window. -/
private lemma debit_site {g : ℝ} (hg : 0 < g) {x : Scene g} (hx : x.Fine)
    {L : Finset Wire} (hL : (L : Set Wire) ⊆ x.lines) (f : Paint) (j : Z)
    (hr : ∀ p : Wire × Wire, ‖meet g p.1.deck p.2.deck - up (crossing g p)‖ ≤ 1/2) :
    (((clashes L f).filter fun p => crossing g p = j).card : ℝ) ≤
      8 * Scene.debit ((Scene.act g).shift j x) := by
  obtain ⟨B, hB⟩ := (L.finite_toSet.image (fun l : Wire => |l.b|)).bddAbove
  let R := max (2*‖j‖+2) B
  have hwin : L ⊆ x.win R := fun l hl =>
    hx.mem.mpr ⟨hL hl, le_max_of_le_right (hB ⟨l, hl, rfl⟩)⟩
  let S := (clashes L f).filter fun p => crossing g p = j
  have hS : S ⊆ x.win R ×ˢ x.win R :=
    (filter_subset ..).trans ((filter_subset ..).trans (product_subset_product hwin hwin))
  let w (p : Wire × Wire) := lamp (meet g p.1.deck p.2.deck - up j) * toll g p.1.hue p.2.hue
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 8)]
  calc
    (S.card : ℝ)/8 = ∑ _p ∈ S, (1/8 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ p ∈ S, w p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hc, hj⟩ := mem_filter.mp hp
      refine debit_min hg (mem_filter.mp hc).2.1 ?_
      rw [← hj]
      exact hr p
    _ ≤ ∑ p ∈ x.win R ×ˢ x.win R, w p :=
      sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => mul_nonneg (lamp_nn _) (toll_nn ..)
    _ = Scene.debit ((Scene.act g).shift j x) := by
      rw [Scene.debit, hx.pairs_shift hg (fun _ => 1) j R (le_max_left ..), ← sum_product']
      simp only [w, mul_one]

theorem debitLemma (hr : ∀ (g : ℝ) (p : Wire × Wire),
    ‖meet g p.1.deck p.2.deck - up (crossing g p)‖ ≤ 1/2) : DebitLemma := by
  intro g hg x hx L hL f i n
  rw [← sum_card_fiberwise_eq_card_filter (clashes L f) (sqAt i n) (crossing g), Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ sqAt i n, 8 * Scene.debit ((Scene.act g).shift j x) :=
      sum_le_sum fun j _ => debit_site hg hx hL f j (hr g)
    _ = _ := by
      rw [← mul_sum, sqAt, sum_map, Act.avg, mul_assoc,
        mul_div_cancel₀ _ (Nat.cast_pos.mpr (sq_card_pos n)).ne']
      change 8 * (∑ j ∈ sq n, Scene.debit ((Scene.act g).shift (j+i) x)) = _
      simp only [(Scene.act g).add]

end
end Four

/- Control of the debit contributed by exceptional centers. -/
namespace Four.Scene
noncomputable section
open Filter MeasureTheory

/-- Choose the exceptional probability before the scale: the mean debit on the
exceptional set is small, and the L¹ error is independent of that set. -/
private lemma badBill_small {g : ℝ} {d : ℕ} {μ : Law g} (h : Cloud d μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop, ∀ G, High μ ρ G →
      Integrable (badBill m G) (μ : Measure (Scene g)) ∧
      (∫ x, |badBill m G x| ∂(μ : Measure (Scene g))) < ε := by
  have hi : Integrable debit (μ : Measure (Scene g)) :=
    (product h.pos h.ext h.best.spend (fun _ => 1) continuous_const).1
  let B := ∫ x, debit x ∂(μ : Measure (Scene g))
  obtain ⟨ρ, hρ, hρB⟩ := exists_pos_mul_lt (half_pos hε) |B|
  rw [mul_comm] at hρB
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [((act g).avg_L1 h.ext hi).eventually_lt_const (half_pos hε)] with m hm
  intro G hG
  let A := (act g).avg m debit
  have ha := (act g).integrable_avg m h.ext.1 hi
  have hb : Integrable (badBill m G) (μ : Measure (Scene g)) := ha.indicator hG.1.compl
  have hd : Integrable (fun x => |A x - B|) (μ : Measure (Scene g)) :=
    (ha.sub (integrable_const B)).abs
  have hc : Integrable (Gᶜ.indicator (fun _ => |B|)) (μ : Measure (Scene g)) :=
    (integrable_const _).indicator hG.1.compl
  refine ⟨hb, ?_⟩
  calc
    _ ≤ ∫ x, |A x - B| + Gᶜ.indicator (fun _ => |B|) x ∂(μ : Measure (Scene g)) := by
      refine integral_mono hb.abs (hd.add hc) ?_
      intro x
      by_cases hx : x ∈ Gᶜ
      · simp only [badBill, Set.indicator_of_mem hx]
        simpa only [sub_add_cancel] using abs_add_le (A x - B) B
      · simp only [badBill, Set.indicator_of_notMem hx, abs_zero, add_zero, abs_nonneg]
    _ = (∫ x, |A x - B| ∂(μ : Measure (Scene g))) + (μ : Measure (Scene g)).real Gᶜ * |B| := by
      rw [integral_add hd hc, integral_indicator_const _ hG.1.compl, smul_eq_mul]
    _ < ε / 2 + ε / 2 := add_lt_add hm
      ((mul_le_mul_of_nonneg_right hG.2.le (abs_nonneg B)).trans_lt hρB)
    _ = ε := add_halves ε

/-- With high probability the exceptional debit is small at every averaging radius. -/
theorem modestLemma : ModestLemma := by
  intro g d μ h τ η hτ hη
  obtain ⟨ρ, hρ, hsmall⟩ := badBill_small h (show 0 < τ * η / 100 by positivity)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hsmall] with m hm
  intro G hG
  obtain ⟨hi, hL⟩ := hm G hG
  have hd : Measurable (debit (g := g)) := (pairsMeasure h.pos 1).1
  have hb : Measurable (badBill m G) := ((act g).measurable_avg m hd).indicator hG.1.compl
  constructor
  · simp only [Modest, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_le ((act g).measurable_avg n hb).abs measurable_const
  · have he : {x | Modest m G τ x}ᶜ = {x | ∃ n, τ < |(act g).avg n (badBill m G) x|} := by
      ext x
      simp [Modest]
    rw [he]
    refine lt_of_mul_lt_mul_left (((act g).maximal_est h.ext.1 hi hb hτ).trans_lt ?_) hτ.le
    linarith only [hL]

end
end Four.Scene

/- Counting clashes and propagating a nearly constant test across windows. -/
namespace Four
noncomputable section
open Finset

private lemma card_cover {α : Type*} [DecidableEq α] {A B C : Finset α}
    (h : A ⊆ B ∪ C) : (A.card : ℝ) ≤ (B.card : ℝ) + C.card := by
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

theorem clashUpper : ClashUpper := by
  classical
  intro L f b r h
  let D := L.filter fun l => f l ≠ b
  change (D.card : ℝ) ≤ r at h
  have hsub : clashes L f ⊆ (D ×ˢ L) ∪ (L ×ˢ D) := by
    intro p hp
    obtain ⟨hp, _, hne⟩ := mem_filter.mp hp
    obtain ⟨hl, hm⟩ := mem_product.mp hp
    by_cases hb : f p.1 = b
    · have hd : p.2 ∈ D := mem_filter.mpr ⟨hm, fun e => hne (hb.trans e.symm)⟩
      exact mem_union_right _ (mem_product.mpr ⟨hl, hd⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hl, hb⟩, hm⟩)
  have hc := card_cover hsub
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul] at hc
  calc
    _ ≤ _ := hc
    _ = 2 * (D.card : ℝ) * L.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
      (by positivity)

private def slotColor (L : Finset Wire) (f : Paint) (k : Slot) (b : Prop) :=
  L.filter fun l => l.k = k ∧ f l = b

private def outsideMinority (L : Finset Wire) (f : Paint) (k : Slot) (b : Prop) :=
  L.filter fun l => l.k ≠ k ∧ f l ≠ b

private lemma slot_majority {L : Finset Wire} {r : ℝ} (hL : Plenty L r) (f : Paint) (k : Slot) :
    ∃ b : Prop, r / 2 ≤ ((slotColor L f k b).card : ℝ) := by
  classical
  let S := L.filter fun l => l.k = k
  have hS : r ≤ (S.card : ℝ) := hL k
  have hp : ((slotColor L f k True).card : ℝ) + (slotColor L f k False).card = S.card := by
    have h : (slotColor L f k True).card + (slotColor L f k False).card = S.card := by
      simpa [slotColor, S, filter_filter] using card_filter_add_card_filter_not (s := S) f
    exact_mod_cast h
  by_cases ht : r / 2 ≤ ((slotColor L f k True).card : ℝ)
  · exact ⟨True, ht⟩
  · exact ⟨False, by linarith only [hp, ht, hS]⟩

/-- A color abundant in one slot faces few opponents in all other slots combined. -/
private lemma few_outside {L : Finset Wire} {f : Paint} {r : ℝ} {k : Slot} {b : Prop}
    (hr : 0 < r) (hfew : ((clashes L f).card : ℝ) < (r/8)^2)
    (h : r / 2 ≤ ((slotColor L f k b).card : ℝ)) :
    ((outsideMinority L f k b).card : ℝ) < r / 8 := by
  have hsub : slotColor L f k b ×ˢ outsideMinority L f k b ⊆ clashes L f := by
    intro p hp
    obtain ⟨hl, hm⟩ := mem_product.mp hp
    obtain ⟨hl, hk, hb⟩ := mem_filter.mp hl
    obtain ⟨hm, hk', hb'⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hl, hm⟩,
      fun e => hk' (e.symm.trans hk), fun e => hb' (e.symm.trans hb)⟩
  have hc := card_le_card hsub
  rw [card_product] at hc
  by_contra! hmany
  have h' : r / 8 ≤ ((slotColor L f k b).card : ℝ) := by linarith only [h, hr]
  have hprod := mul_le_mul h' hmany (by positivity) (by positivity)
  rw [← pow_two] at hprod
  exact hfew.not_ge (hprod.trans (by exact_mod_cast hc))

theorem clashLower : ClashLower := by
  classical
  intro L f r hr hL hfew
  obtain ⟨b, h0⟩ := slot_majority hL f 0
  have hm0 := few_outside hr hfew h0
  -- The same color is abundant in slot 1, so it controls the opponents in slot 0 too.
  have h1 : r / 2 ≤ ((slotColor L f 1 b).card : ℝ) := by
    have hsub : (L.filter fun l => l.k = 1) ⊆ slotColor L f 1 b ∪ outsideMinority L f 0 b := by
      intro l hl
      obtain ⟨hl, hk⟩ := mem_filter.mp hl
      by_cases hb : f l = b
      · exact mem_union_left _ (mem_filter.mpr ⟨hl, hk, hb⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hl, by simp [hk], hb⟩)
    linarith only [hr, hL 1, card_cover hsub, hm0]
  have hm1 := few_outside hr hfew h1
  have hsub : (L.filter fun l => f l ≠ b) ⊆ outsideMinority L f 0 b ∪ outsideMinority L f 1 b := by
    intro l hl
    obtain ⟨hl, hb⟩ := mem_filter.mp hl
    by_cases hk : l.k = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨hl, by simp [hk], hb⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hl, hk, hb⟩)
  refine ⟨b, ?_⟩
  unfold Near
  linarith only [card_cover hsub, hm0, hm1]

/-- If the colors differ, their two exceptional sets cover the smaller window. -/
private lemma near_eq_of_subset {L M : Finset Wire} {f : Paint} {a b : Prop}
    {c : ℝ} {n N : ℕ} (hc : 0 < c) (hn : 0 < n) (hN : N ≤ 2*n)
    (hL : Plenty L (c*n)) (hsub : L ⊆ M)
    (ha : Near L f a (c*n/4)) (hb : Near M f b (c*N/4)) : a = b := by
  classical
  by_contra hne
  have hcov : L ⊆ (L.filter fun l => f l ≠ a) ∪ (M.filter fun l => f l ≠ b) := by
    intro l hl
    by_cases he : f l = a
    · exact mem_union_right _ (mem_filter.mpr ⟨hsub hl, fun e => hne (he.symm.trans e)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hl, he⟩)
  have hsize : c * n ≤ (L.card : ℝ) := by
    refine (hL 0).trans ?_
    exact_mod_cast card_filter_le L (fun l => l.k = 0)
  have hpos : 0 < c * n := mul_pos hc (Nat.cast_pos.mpr hn)
  have hbound : c * N ≤ 2 * (c * n) := by
    rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN) hc.le
  unfold Near at ha hb
  linarith only [card_cover hcov, ha, hb, hsize, hpos, hbound]

namespace Scene

/-- Moving the center by distance `d` changes the offset by at most `2*d`. -/
private lemma sight_subset {g : ℝ} {x : Scene g} (hx : x.Fine) {i j : Z} {n N : ℕ}
    (hd : 4 * (n : ℝ) + 2 * ‖up j - up i‖ ≤ 4 * N) :
    x.sight i n ⊆ x.sight j N := by
  intro l hl
  obtain ⟨hl, hb⟩ := hx.sight_mem.mp hl
  refine hx.sight_mem.mpr ⟨hl, ?_⟩
  have he : l.off (up j) = l.off (up i) + ((up j - up i).1 * l.v - (up j - up i).2) := by
    simp only [Wire.off, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hb ?_).trans hd)
  rw [two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (norm_snd_le (up j - up i)))
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) l.hue.bound).trans (norm_fst_le (up j - up i))

theorem agreeLemma : AgreeLemma := by
  intro g x hx c η hc hη m hm G H hplenty hfew f hf i hi j hj a b ha hb
  -- Increase the scale one step at a time without changing the color.
  have extend : ∀ t ∈ H, ∀ q : Prop, Near (x.sight t m) f q (η*m) →
      ∀ n ≥ m, Near (x.sight t n) f q (c*n/4) := by
    intro t ht q hq n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      rw [div_mul_eq_mul_div] at h
      unfold Near at hq ⊢
      exact hq.trans h
    | succ n hn ih =>
      have hn' : m ≤ n + 1 := Nat.le_succ_of_le hn
      have hp : 0 < c * ((n + 1 : ℕ) : ℝ) := mul_pos hc (Nat.cast_pos.mpr (hm.trans_le hn'))
      obtain ⟨q', hq'⟩ := clashLower hp (hplenty t ht _ hn') (hfew f hf t ht _ hn')
      have hsub : x.sight t n ⊆ x.sight t (n+1) := sight_subset hx (by
        rw [sub_self, norm_zero, Nat.cast_add, Nat.cast_one]
        linarith)
      have he := near_eq_of_subset hc (hm.trans_le hn) (show n + 1 ≤ 2*n by omega)
        (hplenty t ht n hn) hsub ih hq'
      rw [he]
      exact hq'
  -- At a sufficiently large scale, doubling absorbs the distance between the centers.
  obtain ⟨n, hn⟩ := exists_nat_ge (max (m : ℝ) ‖up j - up i‖)
  obtain ⟨hn, hd⟩ := max_le_iff.mp hn
  have hmn : m ≤ n := by exact_mod_cast hn
  have hsub : x.sight i n ⊆ x.sight j (2*n) := sight_subset hx (by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hd, norm_nonneg (up j - up i)])
  exact near_eq_of_subset hc (hm.trans_le hmn) le_rfl (hplenty i hi n hmn) hsub
    (extend i hi a ha n hmn) (extend j hj b hb (2*n) (by omega))

end Scene
end
end Four

/- Count each crossing in all the small squares containing it, then control
those squares by near constancy or the exceptional debit. -/
namespace Four
noncomputable section
open Finset

/-- Each point contributes to exactly `(sq m).card` of the local counts. -/
theorem doubleLemma : DoubleLemma := by
  intro ι E pos i m n A hmn hpos w _ hlocal
  let J := sqAt i ((A + 1) * n)
  have hcenters (p : ι) (hp : p ∈ E) :
      J.filter (fun j => pos p ∈ sqAt j m) = sqAt (pos p) m := by
    ext j
    have hrev : pos p ∈ sqAt j m ↔ j ∈ sqAt (pos p) m := by
      rw [mem_sqAt, mem_sq, norm_sub_rev, mem_sqAt, mem_sq]
    rw [mem_filter, hrev]
    refine ⟨fun h => h.2, fun hj => ⟨?_, hj⟩⟩
    have hj' := (mem_sq.mp (mem_sqAt.mp hj)).trans (Nat.cast_le.mpr hmn)
    have hp' := mem_sq.mp (mem_sqAt.mp (hpos p hp))
    rw [show J = sqAt i (n + A * n) by simp [J, add_mul, add_comm],
      mem_sqAt, mem_sq, Nat.cast_add]
    exact (norm_sub_le_norm_sub_add_norm_sub j (pos p) i).trans (add_le_add hj' hp')
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (sq_card_pos m) : (0 : ℝ) < _)
  calc
    _ = ∑ p ∈ E, ((sq m).card : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ p ∈ E, ∑ j ∈ J, if pos p ∈ sqAt j m then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [sum_boole, hcenters p hp, sqAt_card]
    _ ≤ ∑ j ∈ J, (sq m).card * w j := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [sum_boole]
      exact hlocal j
    _ = _ := by rw [← mul_sum, mul_comm]

namespace Scene

/-- The sum of the exceptional part of the weights is controlled on the
translated square at precisely the scale appearing in the double count. -/
private lemma modest_weights {g η : ℝ} {x : Scene g} {G : Set (Scene g)} {m : ℕ} {i : Z}
    (h : Modest m G η ((act g).shift i x)) (N : ℕ) (C : ℝ) :
    ∑ j ∈ sqAt i N, (2 * η * C + 8 * badBill m G ((act g).shift j x)) ≤
      (2 * C + 8) * η * (sq N).card := by
  have hav := (le_abs_self _).trans (h N)
  rw [Act.avg, div_le_iff₀ (Nat.cast_pos.mpr (sq_card_pos N))] at hav
  have hsum : ∑ j ∈ sqAt i N, badBill m G ((act g).shift j x) ≤ η * (sq N).card := by
    rw [sqAt, sum_map]
    change ∑ j ∈ sq N, badBill m G ((act g).shift (j + i) x) ≤ _
    simpa only [(act g).add] using hav
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sqAt_card, ← mul_sum]
  linarith only [hsum]

private lemma outer_sq_area (A : ℕ) {n : ℕ} (hn : 0 < n) :
    ((sq ((A + 1) * n)).card : ℝ) ≤ (2 * ((A : ℝ) + 1) + 1)^2 * (n : ℝ)^2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sq_card, ← mul_pow]
  push_cast
  gcongr
  linarith only [hn']

/-- A local near-constancy test and a uniform exceptional-debit budget
control the number of clashes at every larger scale. -/
theorem reachLemma (hs : SpanLemma) (hi : InsideLemma) (hd : DebitLemma) (hu : ClashUpper) :
    ReachLemma := by
  intro g hg c C hc hC
  obtain ⟨A, _, hspan⟩ := hs g hg
  have hC' : 0 < C := zero_lt_one.trans_le hC
  let K := (2 * C + 8) * (2 * ((A : ℝ) + 1) + 1)^2
  obtain ⟨δ, hδ, hδK⟩ := exists_pos_mul_lt (show 0 < (c / 8)^2 by positivity) K
  let η := min (c / 4) δ
  have hη : 0 < η := lt_min (by positivity) hδ
  have hsmall : K * η < (c / 8)^2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (show 0 ≤ K by unfold K; positivity)).trans_lt hδK
  refine ⟨η, hη, min_le_left _ _, ?_⟩
  intro m hm x hx G f hgood i hmod n hmn
  have hn := hm.trans_le hmn
  let L := x.sight i n
  have hL : (L : Set Wire) ⊆ x.lines := fun _ hl => (hx.sight_mem.mp hl).1
  let w (j : Z) := 2 * η * C + 8 * badBill m G ((act g).shift j x)
  have hbill (j : Z) : 0 ≤ badBill m G ((act g).shift j x) := by
    unfold badBill
    refine Set.indicator_nonneg (fun y _ => ?_) _
    rw [Act.avg]
    exact div_nonneg (sum_nonneg fun _ _ => (pairsMeasure hg 1).2.1 _) (by positivity)
  have hw (j : Z) : 0 ≤ w j := by
    have := hbill j
    unfold w
    positivity
  refine (doubleLemma (clashes L f) (crossing g) i m n A hmn (hspan hx i n hn f) w hw ?_).trans_lt ?_
  · intro j
    unfold w
    by_cases hj : j ∈ x.centers G
    · obtain ⟨hsize, b, hnear⟩ := hgood j hj
      have harea : (m : ℝ)^2 ≤ (sq m).card := by
        rw [sq_card]
        exact_mod_cast Nat.pow_le_pow_left (show m ≤ 2 * m + 1 by omega) 2
      calc
        _ ≤ ((clashes (x.sight j m) f).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card (hi hg hx L hL f j m hm))
        _ ≤ 2 * (η * m) * (x.sight j m).card := hu hnear
        _ ≤ 2 * (η * m) * (C * m) := mul_le_mul_of_nonneg_left hsize (by positivity)
        _ = (m : ℝ)^2 * (2 * η * C) := by ring
        _ ≤ _ := mul_le_mul harea (le_add_of_nonneg_right
          (mul_nonneg (by norm_num) (hbill j))) (by positivity) (by positivity)
    · have hout : (act g).shift j x ∈ Gᶜ := hj
      rw [badBill, Set.indicator_of_mem hout]
      calc
        _ ≤ _ := hd hg hx L hL f j m
        _ = (sq m).card * (8 * (act g).avg m debit ((act g).shift j x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · calc
      _ ≤ (2 * C + 8) * η * (sq ((A + 1) * n)).card := modest_weights hmod _ C
      _ ≤ (2 * C + 8) * η * ((2 * ((A : ℝ) + 1) + 1)^2 * (n : ℝ)^2) :=
        mul_le_mul_of_nonneg_left (outer_sq_area A hn) (by positivity)
      _ = K * η * (n : ℝ)^2 := by unfold K; ring
      _ < (c / 8)^2 * (n : ℝ)^2 := mul_lt_mul_of_pos_right hsmall (by positivity)
      _ = (c * n / 8)^2 := by ring

end Scene
end
end Four

/- Good and regular windows: hypotheses for arithmetic gluing. -/
namespace Four
noncomputable section
open Finset Filter Topology MeasureTheory

structure Board (d : ℕ) (K : FieldR) (A : Finset ℝ) (ρ : ℝ)
    (W : Z → Finset Wire) (G H : Set Z) : Prop where
  nn : 0 ≤ ρ
  sub : H ⊆ G
  light : ∀ i ∈ G, Sparse (pointLift d) (W i) ρ
  wide : ∀ i ∈ G, dim d * ρ < ((W i).card:ℝ)
  code : ∀ i ∈ G, Code K (pointLift d) (W i) A
  agree : Agree W G H ((dim d + 2)*ρ)

/-- A common chart, with representatives on all points belonging to it. -/
structure Grounded (d : ℕ) (K : FieldR) (A : Finset ℝ) (ρ : ℝ)
    (W : Z → Finset Wire) (G H : Set Z) (T : Coord (Ext d)) (w : Wire → KV K (Ext d)) : Prop where
  base : ∃ i ∈ H, ∀ l ∈ W i, Based A (w l)
  written : ∀ i ∈ H, Coded (pointLift d) (W i) T w
  split : ∀ i ∈ G, Coded (pointLift d) (W i) T w ∨
    (((W i).filter fun l => w l ≠ 0).card:ℝ) ≤ dim d * ρ

def CodeLemma := ∀ {d : ℕ} {K : FieldR} {A : Finset ℝ} {L : Finset Wire},
    ↑A ⊆ (↑K : Set ℝ) → Written (pts d L) ↑A → Code K (pointLift d) L A

def GroundLemma := ∀ {d : ℕ} {K : FieldR} {A : Finset ℝ} {ρ : ℝ}
    {W : Z → Finset Wire} {G H : Set Z}, Board d K A ρ W G H → H.Nonempty →
      ∃ T w, Grounded d K A ρ W G H T w

namespace Scene

theorem reach : ReachLemma := reachLemma spanLemma insideLemma (debitLemma round_near) clashUpper

def BoardLemma := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ →
  ∃ (K : FieldR) (A : Finset ℝ) (ρ : ℝ) (m : ℕ) (G H : Set (Scene g)),
    NumberField K ∧ 0 < m ∧ High μ (density μ / 2) H ∧
    ∀ x : Scene g, x.Fine → Board d K A ρ (fun i => x.sight i m) (x.centers G) (x.centers H)
end Scene
end
end Four
