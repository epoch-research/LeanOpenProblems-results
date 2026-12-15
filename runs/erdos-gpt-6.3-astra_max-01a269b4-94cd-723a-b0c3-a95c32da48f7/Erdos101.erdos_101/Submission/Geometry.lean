import FormalConjecturesUtil

/-!
# Four ordered families of dual lines

We use coordinates `(t,x)`, with a line parametrized by its velocity and intercept.
A `Table` marks some of the simultaneous meetings of four lines. In `DenseRaw`,
`DenseBands` and `DenseSpaced` the parameter `n` bounds the size of **each** of the
families. The implications between these three statements need not preserve the density.

Ranks record the number of lines in each family below an event, including the incident
line itself. Two ranks determine a marked event. The order of velocities constrains the
other two rank differences if the first two have opposite signs.
-/

/- Basic notation for the four-line argument. Coordinates in the dual plane are
(t,x); a line (v,b) has equation x=b+tv. -/
namespace Four

noncomputable section
open Finset
abbrev P := ℝ × ℝ
abbrev Z := ℤ × ℤ
abbrev Slot := Fin 4

def Hits (l p : P) : Prop := p.2 = l.2 + p.1 * l.1

open scoped Classical in
def Clean (L : Finset P) : Prop :=
  Set.InjOn Prod.fst (L : Set P) ∧ ∀ p, (L.filter (Hits · p)).card ≤ 4

structure Table where
  F : Slot → Finset P
  E : Finset P
  clean : Clean (Finset.univ.biUnion F)
  ordered : ∀ i j : Slot, i < j → ∀ l ∈ F i, ∀ m ∈ F j, l.1 < m.1
  hit : ∀ p ∈ E, ∀ i, ∃ l ∈ F i, Hits l p

namespace Table
variable (T : Table)

def Big (δ : ℝ) (n : ℕ) : Prop :=
   (∀ i, (T.F i).card ≤ n) ∧ δ * (n : ℝ)^2 ≤ T.E.card

def Bound : Prop := ∀ i, ∀ l ∈ T.F i, |l.1| ≤ 1

def Bands (g : ℝ) : Prop := T.Bound ∧
    ∀ i j : Slot, i < j → ∀ l ∈ T.F i, ∀ m ∈ T.F j, l.1 + g ≤ m.1

def Mid (g : ℝ) : Prop := T.Bound ∧
    ∀ l ∈ T.F 1, ∀ m ∈ T.F 2, l.1 + g ≤ m.1

def Thin (a : ℝ) : Prop := ∀ l ∈ T.F 0, ∀ m ∈ T.F 1, m.1 - l.1 ≤ a

def Spaced (n : ℕ) : Prop :=
   (∀ p ∈ T.E, ‖p‖ ≤ (n : ℝ)) ∧ ∀ p ∈ T.E, ∀ q ∈ T.E, p ≠ q → 3 ≤ ‖p-q‖

/-- Rank in a family, counted from the bottom. -/
def rk (i : Slot) (p : P) : ℤ := ((T.F i).filter fun l => l.2 + p.1 * l.1 ≤ p.2).card

def ab (p : P) : Z := (T.rk 0 p, T.rk 1 p)
def cd (p : P) : Z := (T.rk 2 p, T.rk 3 p)
end Table

def DenseRaw : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ T : Table, T.Big δ n

def DenseBands : Prop := ∃ δ g : ℝ, 0 < δ ∧ 0 < g ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ T : Table, T.Big δ n ∧ T.Bands g

def DenseSpaced : Prop := ∃ δ g : ℝ, 0 < δ ∧ 0 < g ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ T : Table, T.Big δ n ∧ T.Bands g ∧ T.Spaced n

def NoCollapse : Prop := ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ T : Table, T.Big δ n → T.Mid (1/2) → ¬ T.Thin a

end
end Four

/- Rank comparisons for marked intersections of ordered families of lines. -/
namespace Four
noncomputable section
namespace Table
open Finset

variable (T : Table) {p q : P}

/-- The lines counted by the rank at a point. -/
private def belowAt (i : Slot) (p : P) : Finset P :=
  (T.F i).filter fun l => l.2 + p.1 * l.1 ≤ p.2

private lemma hit_mem_below {i : Slot} {l : P} (hl : l ∈ T.F i) (hh : Hits l p) :
    l ∈ T.belowAt i p := by
  unfold Hits at hh
  exact mem_filter.mpr ⟨hl, hh.ge⟩

private lemma hit_not_mem_below {i : Slot} {l : P} (hh : Hits l p)
    (h : q.2 - p.2 < l.1 * (q.1 - p.1)) : l ∉ T.belowAt i q := by
  unfold Hits at hh
  have hlt : q.2 < l.2 + q.1 * l.1 := by linear_combination h + hh
  exact fun hq => hlt.not_ge (mem_filter.mp hq).2

lemma rk_bounds {n : ℕ} {δ : ℝ} (hb : T.Big δ n) (i : Slot) (hp : p ∈ T.E) :
    1 ≤ T.rk i p ∧ T.rk i p ≤ (n : ℤ) := by
  obtain ⟨l, hl, hh⟩ := T.hit p hp i
  have hpos : 1 ≤ (T.belowAt i p).card := one_le_card.mpr ⟨l, T.hit_mem_below hl hh⟩
  have hle : (T.belowAt i p).card ≤ n :=
    (card_le_card (filter_subset _ _)).trans (hb.1 i)
  exact ⟨Int.ofNat_le.mpr hpos, Int.ofNat_le.mpr hle⟩

/-- If every line rises at least as much as the point, the rank filter shrinks. -/
private lemma below_subset {i : Slot}
    (h : ∀ l ∈ T.F i, q.2 - p.2 ≤ l.1 * (q.1 - p.1)) :
    T.belowAt i q ⊆ T.belowAt i p := by
  intro l hl
  obtain ⟨hl, hq⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨hl, by linear_combination hq + h l hl⟩

private lemma strict_witness {i : Slot} (h : T.rk i p < T.rk i q) :
    ∃ l ∈ T.F i, l.1 * (q.1 - p.1) < q.2 - p.2 := by
  by_contra! hn
  exact h.not_ge (Int.ofNat_le.mpr (card_le_card (T.below_subset hn)))

/-- In the weak case, a line through `p` rules out equality of the two filters
if every line rises strictly faster than the point. -/
private lemma weak_witness {i : Slot} (hp : p ∈ T.E) (h : T.rk i p ≤ T.rk i q) :
    ∃ l ∈ T.F i, l.1 * (q.1 - p.1) ≤ q.2 - p.2 := by
  by_contra! hn
  have hsub : T.belowAt i q ⊂ T.belowAt i p := by
    refine ⟨T.below_subset (fun l hl => (hn l hl).le), ?_⟩
    intro hrev
    obtain ⟨l, hl, hh⟩ := T.hit p hp i
    exact T.hit_not_mem_below hh (hn l hl) (hrev (T.hit_mem_below hl hh))
  exact h.not_gt (Int.ofNat_lt.mpr (card_lt_card hsub))

private lemma weak_data {i j : Slot} (hij : i < j) (hp : p ∈ T.E) (hq : q ∈ T.E)
    (hi : T.rk i p ≤ T.rk i q) (hj : T.rk j q ≤ T.rk j p) :
    p.1 ≤ q.1 ∧ ∃ m ∈ T.F j, q.2 - p.2 ≤ m.1 * (q.1 - p.1) := by
  obtain ⟨l, hl, hlo⟩ := T.weak_witness hp hi
  obtain ⟨m, hm, hrev⟩ := T.weak_witness hq hj
  have hhi : q.2 - p.2 ≤ m.1 * (q.1 - p.1) := by linear_combination hrev
  refine ⟨?_, m, hm, hhi⟩
  by_contra! ht
  exact (hlo.trans hhi).not_gt
    (mul_lt_mul_of_neg_right (T.ordered i j hij l hl m hm) (sub_neg.mpr ht))

lemma rk_inj {i j : Slot} (hij : i < j) (hp : p ∈ T.E) (hq : q ∈ T.E)
    (hi : T.rk i p = T.rk i q) (hj : T.rk j p = T.rk j q) : p = q := by
  obtain ⟨ht, m, _, hm⟩ := T.weak_data hij hp hq hi.le hj.ge
  obtain ⟨ht', l, _, hl⟩ := T.weak_data hij hq hp hi.ge hj.le
  have he := le_antisymm ht ht'
  simp only [he, sub_self, mul_zero, sub_nonpos] at hm hl
  exact Prod.ext he (le_antisymm hl hm)

lemma cd_mono (hp : p ∈ T.E) (hq : q ∈ T.E) (ha : T.rk 0 p ≤ T.rk 0 q)
    (hb : T.rk 1 q ≤ T.rk 1 p) : T.cd q ≤ T.cd p := by
  obtain ⟨ht, m, hm, hhi⟩ := T.weak_data (i := 0) (j := 1) (by decide) hp hq ha hb
  have h (k : Slot) (hk : 1 < k) : T.rk k q ≤ T.rk k p := by
    have hsub : T.belowAt k q ⊆ T.belowAt k p := by
      apply T.below_subset
      intro l hl
      exact hhi.trans (mul_le_mul_of_nonneg_right (T.ordered 1 k hk m hm l hl).le
        (sub_nonneg.mpr ht))
    exact Int.ofNat_le.mpr (card_le_card hsub)
  exact ⟨h 2 (by decide), h 3 (by decide)⟩

lemma ab_mono (hp : p ∈ T.E) (hq : q ∈ T.E) (hc : T.rk 2 p ≤ T.rk 2 q)
    (hd : T.rk 3 q ≤ T.rk 3 p) : T.ab p ≤ T.ab q := by
  obtain ⟨ht, _, _, _⟩ := T.weak_data (i := 2) (j := 3) (by decide) hp hq hc hd
  obtain ⟨l, hl, hlo⟩ := T.weak_witness hp hc
  have h (k : Slot) (hk : k < 2) : T.rk k p ≤ T.rk k q := by
    have hsub : T.belowAt k p ⊆ T.belowAt k q := by
      apply T.below_subset
      intro m hm
      have he := mul_le_mul_of_nonneg_right (T.ordered k 2 hk m hm l hl).le (sub_nonneg.mpr ht)
      linear_combination hlo + he
    exact Int.ofNat_le.mpr (card_le_card hsub)
  exact ⟨h 0 (by decide), h 1 (by decide)⟩

lemma swap_data {i j : Slot} (hij : i < j) (hp : p ∈ T.E) (hq : q ∈ T.E)
    (hi : T.rk i p < T.rk i q) (hj : T.rk j q < T.rk j p) :
    p.1 < q.1 ∧ ∃ l ∈ T.F i, ∃ m ∈ T.F j,
      l.1 * (q.1 - p.1) < q.2 - p.2 ∧ q.2 - p.2 < m.1 * (q.1 - p.1) := by
  obtain ⟨l, hl, hlo⟩ := T.strict_witness hi
  obtain ⟨m, hm, hrev⟩ := T.strict_witness hj
  have hhi : q.2 - p.2 < m.1 * (q.1 - p.1) := by linear_combination hrev
  have ht := (T.weak_data hij hp hq hi.le hj.le).1
  refine ⟨lt_of_le_of_ne ht ?_, l, hl, m, hm, hlo, hhi⟩
  intro he
  have := hlo.trans hhi
  simp [he] at this

/-- The point drops relative to every line of family `k` from `p` to `q`. -/
private def Drops (k : Slot) (p q : P) : Prop :=
  ∀ l ∈ T.F k, q.2 - p.2 < l.1 * (q.1 - p.1)

private lemma outside_drops {i j k : Slot} (hij : i < j) (hp : p ∈ T.E) (hq : q ∈ T.E)
    (hi : T.rk i p < T.rk i q) (hj : T.rk j q < T.rk j p) :
    (k < i → T.Drops k q p) ∧ (j < k → T.Drops k p q) := by
  obtain ⟨ht, l, hl, m, hm, hlo, hhi⟩ := T.swap_data hij hp hq hi hj
  constructor
  · intro hki u hu
    have hu' := mul_lt_mul_of_pos_right (T.ordered k i hki u hu l hl) (sub_pos.mpr ht)
    linear_combination hu' + hlo
  · intro hjk u hu
    exact hhi.trans (mul_lt_mul_of_pos_right (T.ordered j k hjk m hm u hu) (sub_pos.mpr ht))


open scoped Classical in
/-- For a consistent direction of drop, every line hitting the intermediate set
is counted at the first endpoint but not the second. -/
private lemma bracket_of_drops {k : Slot} (S : Finset P)
    (h : ∀ r ∈ S, T.Drops k p r ∧ T.Drops k r q) :
    ((T.F k).filter fun l => ∃ r ∈ S, Hits l r).card ≤ (T.rk k p - T.rk k q).natAbs := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  have inc {a b : P} (hab : T.Drops k a b) : T.belowAt k b ⊆ T.belowAt k a :=
    T.below_subset (fun l hl => (hab l hl).le)
  have sub := (inc (h s hs).2).trans (inc (h s hs).1)
  refine le_trans (card_le_card (t := T.belowAt k p \ T.belowAt k q) ?_) ?_
  · intro l hl
    obtain ⟨hl, r, hr, hhit⟩ := mem_filter.mp hl
    obtain ⟨hpr, hrq⟩ := h r hr
    exact mem_sdiff.mpr ⟨inc hpr (T.hit_mem_below hl hhit), T.hit_not_mem_below hhit (hrq l hl)⟩
  · rw [card_sdiff_of_subset sub]
    change (T.belowAt k p).card - (T.belowAt k q).card ≤
      ((↑(T.belowAt k p).card : ℤ) - (T.belowAt k q).card).natAbs
    omega

open scoped Classical in
lemma bracket_count {i j k : Slot} (hij : i < j) (hk : k < i ∨ j < k)
    (hp : p ∈ T.E) (hq : q ∈ T.E) (S : Finset P) (hS : S ⊆ T.E)
    (hsign : ∀ r ∈ S,
      T.rk i p < T.rk i r ∧ T.rk i r < T.rk i q ∧ T.rk j q < T.rk j r ∧ T.rk j r < T.rk j p) :
    ((T.F k).filter fun l => ∃ r ∈ S, Hits l r).card ≤ (T.rk k p - T.rk k q).natAbs := by
  have hpr {r : P} (hr : r ∈ S) :=
    T.outside_drops (k := k) hij hp (hS hr) (hsign r hr).1 (hsign r hr).2.2.2
  have hrq {r : P} (hr : r ∈ S) :=
    T.outside_drops (k := k) hij (hS hr) hq (hsign r hr).2.1 (hsign r hr).2.2.1
  rcases hk with hki | hjk
  · rw [← neg_sub (T.rk k q) (T.rk k p), Int.natAbs_neg]
    exact T.bracket_of_drops S fun r hr => ⟨(hrq hr).1 hki, (hpr hr).1 hki⟩
  · exact T.bracket_of_drops S fun r hr => ⟨(hpr hr).2 hjk, (hrq hr).2 hjk⟩

end Table
end
end Four
