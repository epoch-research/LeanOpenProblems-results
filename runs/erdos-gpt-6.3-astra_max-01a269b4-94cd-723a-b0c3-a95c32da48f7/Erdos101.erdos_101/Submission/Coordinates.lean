import Submission.Planar

/-!
# Fractional charts for velocities

We work with the projective line of velocities. A change of chart must act on the
intercepts and events as well. The anchor selection gives a single dividing scale for
a positive fraction of the marked quadruples.
-/

/- Slopes at marked events and fractional linear changes of chart. -/
namespace Four
noncomputable section

namespace Table

def slope (T : Table) (p : P) (i : Slot) : ℝ :=
  if h : p ∈ T.E then (T.hit p h i).choose.1 else 0

theorem slope_mem (T : Table) {p : P} (hp : p ∈ T.E) (i : Slot) :
    ∃ l ∈ T.F i, Hits l p ∧ l.1 = T.slope p i := by
  have h := (T.hit p hp i).choose_spec
  exact ⟨_, h.1, h.2, by simp only [slope, dif_pos hp]⟩

theorem slope_strict (T : Table) {p : P} (hp : p ∈ T.E) : StrictMono (T.slope p) := by
  intro i j hij
  obtain ⟨l, hl, _, el⟩ := T.slope_mem hp i
  obtain ⟨m, hm, _, em⟩ := T.slope_mem hp j
  rw [← el, ← em]
  exact T.ordered i j hij l hl m hm

end Table

structure Frac where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  nz : a*d ≠ b*c

namespace Frac

def val (g : Frac) (x : ℝ) := (g.a*x+g.b)/(g.c*x+g.d)
def ok (g : Frac) (x : ℝ) : Prop := g.c*x+g.d ≠ 0

lemma comp (g h : Frac) : ∃ k : Frac, ∀ x, h.ok x → g.ok (h.val x) →
    k.ok x ∧ k.val x = g.val (h.val x) := by
  let A := g.a*h.a + g.b*h.c
  let B := g.a*h.b + g.b*h.d
  let C := g.c*h.a + g.d*h.c
  let D := g.c*h.b + g.d*h.d
  have det : A*D ≠ B*C := by
    apply sub_ne_zero.mp
    rw [show A*D - B*C = (g.a*g.d - g.b*g.c)*(h.a*h.d - h.b*h.c) by
      unfold A B C D; ring]
    exact mul_ne_zero (sub_ne_zero.mpr g.nz) (sub_ne_zero.mpr h.nz)
  refine ⟨⟨A, B, C, D, det⟩, ?_⟩
  intro x hh hg
  unfold ok at hh hg
  have den : C*x+D = (g.c*h.val x+g.d)*(h.c*x+h.d) := by
    unfold C D val
    field_simp
    ring
  have num : A*x+B = (g.a*h.val x+g.b)*(h.c*x+h.d) := by
    unfold A B val
    field_simp
    ring
  change C*x+D ≠ 0 ∧ (A*x+B)/(C*x+D) = g.val (h.val x)
  rw [den, num, mul_div_mul_right _ _ hh]
  exact ⟨mul_ne_zero hg hh, rfl⟩

end Frac

def PanelLemma : Prop := ∀ (T : Table) (n : ℕ), (∀ i, (T.F i).card ≤ n) →
  ∀ E : Finset P, E ⊆ T.E → ∀ (g : Frac) (e : Slot ≃ Slot),
  (∀ p ∈ E, ∀ i, g.ok (T.slope p i)) →
  (∀ i j, i < j → ∀ p ∈ E, ∀ q ∈ E, g.val (T.slope p (e i)) < g.val (T.slope q (e j))) →
  ∃ T' : Table, (∀ i, (T'.F i).card ≤ n) ∧ E.card ≤ T'.E.card ∧
    ∀ i, ∀ l ∈ T'.F i, ∃ p ∈ E, l.1 = g.val (T.slope p (e i))

end
end Four

/- Compact coordinates on the real projective line. -/
namespace Four
noncomputable section

def cut (x : ℝ) := x / (1 + |x|)

def diam (x y : ℝ) := |x * (1 - |y|) - (1 - |x|) * y|

def Gap (θ : ℝ) (y : Slot → ℝ) := ∀ i j : Slot, i < j → θ ≤ diam (y i) (y j)

def Anch (i j : Slot) (y : Slot → ℝ) : Prop :=
  ∀ k : Slot, |y k| ≤ 1 ∧ (if k < 2 then y k ≤ 0 else 0 ≤ y k) ∧
       (if k = i ∨ k = j then |y k| ≤ 1/2 else 1/2 ≤ |y k|)

def Frac.den (g : Frac) (y : ℝ) := g.c*y + g.d*(1 - |y|)
def Frac.rat (g : Frac) (y : ℝ) := (g.a*y + g.b*(1 - |y|)) / g.den y

lemma cut_bound (x : ℝ) : |cut x| ≤ 1 := by
  unfold cut
  rw [abs_div, abs_of_pos (by positivity : 0 < (1:ℝ) + |x|)]
  exact (div_le_one (by positivity)).mpr (by linarith)

lemma cut_strict : StrictMono cut := by
  intro x y h
  unfold cut
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 x with h₁ | h₁
  · rw [abs_of_nonneg h₁, abs_of_nonneg (h₁.trans h.le)]
    linarith
  rcases le_total 0 y with h₂ | h₂
  · rw [abs_of_nonpos h₁, abs_of_nonneg h₂]
    nlinarith
  rw [abs_of_nonpos h₁, abs_of_nonpos h₂]
  linarith

lemma Frac.den_cut (g : Frac) (x : ℝ) : g.den (cut x) = (g.c*x+g.d)/(1+|x|) := by
  unfold den cut
  rw [abs_div, abs_of_pos (by positivity : 0 < (1:ℝ) + |x|)]
  field_simp
  ring

lemma Frac.ok_cut (g : Frac) (x : ℝ) (h : g.den (cut x) ≠ 0) : g.ok x := by
  rw [g.den_cut] at h
  intro hn

  exact h (by rw [hn, zero_div])

lemma Frac.rat_cut (g : Frac) (x : ℝ) : g.rat (cut x) = g.val x := by
  rw [rat, g.den_cut, val]
  have eq : g.a * cut x + g.b * (1 - |cut x|) = (g.a*x+g.b)/(1+|x|) := by
    unfold cut
    rw [abs_div, abs_of_pos (by positivity : 0 < (1:ℝ) + |x|)]
    field_simp
    ring
  rw [eq, div_div_div_cancel_right₀ (by positivity)]

def FarLemma : Prop := ∀ θ : ℝ, 0 < θ → ∃ K g : ℝ, 0 < K ∧ 0 < g ∧
  ∀ (T : Table) (n : ℕ), (∀ i, (T.F i).card ≤ n) → ∀ E : Finset P, E.Nonempty → E ⊆ T.E →
    ∀ h : Frac, (∀ p ∈ E, ∀ i, h.ok (T.slope p i)) →
    (∀ p ∈ E, Gap θ (fun i => cut (h.val (T.slope p i)))) →
    ∃ T' : Table, (∀ i, (T'.F i).card ≤ n) ∧ (E.card : ℝ) ≤ K*T'.E.card ∧ T'.Bands g

def CloseLemma : Prop := ∀ a : ℝ, 0 < a → ∃ θ : ℝ, 0 < θ ∧
  ∀ (i j k l : Slot), i ≠ j → k < l → ∀ (c : ℝ), |c| ≤ 1 → ∃ g : Frac,
   ∀ y : Slot → ℝ, Anch i j y → y k ≤ c → c ≤ y l → diam (y k) (y l) < θ →
     ∀ s : Slot, g.den (y s) ≠ 0 ∧
       (if s = k ∨ s = l then |g.rat (y s) + 1/2| < min (1/8) (a/2)
        else |g.rat (y s) - 1/2| < 1/8)

end
end Four

/- Changing the chart on the lines selected by a set of events. -/
namespace Four
noncomputable section
open Finset

namespace Frac

private lemma val_inj (g : Frac) {x y : ℝ} (hx : g.ok x) (hy : g.ok y)
    (h : g.val x = g.val y) : x = y := by
  have he := (div_eq_div_iff hx hy).mp h
  apply mul_left_cancel₀ (sub_ne_zero.mpr g.nz)
  linear_combination he

private def chartLine (g : Frac) (l : P) : P :=
  (g.val l.1, l.2 / (g.c*l.1 + g.d))

/-- Pull back the point so that the new line equation, multiplied by its
slope denominator, is the original line equation at this point. -/
private def pullPoint (g : Frac) (q : P) : P :=
  (g.a*q.1 - g.c*q.2, g.d*q.2 - g.b*q.1)

private def pushPoint (g : Frac) (p : P) : P :=
  ((g.d*p.1 + g.c*p.2) / (g.a*g.d - g.b*g.c),
   (g.b*p.1 + g.a*p.2) / (g.a*g.d - g.b*g.c))

private lemma pull_push (g : Frac) (p : P) : g.pullPoint (g.pushPoint p) = p := by
  have hn := sub_ne_zero.mpr g.nz
  apply Prod.ext <;> dsimp [pullPoint, pushPoint] <;>
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff hn] <;> ring

private lemma chart_hits (g : Frac) {l : P} (hl : g.ok l.1) (q : P) :
    Hits (g.chartLine l) q ↔ Hits l (g.pullPoint q) := by
  dsimp [Hits, chartLine, val, pullPoint]
  rw [← mul_div_assoc, ← add_div, eq_div_iff hl]
  constructor <;> intro h <;> linear_combination h

/-- Any collision in the new chart comes from a collision at the pulled-back
point. This is needed at every point, not just at marked events. -/
private lemma chart_clean (g : Frac) {L S : Finset P} (hL : Clean L)
    (hS : ∀ r ∈ S, ∃ l ∈ L, g.ok l.1 ∧ g.chartLine l = r) : Clean S := by
  classical
  constructor
  · intro u hu v hv huv
    obtain ⟨l, hl, gl, rfl⟩ := hS u hu
    obtain ⟨m, hm, gm, rfl⟩ := hS v hv
    exact congrArg g.chartLine (hL.1 hl hm (g.val_inj gl gm huv))
  · intro q
    have sub : S.filter (Hits · q) ⊆ (L.filter (Hits · (g.pullPoint q))).image g.chartLine := by
      intro r hr
      obtain ⟨hr, hh⟩ := mem_filter.mp hr
      obtain ⟨l, hl, gl, rfl⟩ := hS r hr
      exact mem_image.mpr ⟨l, mem_filter.mpr ⟨hl, (g.chart_hits gl q).mp hh⟩, rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (hL.2 _))

end Frac

/-- Retain only the slopes selected by `E`, then change the chart and
reindex the families in the order prescribed by `e`. -/
theorem panelLemma : PanelLemma := by
  intro T n hsize E hE g e hok horder
  let F (i : Slot) := ((T.F (e i)).filter fun l =>
    ∃ p ∈ E, l.1 = T.slope p (e i)).image g.chartLine
  have witness (i : Slot) (r : P) (hr : r ∈ F i) :
      ∃ l ∈ T.F (e i), ∃ p ∈ E, l.1 = T.slope p (e i) ∧ g.chartLine l = r := by
    obtain ⟨l, hl, eq⟩ := mem_image.mp hr
    obtain ⟨hl, p, hp, hs⟩ := mem_filter.mp hl
    exact ⟨l, hl, p, hp, hs, eq⟩
  have source (i : Slot) (r : P) (hr : r ∈ F i) :
      ∃ p ∈ E, r.1 = g.val (T.slope p (e i)) := by
    obtain ⟨l, _, p, hp, hs, rfl⟩ := witness i r hr
    exact ⟨p, hp, congrArg g.val hs⟩
  refine ⟨⟨F, E.image g.pushPoint, ?_, ?_, ?_⟩, ?_, ?_, source⟩
  · apply g.chart_clean T.clean
    intro r hr
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hr
    obtain ⟨l, hl, p, hp, hs, eq⟩ := witness i r hi
    exact ⟨l, mem_biUnion.mpr ⟨e i, mem_univ _, hl⟩, hs.symm ▸ hok p hp (e i), eq⟩
  · intro i j hij l hl m hm
    obtain ⟨p, hp, ep⟩ := source i l hl
    obtain ⟨q, hq, eq⟩ := source j m hm
    rw [ep, eq]
    exact horder i j hij p hp q hq
  · intro q hq i
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨l, hl, hh, hs⟩ := T.slope_mem (hE hp) (e i)
    have gl : g.ok l.1 := hs.symm ▸ hok p hp (e i)
    refine ⟨g.chartLine l, mem_image.mpr ⟨l, mem_filter.mpr ⟨hl, p, hp, hs⟩, rfl⟩, ?_⟩
    rwa [g.chart_hits gl, g.pull_push]
  · intro i
    exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans (hsize (e i)))
  · have hi : Function.LeftInverse g.pullPoint g.pushPoint := g.pull_push
    exact (card_image_of_injective E hi.injective).ge

end
end Four

/- Select an origin and a common radius separating the two nearer slopes
from the two farther slopes on a positive proportion of the events. -/

namespace Four
noncomputable section
open Finset

/-- The gap between the middle two families allows us to avoid a finite set. -/
private lemma middle_separator {α : Type} (F : Slot → Finset α) (f : α → ℝ)
    (hord : ∀ i j : Slot, i < j → ∀ x ∈ F i, ∀ y ∈ F j, f x < f y)
    (h₁ : (F 1).Nonempty) (h₂ : (F 2).Nonempty) (bad : Finset ℝ) :
    ∃ o : ℝ, o ∉ bad ∧ ∀ i : Slot, ∀ x ∈ F i,
      if i < 2 then f x < o else o < f x := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image (F 1) f h₁
  obtain ⟨b, hb, hmin⟩ := exists_min_image (F 2) f h₂
  have hab := hord 1 2 (by decide) a ha b hb
  obtain ⟨o, ho, havoids⟩ := (Set.Ioo_infinite hab).exists_notMem_finset bad
  refine ⟨o, havoids, ?_⟩
  intro i x hx
  split_ifs with hi
  · rcases lt_or_eq_of_le (show i ≤ 1 from Nat.le_of_lt_succ hi) with h | rfl
    · exact (hord i 1 h x hx a ha).trans ho.1
    · exact (hmax x hx).trans_lt ho.1
  · rcases lt_or_eq_of_le (le_of_not_gt hi) with h | rfl
    · exact ho.2.trans (hord 2 i h b hb x hx)
    · exact ho.2.trans_le (hmin x hx)

/-- Avoid all slope midpoints, so that a distance from the origin identifies
not just a slope but (by cleanliness) the whole line. -/
private lemma choose_origin (T : Table) (hE : T.E.Nonempty) :
    ∃ o : ℝ, Set.InjOn (fun l : P => |l.1 - o|) (univ.biUnion T.F) ∧
      ∀ p ∈ T.E, ∀ k, if k < (2 : Slot) then T.slope p k < o else o < T.slope p k := by
  obtain ⟨p, hp⟩ := hE
  have hF (i : Slot) : (T.F i).Nonempty := by
    obtain ⟨l, hl, _⟩ := T.hit p hp i
    exact ⟨l, hl⟩
  let L := univ.biUnion T.F
  let bad := (L ×ˢ L).image fun z => (z.1.1 + z.2.1) / 2
  obtain ⟨o, hbad, ho⟩ := middle_separator T.F Prod.fst T.ordered (hF 1) (hF 2) bad
  refine ⟨o, ?_, ?_⟩
  · intro l hl m hm heq
    rcases abs_eq_abs.mp heq with h | h
    · exact T.clean.1 hl hm (sub_left_inj.mp h)
    · exfalso
      apply hbad
      refine mem_image.mpr ⟨(l, m), mem_product.mpr ⟨hl, hm⟩, ?_⟩
      change (l.1 + m.1) / 2 = o
      linarith only [h]
  · intro q hq k
    obtain ⟨l, hl, _, hs⟩ := T.slope_mem hq k
    rw [← hs]
    exact ho k l hl

private def distances (T : Table) (o : ℝ) (p : P) : Finset ℝ :=
  univ.image fun k => |T.slope p k - o|

private lemma line_at {T : Table} {p : P} (hp : p ∈ T.E) (i : Slot) :
    ∃ l ∈ univ.biUnion T.F, Hits l p ∧ l.1 = T.slope p i := by
  obtain ⟨l, hl, h⟩ := T.slope_mem hp i
  exact ⟨l, mem_biUnion.mpr ⟨i, mem_univ _, hl⟩, h⟩

private lemma line_of_distance {T : Table} {p : P} (hp : p ∈ T.E) {o x : ℝ}
    (hx : x ∈ distances T o p) :
    ∃ l ∈ univ.biUnion T.F, Hits l p ∧ |l.1 - o| = x := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨l, hl, hh, hs⟩ := line_at hp i
  exact ⟨l, hl, hh, by rw [hs]⟩

private lemma distance_tuple {T : Table} {o : ℝ}
    (ho : Set.InjOn (fun l : P => |l.1 - o|) (univ.biUnion T.F))
    (p : P) (hp : p ∈ T.E) :
    distances T o p ⊆ (univ.biUnion T.F).image (fun l => |l.1 - o|) ∧
      (distances T o p).card = 4 := by
  constructor
  · intro x hx
    obtain ⟨l, hl, _, h⟩ := line_of_distance hp hx
    exact mem_image.mpr ⟨l, hl, h⟩
  · have hinj : Function.Injective (fun k => |T.slope p k - o|) := by
      intro i j h
      obtain ⟨l, hl, _, el⟩ := line_at hp i
      obtain ⟨m, hm, _, em⟩ := line_at hp j
      have heq : l = m := ho hl hm (by change |l.1 - o| = |m.1 - o|; rw [el, em]; exact h)
      apply (T.slope_strict hp).injective
      rw [← el, ← em, heq]
    unfold distances
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Two common distances give two common lines of distinct slopes. -/
private lemma unique_event {T : Table} {o : ℝ}
    (ho : Set.InjOn (fun l : P => |l.1 - o|) (univ.biUnion T.F))
    (p : P) (hp : p ∈ T.E) (q : P) (hq : q ∈ T.E)
    (x : ℝ) (hxp : x ∈ distances T o p) (hxq : x ∈ distances T o q)
    (y : ℝ) (hyp : y ∈ distances T o p) (hyq : y ∈ distances T o q)
    (hne : x ≠ y) : p = q := by
  have common (z : ℝ) (hzp : z ∈ distances T o p) (hzq : z ∈ distances T o q) :
      ∃ l : P, Hits l p ∧ Hits l q ∧ |l.1 - o| = z := by
    obtain ⟨l, hl, hlp, hlz⟩ := line_of_distance hp hzp
    obtain ⟨m, hm, hmq, hmz⟩ := line_of_distance hq hzq
    have heq := ho hl hm (hlz.trans hmz.symm)
    exact ⟨l, hlp, heq.symm ▸ hmq, hlz⟩
  obtain ⟨l, hlp, hlq, rfl⟩ := common x hxp hxq
  obtain ⟨m, hmp, hmq, rfl⟩ := common y hyp hyq
  have hsl : l.1 ≠ m.1 := fun h => hne (by rw [h])
  unfold Hits at hlp hlq hmp hmq
  have hzero : (p.1 - q.1) * (l.1 - m.1) = 0 := by
    linarith only [hlp, hlq, hmp, hmq]
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hsl))
  exact Prod.ext ht (by rw [hlp, hlq, ht])

private lemma distance_card (T : Table) {n : ℕ} (hF : ∀ i, (T.F i).card ≤ n) (o : ℝ) :
    ((univ.biUnion T.F).image (fun l => |l.1 - o|)).card ≤ 4 * n := by
  apply card_image_le.trans (card_biUnion_le.trans _)
  simpa [Slot] using sum_le_card_nsmul univ (fun i => (T.F i).card) n (fun i _ => hF i)

/-- Choosing one slot from each ordered bucket gives a permutation of the slots.
Thus the slots in the first two buckets are exactly the ones below the cut. -/
private lemma near_pair (A : Slot → Finset ℝ)
    (hord : ∀ i j : Slot, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) (τ : ℝ)
    (hτ : ∀ i : Slot, ∀ x ∈ A i, if i < 2 then x < τ else τ < x)
    (f : Slot → ℝ) (hf : ∀ i, ∃ x ∈ A i, x ∈ univ.image f) :
    ∃ c : Slot × Slot, c.1 ≠ c.2 ∧ ∀ k, if k = c.1 ∨ k = c.2 then f k < τ else τ < f k := by
  have hex (i : Slot) : ∃ k, f k ∈ A i := by
    obtain ⟨x, hx, hx'⟩ := hf i
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx'
    exact ⟨k, hx⟩
  choose e he using hex
  have hmono : StrictMono (f ∘ e) := fun i j hij => hord i j hij _ (he i) _ (he j)
  have hinj := hmono.injective.of_comp
  refine ⟨(e 0, e 1), hinj.ne (by decide), ?_⟩
  intro k
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hinj k
  have hsmall : ∀ i : Slot, i < 2 ↔ i = 0 ∨ i = 1 := by decide
  simpa only [hinj.eq_iff, hsmall] using hτ i _ (he i)

private lemma common_pair {G : Finset P} {b : ℝ} (hb : 0 < b)
    (hsize : 16 * b ≤ G.card) {R : P → Slot × Slot → Prop}
    (hR : ∀ p ∈ G, ∃ c : Slot × Slot, c.1 ≠ c.2 ∧ R p c) :
    ∃ (E : Finset P) (c : Slot × Slot), E ⊆ G ∧ b ≤ E.card ∧ c.1 ≠ c.2 ∧
      ∀ p ∈ E, R p c := by
  choose! f hf using hR
  have havg : (univ : Finset (Slot × Slot)).card • b ≤ (G.card : ℝ) := by
    norm_num [nsmul_eq_mul, Slot, Fintype.card_prod]
    exact hsize
  obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := f) (fun _ _ => mem_univ _) univ_nonempty havg
  let E := G.filter fun p => f p = c
  have he (p : P) (hp : p ∈ E) : c.1 ≠ c.2 ∧ R p c := by
    obtain ⟨hp, heq⟩ := mem_filter.mp hp
    rw [← heq]
    exact hf p hp
  have hE : E.Nonempty := card_pos.mp (Nat.cast_pos.mp (hb.trans_le hc))
  obtain ⟨q, hq⟩ := hE
  exact ⟨E, c, filter_subset _ _, hc, (he q hq).1, fun p hp => (he p hp).2⟩

/-- A common cut in distance from an origin between the middle two slope families. -/
theorem anchor : ∀ δ : ℝ, 0 < δ → ∃ δ' : ℝ, 0 < δ' ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ T : Table, T.Big δ n →
    ∃ (E : Finset P) (o τ : ℝ) (i j : Slot), E ⊆ T.E ∧ δ' * (n : ℝ)^2 ≤ E.card ∧ 0 < τ ∧ i ≠ j ∧
      (∀ p ∈ E, ∀ k, if k < (2 : Slot) then T.slope p k < o else o < T.slope p k) ∧
      ∀ p ∈ E, ∀ k, if k = i ∨ k = j then |T.slope p k - o| < τ else τ < |T.slope p k - o| := by
  intro δ hδ
  obtain ⟨δ', hδ', N, hb⟩ := bucketLemma (δ / 16) (by positivity)
  refine ⟨δ', hδ', max N 1, ?_⟩
  intro n hn T hT
  have hn₀ : 0 < n := by omega
  have hn' : N ≤ 4 * n := by omega
  have hE : T.E.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hT.2))
  obtain ⟨o, hinj, ho⟩ := choose_origin T hE
  have hsize : δ / 16 * ((4 * n : ℕ) : ℝ)^2 ≤ T.E.card := by
    apply le_trans (le_of_eq _) hT.2
    push_cast
    ring
  obtain ⟨G, hG, hcard, A, hord, hmeet⟩ := hb (4 * n) hn' T.E _ (distances T o)
    (distance_card T hT.1 o) hsize (distance_tuple hinj) (unique_event hinj)
  have hmany : 16 * (δ' * (n : ℝ)^2) ≤ G.card := by
    apply le_trans (le_of_eq _) hcard
    push_cast
    ring
  have hGne : G.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hmany))
  obtain ⟨q, hq⟩ := hGne
  have hA (i : Slot) : (A i).Nonempty := by
    obtain ⟨x, hx, _⟩ := hmeet q hq i
    exact ⟨x, hx⟩
  obtain ⟨τ, _, hτ⟩ := middle_separator A id hord (hA 1) (hA 2) ∅
  have hτpos : 0 < τ := by
    obtain ⟨x, hx, hx'⟩ := hmeet q hq 1
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx'
    exact (abs_nonneg (T.slope q k - o)).trans_lt (by
      simpa only [if_pos (by decide : (1 : Slot) < 2), id_eq] using hτ 1 _ hx)
  obtain ⟨E, ⟨i, j⟩, hsub, hcount, hne, hnear⟩ := common_pair (by positivity) hmany
    (fun p hp => near_pair A hord τ hτ (fun k => |T.slope p k - o|) (hmeet p hp))
  have hET := hsub.trans hG
  exact ⟨E, o, τ, i, j, hET, hcount, hτpos, hne, fun p hp => ho p (hET hp), hnear⟩

end
end Four
