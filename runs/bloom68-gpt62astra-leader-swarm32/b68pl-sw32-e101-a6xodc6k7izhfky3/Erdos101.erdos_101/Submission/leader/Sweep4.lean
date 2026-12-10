import FormalConjecturesUtil

/-! A straight-line sweep estimate for two-dimensional incidence counting. -/

open scoped Pointwise BigOperators
open Set Filter Finset
open scoped Classical

noncomputable section
namespace ST4

abbrev Pt := ℝ × ℝ
abbrev Ed := Pt × Pt

def sl (e : Ed) : ℝ := (e.2.2 - e.1.2) / (e.2.1 - e.1.1)
def atX (e : Ed) (t : ℝ) : ℝ := e.1.2 + (t - e.1.1) * sl e

theorem atX_cts (e : Ed) : Continuous (atX e) := by unfold atX; fun_prop
@[simp] theorem atX_left (e : Ed) : atX e e.1.1 = e.1.2 := by simp [atX]
theorem atX_right {e : Ed} (h : e.1.1 < e.2.1) : atX e e.2.1 = e.2.2 := by
  unfold atX sl
  field_simp [sub_ne_zero.mpr h.ne']
  ring

def active (e : Ed) (t : ℝ) : Prop := e.1.1 < t ∧ t < e.2.1

def apart (e f : Ed) : Prop := ∀ t, active e t → active f t → atX e t ≠ atX f t

def Good (E : Finset Ed) (e : Ed) : Prop := ∃ f ∈ E, f.1 = e.1 ∧ sl e < sl f

/-- Two active graph edges cannot swap top-to-bottom order without crossing. -/
theorem le_of_apart {e f : Ed} {t u : ℝ}
    (ha : apart e f) (het : e.1.1 ≤ t) (hft : f.1.1 ≤ t) (htu : t < u)
    (heu : u < e.2.1) (hfu : u < f.2.1) (hy : atX e u < atX f u) : atX e t ≤ atX f t := by
  by_contra! h
  let d := fun x ↦ atX e x - atX f x
  have hdt : 0 < d t := sub_pos.mpr h
  have hdu : d u < 0 := sub_neg.mpr hy
  -- continuity across [t,u]
  have hcont : Continuous d := (atX_cts e).sub (atX_cts f)
  have hv0 : 0 ∈ Set.Icc (d u) (d t) := ⟨hdu.le, hdt.le⟩
  obtain ⟨v, hv, hz⟩ := intermediate_value_Icc' htu.le hcont.continuousOn hv0
  have htv : t < v := hv.1.lt_of_ne (fun heq ↦ (hdt.ne' (heq ▸ hz)))
  have hvu : v < u := hv.2.lt_of_ne (fun heq ↦ (hdu.ne (heq ▸ hz)))
  exact ha v ⟨het.trans_lt htv,hvu.trans heu⟩ ⟨hft.trans_lt htv,hvu.trans hfu⟩ (sub_eq_zero.mp hz)


/-- Strict slope comparison for two edges with a common left endpoint. -/
theorem height_lt_iff {e f : Ed} (h : f.1 = e.1) {x : ℝ} (hx : e.1.1 < x) :
    atX e x < atX f x ↔ sl e < sl f := by
  simp only [atX, h, add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left (sub_pos.mpr hx)]

structure Clean (V : Finset Pt) (E : Finset Ed) : Prop where
  edges : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1.1 < e.2.1
  xinj : Set.InjOn (fun p : Pt ↦ p.1) (V : Set Pt)
  clear : ∀ e ∈ E, ∀ p ∈ V, active e p.1 → atX e p.1 ≠ p.2

structure Fan (V : Finset Pt) (E : Finset Ed) (e : Ed) where
  nxt : Ed
  hit : Pt
  m1 : e ∈ E
  m2 : nxt ∈ E
  mh : hit ∈ V
  left : nxt.1 = e.1
  slope : sl e < sl nxt
  adjacent : ∀ g ∈ E, g.1 = e.1 → sl e < sl g → sl nxt ≤ sl g
  before : e.1.1 < hit.1
  after1 : hit.1 ≤ e.2.1
  after2 : hit.1 ≤ nxt.2.1
  below : atX e hit.1 ≤ hit.2
  above : hit.2 ≤ atX nxt hit.1
  earliest : ∀ p ∈ V, e.1.1 < p.1 → p.1 ≤ e.2.1 → p.1 ≤ nxt.2.1 →
    atX e p.1 ≤ p.2 → p.2 ≤ atX nxt p.1 → hit.1 ≤ p.1

private theorem fan_ne {V E} {e : Ed} (hVE : Clean V E) (he : e ∈ E) (hg : Good E e) :
    Nonempty (Fan V E e) := by
  classical
  let T := E.filter (fun f ↦ f.1 = e.1 ∧ sl e < sl f)
  have ht : T.Nonempty := by
    obtain ⟨f, hf, hl, hs⟩ := hg
    exact ⟨f, Finset.mem_filter.mpr ⟨hf, hl, hs⟩⟩
  obtain ⟨f, hfT, hfmin⟩ := T.exists_min_image sl ht
  rcases Finset.mem_filter.mp hfT with ⟨hf, hl, hs⟩
  have hadj : ∀ g∈E, g.1=e.1 → sl e<sl g → sl f ≤ sl g :=
    fun g hg1 hg2 hg3 ↦ hfmin g (Finset.mem_filter.mpr ⟨hg1,hg2,hg3⟩)
  let P (p : Pt) := e.1.1 < p.1 ∧ p.1 ≤ e.2.1 ∧ p.1 ≤ f.2.1 ∧ atX e p.1 ≤ p.2 ∧ p.2 ≤ atX f p.1
  have hei := (hVE.edges _ he).2.2
  have hfi := (hVE.edges _ hf).2.2
  have hPn : (V.filter P).Nonempty := by
    by_cases hle : e.2.1 ≤ f.2.1
    · exact ⟨e.2, Finset.mem_filter.mpr ⟨(hVE.edges _ he).2.1, hei, le_rfl, hle, (atX_right hei).le,
        (atX_right hei) ▸ ((height_lt_iff hl hei).mpr hs).le⟩⟩
    · have h' : e.1.1 < f.2.1 := hl ▸ hfi
      exact ⟨f.2, Finset.mem_filter.mpr ⟨(hVE.edges _ hf).2.1, h', le_of_lt (lt_of_not_ge hle), le_rfl,
        (atX_right hfi) ▸ ((height_lt_iff hl h').mpr hs).le, (atX_right hfi).symm.le⟩⟩
  obtain ⟨z, hz, hzmin⟩ := (V.filter P).exists_min_image Prod.fst hPn
  rcases Finset.mem_filter.mp hz with ⟨hz, h₁, h₂, h₃, h₄, h₅⟩
  exact ⟨⟨f,z,he,hf,hz,hl,hs,hadj,h₁,h₂,h₃,h₄,h₅,
    fun p hP a b c d g ↦ hzmin _ (Finset.mem_filter.mpr ⟨hP,a,b,c,d,g⟩)⟩⟩

/-- Until a wedge hits its first subsequent vertex, no active edge lies in its interior. -/
theorem Fan.empty {V E} {e : Ed} (W : Fan V E e) (hVE : Clean V E)
    (ha : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → apart e f)
    {u : ℝ} (h1 : e.1.1 < u) (h2 : u < W.hit.1)
    {g : Ed} (hg : g ∈ E) (hact : active g u) : ¬(atX e u < atX g u ∧ atX g u < atX W.nxt u) := by
  rintro ⟨hL,hR⟩
  have heu := h2.trans_le W.after1
  have hfu := h2.trans_le W.after2
  have ha₁ := ha e W.m1 g hg (fun h ↦ hL.ne (congrArg (atX · u) h))
  have ha₂ := ha g hg W.nxt W.m2 (fun h ↦ hR.ne (congrArg (atX · u) h))
  by_cases hgl : g.1.1 ≤ e.1.1
  · have zl := le_of_apart ha₁ le_rfl hgl h1 heu hact.2 hL
    have zr := le_of_apart ha₂ hgl (by rw [W.left]) h1 hact.2 hfu hR
    simp only [atX_left] at zl
    rw [show atX W.nxt e.1.1 = e.1.2 by simpa only [W.left] using atX_left W.nxt] at zr
    have eq := le_antisymm zr zl
    have hx := eq_of_le_of_not_lt hgl (fun hlt ↦ (hVE.clear _ hg _ (hVE.edges _ W.m1).1
      ⟨hlt, h1.trans hact.2⟩) eq)
    have hge := hVE.xinj (hVE.edges _ hg).1 (hVE.edges _ W.m1).1 hx
    exact (W.adjacent _ hg hge ((height_lt_iff hge h1).mp hL)).not_gt
      ((height_lt_iff (W.left.trans hge.symm) (hge ▸ h1)).mp hR)
  · have hel : e.1.1 < g.1.1 := lt_of_not_ge hgl
    have zl := le_of_apart ha₁ hel.le le_rfl hact.1 heu hact.2 hL
    have zr := le_of_apart ha₂ le_rfl (by simpa only [W.left] using hel.le) hact.1 hact.2 hfu hR
    rw [atX_left] at zl zr
    exact (hact.1.trans h2).not_ge (W.earliest _ (hVE.edges _ hg).1 hel (hact.1.trans heu).le
      (hact.1.trans hfu).le zl zr)


def Fan.label {V E} {e : Ed} (W : Fan V E e) : Pt × Bool :=
  (W.hit, decide (W.hit.2 < atX W.nxt W.hit.1))

private lemma Fan.overlap {V E} {e g : Ed} (W : Fan V E e) (Z : Fan V E g)
    (hVE : Clean V E) (ha : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → apart e f)
    {t y : ℝ} (hx : e.1.1 < t ∧ t < W.hit.1) (hz : g.1.1 < t ∧ t < Z.hit.1)
    (hyw : atX e t < y ∧ y < atX W.nxt t) (hyz : atX g t < y ∧ y < atX Z.nxt t) : e = g := by
  by_contra hne
  have hae : active e t := ⟨hx.1,hx.2.trans_le W.after1⟩
  have hag : active g t := ⟨hz.1,hz.2.trans_le Z.after1⟩
  rcases lt_or_gt_of_ne (ha e W.m1 g Z.m1 hne t hae hag) with hl | hr
  · exact W.empty hVE ha hx.1 hx.2 Z.m1 hag ⟨hl,hyz.1.trans hyw.2⟩
  · exact Z.empty hVE ha hz.1 hz.2 W.m1 hae ⟨hr,hyw.1.trans hyz.2⟩

private lemma Fan.inj {V E} {e g : Ed} (W : Fan V E e) (Z : Fan V E g)
    (hVE : Clean V E) (ha : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → apart e f)
    (heq : W.label = Z.label) : e = g := by
  have hh : W.hit = Z.hit := congrArg Prod.fst heq
  have hc := congrArg Prod.snd heq
  simp only [Fan.label, decide_eq_decide] at hc
  obtain ⟨y, hyw1, hyw2, hyz1, hyz2⟩ : ∃ y, atX e W.hit.1 < y ∧ y < atX W.nxt W.hit.1 ∧
      atX g W.hit.1 < y ∧ y < atX Z.nxt W.hit.1 := by
    by_cases he : W.hit.2 < atX W.nxt W.hit.1
    · have hz : W.hit.2 < atX Z.nxt W.hit.1 := by simpa only [hh] using hc.mp he
      obtain ⟨y, hy, ht⟩ := exists_between (lt_min he hz)
      exact ⟨y, W.below.trans_lt hy, ht.trans_le (min_le_left ..),
        (hh ▸ Z.below).trans_lt hy, ht.trans_le (min_le_right ..)⟩
    · have hz := mt hc.mpr he
      have heqw := le_antisymm (le_of_not_gt he) W.above
      have heqz := le_antisymm (le_of_not_gt hz) Z.above
      have hwe : atX e W.hit.1 < W.hit.2 := heqw ▸ ((height_lt_iff W.left W.before).mpr W.slope)
      have hze : atX g W.hit.1 < W.hit.2 := by simpa only [hh, ←heqz] using
        ((height_lt_iff Z.left Z.before).mpr Z.slope)
      obtain ⟨y, ht, hy⟩ := exists_between (max_lt hwe hze)
      exact ⟨y, (le_max_left ..).trans_lt ht, heqw ▸ hy, (le_max_right ..).trans_lt ht,
        by simpa only [hh, heqz] using hy⟩
  have N {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f W.hit.1 < g W.hit.1) :
      ∀ᶠ t in nhdsWithin W.hit.1 (Set.Iio W.hit.1), f t < g t :=
    Eventually.filter_mono nhdsWithin_le_nhds ((isOpen_lt hf hg).mem_nhds h)
  have ht : ∀ᶠ t in nhdsWithin W.hit.1 (Set.Iio W.hit.1), t < W.hit.1 := self_mem_nhdsWithin
  suffices ∀ᶠ _t in nhdsWithin W.hit.1 (Set.Iio W.hit.1), e = g by exact this.exists.choose_spec
  filter_upwards [ht, N continuous_const continuous_id W.before,
    N continuous_const continuous_id (show g.1.1 < W.hit.1 by simpa only [hh] using Z.before),
    N (atX_cts _) continuous_const hyw1, N continuous_const (atX_cts _) hyw2,
    N (atX_cts _) continuous_const hyz1, N continuous_const (atX_cts _) hyz2] with t ht h₁ h₂ h₃ h₄ h₅ h₆
  exact W.overlap Z hVE ha ⟨h₁, ht⟩ ⟨h₂, hh ▸ ht⟩ ⟨h₃,h₄⟩ ⟨h₅,h₆⟩

/-- Sharp enough Euler-type bound via sweeping nonintersecting segments. -/
theorem sweep {V E} (hVE : Clean V E) (ha : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → apart e f) :
    E.card ≤ 3 * V.card := by
  classical
  let A := E.filter (Good E)
  let D := E.filter (fun e ↦ ¬Good E e)
  let fan (e : Ed) (h : e ∈ A) : Fan V E e := (fan_ne hVE (Finset.mem_filter.mp h).1
    (Finset.mem_filter.mp h).2).some
  let key (e : Ed) := if h : e ∈ A then (fan e h).label else ((0,0),false)
  have hA : A.card ≤ V.card * 2 := by
    have := Finset.card_le_card_of_injOn (s := A) (t := V ×ˢ (Finset.univ : Finset Bool)) key
      (fun e he ↦ by
        have he' : e ∈ A := he
        change key e ∈ _
        rw [show key e = (fan e he').label by simp only [key, dif_pos he']]
        exact Finset.mem_product.mpr ⟨(fan e he').mh, Finset.mem_univ _⟩)
      (fun e he g hg heq ↦ (fan e he).inj (fan g hg) hVE ha (by simpa only [key, dif_pos (show e ∈ A from he), dif_pos (show g ∈ A from hg)] using heq))
    simpa using this
  have hD : D.card ≤ V.card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun e he ↦ (hVE.edges _ (Finset.mem_filter.mp he).1).1) ?_
    intro e he g hg h
    have ⟨he, hne⟩ := Finset.mem_filter.mp he
    have ⟨hg, hng⟩ := Finset.mem_filter.mp hg
    change e.1 = g.1 at h
    have hsl : sl e = sl g := le_antisymm (le_of_not_gt (fun hs ↦ hng ⟨e,he,h,hs⟩))
      (le_of_not_gt (fun hs ↦ hne ⟨g,hg,h.symm,hs⟩))
    have hei := (hVE.edges _ he).2.2
    have hgi := (hVE.edges _ hg).2.2
    obtain ⟨t, ht, htr⟩ := exists_between (lt_min hei (h ▸ hgi))
    by_contra h'
    exact ha e he g hg h' t ⟨ht, htr.trans_le (min_le_left ..)⟩ ⟨h ▸ ht, htr.trans_le (min_le_right ..)⟩
      (by simp only [atX, h, hsl])
  have hcard : A.card + D.card = E.card := Finset.card_filter_add_card_filter_not _
  omega


end ST4
