import Submission.BlockedEnd26

/-! # Direct high-or-low fixed-pin prefix obstruction

Low columns need not have positive density: arbitrarily large common low columns at each
finite prefix already give a generic column and let the low-palette obstruction run. In the
alternative, every finite pin prefix has a high column above every fixed height threshold
on a large set of stages. A unit-circle classifier with fewer than `t+1` omitted pins per
prefix then produces the *same circle on all long prefixes*: two candidate circles agree
at three of their first `2*t+3` distinct pin rows. No height rate or global thin-curve
count, and no joint large-stage event for infinitely many rows, is used.
-/

open Filter Finset
namespace Erdos104.HighLowEnd13

open ColGeneric25 RectCircle25 FixedPalette26
variable {R L I S A F : Type*}

noncomputable def lowWindow (V : R → Finset L) (h : R × L → ℕ) (D : ℕ) (r : R) : Finset L :=
  (V r).filter (fun b ↦ h (r,b) ≤ D)

/-- Either unboundedly many actual low columns remain at every finite prefix, at a common
height `D`, or arbitrarily high actual columns remain at every finite prefix. -/
theorem low_or_high (U : Ultrafilter R) (window : R → Finset L) (P : ℕ → R × L → Prop)
    (h : R × L → ℕ) (many : PrefixMany U (truePrefix window P)) :
    (∃ D, PrefixMany U (truePrefix (lowWindow window h D) P)) ∨
    ∀ m D : ℕ, ∀ᶠ r in U, ∃ b ∈ truePrefix window P m r, D < h (r,b) := by
  classical
  by_cases hl : ∃ D, PrefixMany U (truePrefix (lowWindow window h D) P)
  · exact Or.inl hl
  right
  intro m D
  have no : ¬PrefixMany U (truePrefix (lowWindow window h D) P) := fun H ↦ hl ⟨D,H⟩
  unfold PrefixMany at no
  push Not at no
  obtain ⟨k,n,hn⟩ := no
  filter_upwards [hn,many (max k m) n] with r hle hlt
  by_contra! hh
  apply hlt.not_ge
  apply le_trans (card_le_card ?_) hle
  intro b hb
  obtain ⟨hw,hp⟩ := mem_truePrefix.mp hb
  exact mem_truePrefix.mpr ⟨mem_filter.mpr ⟨hw, hh b (truePrefix_antitone window P r (le_max_right ..) hb)⟩,
    fun i hi ↦ hp i (hi.trans_le (le_max_left ..))⟩

open scoped Classical in
/-- Centers agreeing on most of a fixed long prefix coincide. -/
theorem centers_eq_of_prefix {pin : ℕ → A} {circ : S → Set A} (uni : ThreeUnique circ)
    (inj : Function.Injective pin) {m t : ℕ} (hm : 2*t+3 ≤ m) {s s' : S}
    (h : ((range m).filter fun n ↦ pin n ∉ circ s).card ≤ t)
    (h' : ((range m).filter fun n ↦ pin n ∉ circ s').card ≤ t) : s = s' := by
  classical
  let J := (range m).filter fun n ↦ pin n ∈ circ s ∧ pin n ∈ circ s'
  have hpos : 2 < J.card := by
    have H := Finset.card_filter_add_card_filter_not (s := range m) (fun n ↦ pin n ∈ circ s ∧ pin n ∈ circ s')
    have HT : ((range m).filter fun n ↦ ¬ (pin n ∈ circ s ∧ pin n ∈ circ s')).card ≤ t+t := by
      apply (card_le_card (t := ((range m).filter fun n ↦ pin n ∉ circ s) ∪
        ((range m).filter fun n ↦ pin n ∉ circ s')) ?_).trans ((card_union_le ..).trans (Nat.add_le_add h h'))
      intro n hn
      obtain ⟨hk,hs⟩ := mem_filter.mp hn
      by_cases he : pin n ∈ circ s
      · exact mem_union_right _ (mem_filter.mpr ⟨hk,fun hz ↦ hs ⟨he,hz⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hk,he⟩)
    change J.card + _ = _ at H
    rw [card_range] at H
    omega
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp hpos
  exact uni ⟨inj.ne hab,inj.ne hac,inj.ne hbc,(mem_filter.mp ha).2.1,(mem_filter.mp hb).2.1,
    (mem_filter.mp hc).2.1⟩ (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.2 (mem_filter.mp hc).2.2

open scoped Classical in
/-- If every sufficiently long prefix is almost contained in an unbanned center, a single
unbanned center contains infinitely many of the original pin IDs. -/
theorem circle_of_prefixes {T : Set I} {pin : I → A} {circ : S → Set A} (uni : ThreeUnique circ)
    (inj : Function.Injective pin) (f : ℕ ↪ I) (hf : ∀ n, f n ∈ T) (ban : Option S) (q t : ℕ)
    (h : ∀ m ≥ q, ∃ s : S, s ∉ ban ∧ ((range m).filter fun n ↦ pin (f n) ∉ circ s).card ≤ t) :
    ∃ s, s ∉ ban ∧ (T ∩ rows pin circ s).Infinite := by
  classical
  let d := max q (2*t+3)
  obtain ⟨s,hs,hd⟩ := h d (le_max_left ..)
  have all (m : ℕ) (hm : d ≤ m) : ((range m).filter fun n ↦ pin (f n) ∉ circ s).card ≤ t := by
    obtain ⟨s',_,ht⟩ := h m ((le_max_left ..).trans hm)
    have eq : s = s' := centers_eq_of_prefix uni (inj.comp f.injective) (le_max_right ..) hd
      ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hm))).trans ht)
    exact eq ▸ ht
  refine ⟨s,hs,?_⟩
  intro fin
  let m := d+t+fin.toFinset.card+1
  have off := all m (by dsimp [m]; omega)
  have card := Finset.card_filter_add_card_filter_not (s := range m) (fun n ↦ pin (f n) ∈ circ s)
  have lim : ((range m).filter fun n ↦ pin (f n) ∈ circ s).card ≤ fin.toFinset.card :=
    card_le_card_of_injOn f (fun n hn ↦ fin.mem_toFinset.mpr ⟨hf n,(mem_filter.mp hn).2⟩) f.injective.injOn
  rw [card_range] at card
  dsimp [m] at *
  omega

open scoped Classical in
/-- A geometric classifier only at high columns. Thresholds depend on the prescribed fixed
row list; both the window of validity and the chosen center may depend on that list. -/
def HighTest (U : Ultrafilter R) (e : Endpoint I R S A L) (pin : I → A) (circ : S → Set A)
    (h : R × L → ℕ) (q t : ℕ) : Prop := ∀ (f : ℕ ↪ I) (m : ℕ), q ≤ m → ∃ D : ℕ,
      ∀ᶠ r in U, ∀ b ∈ e.window r, D < h (r,b) → (∀ n < m, e.adj (f n) (r,b)) →
        ∃ s, e.point (r,b) ∈ circ s ∧ ((range m).filter fun n ↦ pin (f n) ∉ circ s).card ≤ t

/-- The sparse-height branch of the prefix dichotomy. -/
theorem escaping {U : Ultrafilter R} {e : Endpoint I R S A L} {pin : I → A} {circ : S → Set A}
    {h : R × L → ℕ} {q t : ℕ} (hi : HighTest U e pin circ h q t) (uni : ThreeUnique circ)
    (inj : Function.Injective pin) {T : Set I} (f : ℕ ↪ I) (hf : ∀ n, f n ∈ T) (ban : Option S)
    (high : ∀ m D : ℕ, ∀ᶠ r in U, ∃ b ∈ truePrefix e.window (fun n ↦ e.test circ ban (f n)) m r,
      D < h (r,b)) : ∃ s, s ∉ ban ∧ (T ∩ rows pin circ s).Infinite := by
  classical
  apply circle_of_prefixes uni inj f hf ban (max q 1) t
  intro m hm
  obtain ⟨D,H⟩ := hi f m ((le_max_left ..).trans hm)
  obtain ⟨r,hr,b,hb,hbD⟩ := (H.and (high m D)).exists
  obtain ⟨hwin,htest⟩ := mem_truePrefix.mp hb
  obtain ⟨s,hs,hrow⟩ := hr b hwin hbD (fun n hn ↦ (htest n hn).1)
  refine ⟨s,?_,hrow⟩
  exact fun hh ↦ (htest 0 ((le_max_right ..).trans hm)).2 s hh hs

variable [Field F] [CharZero F] [IsAlgClosed F]

/-- An unbounded supply of bounded-height columns on each prefix already suffices: the
low subwindow need not have uniformly positive density at the individual pin rows. -/
theorem low_prefix {U : Ultrafilter R} {a : I → Pin F} {A₀ : I → Finset F}
    (e : Role F I R L) (h : R × L → ℕ) (D M : ℕ) {T : Set I} (f : ℕ ↪ I) (hf : ∀ n, f n ∈ T)
    (ban : Option (F × F)) (az : Function.Injective (fun i => (a i).z))
    (aw : Function.Injective (fun i => (a i).w))
    (many : PrefixMany U (truePrefix (lowWindow e.window h D) (fun n ↦ e.endpoint.test splitUnit ban (f n))))
    (inj : ∀ᶠ r in U, Set.InjOn (fun b => point (e.jet (r,b))) (e.window r))
    (cap : ∀ᶠ r in U, ∀ b ∈ e.window r, h (r,b) ≤ D → (e.palette (r,b)).card ≤ M)
    (speed : ∀ i, ∀ᶠ r in U, ∀ b ∈ e.window r, e.adj i (r,b) →
      ActualSpeed (a i) (e.jet (r,b)) (A₀ i) (e.palette (r,b))) :
    ∃ s, s ∉ ban ∧ (T ∩ rows (fun i ↦ point (a i)) splitUnit s).Infinite := by
  classical
  let P n := e.endpoint.test splitUnit ban (f n)
  let X := paletteSlots M e.jet e.palette
  have trueRow (n : ℕ) : ∀ᶠ r in U, ∀ b ∈ lowWindow e.window h D r, P n (r,b) →
      Row (a (f n)) (A₀ (f n)) (fun s => X s (r,b)) := by
    filter_upwards [cap,speed (f n)] with r hr hs
    intro b hb hP
    obtain ⟨hw, hle⟩ := mem_filter.mp hb
    exact row_of_actual (hr b hw hle) (hs b hw hP.1)
  obtain ⟨V, support, trans, actual⟩ := pairGeneric_of_prefixMany (X := X) (lowWindow e.window h D) P
    many (inj.mono fun r hi ↦ hi.mono (Finset.filter_subset ..)) (a ∘ f) (A₀ ∘ f) trueRow
  let v := coord V X
  obtain ⟨o, o', onGeneric, onRows⟩ := GenericLens.unitCircle_finitelyGenerated trans
    (fun n => (a (f n)).z) (fun n => (a (f n)).w)
    (az.comp f.injective) (aw.comp f.injective) (fun n => (actual n).isSquare)
  let on (t : F × F) :=
    (v .z - algebraMap F (generated V X) t.1) * (v .w - algebraMap F (generated V X) t.2) = 1
  refine classified_of_cofinite (ban := ban) (s := (o,o')) f.injective hf on onGeneric ?_ onRows
  intro t ht
  apply off_unit_of_eventually (X := X) t.1 t.2
  filter_upwards [support.test 0] with x hx
  exact hx.2 t ht

/-- Unbounded-height role input parallel to `FixedPalette26.Role.Input`. The actual speed
hypotheses are identical; only the finite palette cap is relaxed to bounded-height columns.
For all high columns one instead has the direct geometric classifier on a long pin prefix. -/
structure Data (U : Ultrafilter R) (N : R → ℕ) (e : Role F I R L) (a : I → Pin F)
    (A₀ : I → Finset F) (h : R × L → ℕ) (q t W : ℕ) : Prop where
  upper : ∀ᶠ r in U, (e.window r).card ≤ W*N r
  injective : ∀ᶠ r in U, Set.InjOn (fun b => point (e.jet (r,b))) (e.window r)
  cap : ∀ D : ℕ, ∃ M : ℕ, ∀ᶠ r in U, ∀ b ∈ e.window r, h (r,b) ≤ D → (e.palette (r,b)).card ≤ M
  speed : ∀ i, ∀ᶠ r in U, ∀ b ∈ e.window r, e.adj i (r,b) →
    ActualSpeed (a i) (e.jet (r,b)) (A₀ i) (e.palette (r,b))
  high : HighTest U e.endpoint (fun i ↦ point (a i)) splitUnit h q t

/-- The single endpoint role classifies with optional one-circle exclusion, by a direct
high/low split AFTER selecting common prefixes. -/
theorem Data.classifies {U : Ultrafilter R} {N : R → ℕ} {e : Role F I R L} {a : I → Pin F}
    {A₀ : I → Finset F} {h : R × L → ℕ} {q t W : ℕ} (g : Data U N e a A₀ h q t W)
    (az : Function.Injective (fun i => (a i).z)) (aw : Function.Injective (fun i => (a i).w))
    (grow : Tendsto N U atTop) (uni : ThreeUnique (splitUnit (F := F))) :
    e.endpoint.Classifies U N (fun i ↦ point (a i)) splitUnit := by
  intro T ban hT _ d _ hd
  let P := e.endpoint.test splitUnit ban
  obtain ⟨f,hf,many⟩ := Fip25.exists_prefix_many T e.window P hT grow g.upper hd
  rcases low_or_high U e.window (fun n ↦ P (f n)) h many with ⟨D,HL⟩ | HE
  · obtain ⟨M, hc⟩ := g.cap D
    exact low_prefix e h D M f hf ban az aw HL g.injective hc g.speed
  · exact escaping g.high uni (fun _ _ ht ↦ az (congrArg Prod.fst ht)) f hf ban HE

/-- Complete two-role end, using f866-style high classification and f196-style palettes at
low height. Distinct points, actual centers and nonconstant marked speeds are all retained. -/
theorem impossible [Infinite I] {U : Ultrafilter R} {N : R → ℕ} {a : I → Pin F}
    {A₀ : I → Finset F} {L' : Type*} (b : Role F I R L) (c : Role F I R L')
    (stars : I → R → Finset (F × F)) {hb hc} {qb tb Wb qc tc Wc K : ℕ}
    (ib : Data U N b a A₀ hb qb tb Wb) (ic : Data U N c a A₀ hc qc tc Wc)
    (az : Function.Injective (fun i => (a i).z)) (aw : Function.Injective (fun i => (a i).w))
    (vb : b.endpoint.Valid stars U) (vc : c.endpoint.Valid stars U)
    (unique3 : ThreeUnique (splitUnit (F := F)))
    (proper : ∀ i, ∀ᶠ r in U, ∀ s ∈ stars i r,
      TrueStar splitUnit s (point (a i)) (b.endpoint.atMark i r s) (c.endpoint.atMark i r s))
    (grow : Tendsto N U atTop) (hK : 0 < K) (rich : ∀ i, ∀ᶠ r in U, N r ≤ K*(stars i r).card) : False :=
  no_rectangle vb vc (ib.classifies az aw grow unique3) (ic.classifies az aw grow unique3)
    (fun _ _ he ↦ az (congrArg Prod.fst he)) unique3 proper grow hK rich

end Erdos104.HighLowEnd13
