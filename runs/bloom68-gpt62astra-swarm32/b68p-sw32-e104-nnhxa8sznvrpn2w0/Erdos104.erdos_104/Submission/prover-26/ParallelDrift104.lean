import Mathlib

/-! # Transversality by counting pairs of mark-clock samples in lattice strips -/
namespace Erdos104.ParallelDrift
open Finset
open scoped BigOperators

abbrev Cell := ℤ × ℤ

noncomputable def span (L : ℕ) : Finset ℤ := Icc (-(L : ℤ)) L

noncomputable def box (L : ℕ) : Finset Cell := (span L) ×ˢ (span L)

@[simp] theorem card_span (L : ℕ) : (span L).card = 2 * L + 1 := by
  rw [span, Int.card_Icc]; omega

@[simp] theorem card_box (L : ℕ) : (box L).card = (2*L+1)^2 := by
  simp [box, pow_two]

@[simp] theorem mem_box {L : ℕ} {p : Cell} : p ∈ box L ↔
    -(L : ℤ) ≤ p.1 ∧ p.1 ≤ L ∧ -(L : ℤ) ≤ p.2 ∧ p.2 ≤ L := by simp [box, span, and_assoc]

/-- Vertical error from a line with prescribed slope. -/
def off (m : ℝ) (p q : Cell) : ℝ :=
  (q.2 : ℝ) - p.2 - m * ((q.1 : ℝ) - p.1)

noncomputable def tube (L h : ℕ) (m : ℝ) (p : Cell) : Finset Cell := by
  classical exact (box L).filter fun q => |off m p q| ≤ h

theorem card_tube_le (L h : ℕ) (m : ℝ) (p : Cell) :
    (tube L h m p).card ≤ (2*L+1) * (2*h+2) := by
  classical
  let c (x : ℤ) : ℝ := p.2 + m * (x - p.1)
  let f (x : ℤ) : Finset Cell := {x} ×ˢ Icc (⌊c x⌋ - h) (⌊c x⌋ + h + 1)
  have hsub : tube L h m p ⊆ (span L).biUnion f := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hbox, hd⟩ := mem_filter.mp hz
    have hx : x ∈ span L := (mem_product.mp hbox).1
    refine mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,mem_Icc.mpr ?_⟩⟩
    have hd' : |(y : ℝ) - c x| ≤ h := by simpa [off,c,sub_add_eq_sub_sub] using hd
    obtain ⟨hlo,hhi⟩ := abs_le.mp hd'
    have hg := Int.floor_le (c x)
    have hh := Int.lt_floor_add_one (c x)
    constructor
    · exact_mod_cast (by linarith : (⌊c x⌋ : ℝ) - h ≤ y)
    · exact_mod_cast (by linarith : (y : ℝ) ≤ ⌊c x⌋ + h + 1)
  calc
    _ ≤ #((span L).biUnion f) := card_le_card hsub
    _ ≤ ∑ x ∈ span L, #(f x) := card_biUnion_le
    _ ≤ ∑ _x ∈ span L, (2*h+2) := sum_le_sum (fun x _ => by simp [f, Int.card_Icc]; omega)
    _ = _ := by simp

/-! Each cell has at most `cap` available track labels. Counting this list takes
care of multiplicities of *strands* without requiring a bounded spatial arc clock. -/
noncomputable def tokens {ι : Type*} (S : Finset Cell) (slots : Cell → Finset ι) :
    Finset (Cell × ι) := by
  classical exact S.biUnion fun p => (slots p).image fun i => (p,i)

@[simp] theorem mem_tokens {ι : Type*} {S : Finset Cell} {slots : Cell → Finset ι}
    {p : Cell} {i : ι} : (p,i) ∈ tokens S slots ↔ p ∈ S ∧ i ∈ slots p := by
  classical simp [tokens]

theorem card_tokens_le {ι : Type*} (S : Finset Cell) (slots : Cell → Finset ι) {cap : ℕ}
    (hc : ∀ p ∈ S, #(slots p) ≤ cap) : #(tokens S slots) ≤ S.card * cap := by
  classical
  calc
    _ ≤ ∑ p ∈ S, #((slots p).image fun i => (p,i)) := card_biUnion_le
    _ ≤ ∑ _p ∈ S, cap := sum_le_sum fun p hp => card_image_le.trans (hc _ hp)
    _ = _ := by simp

/-- Count ordered pairs of track-mark tokens with the second one lying in the
strip of the first track. No partition into rational direction bins is needed. -/
noncomputable def tokenPairs {ι : Type*} (L h : ℕ) (m : ι → ℝ) (slots : Cell → Finset ι) :
    Finset ((Cell × ι) × (Cell × ι)) := by
  classical exact (tokens (box L) slots).biUnion fun u =>
    (tokens (tube L h (m u.2) u.1) slots).image (fun v => (u,v))

@[simp] theorem mem_tokenPairs {ι : Type*} {L h : ℕ} {m : ι → ℝ} {slots : Cell → Finset ι}
    {p q : Cell} {i j : ι} : ((p,i),(q,j)) ∈ tokenPairs L h m slots ↔
      (p ∈ box L ∧ i ∈ slots p) ∧ ((q ∈ box L ∧ |off (m i) p q| ≤ h) ∧ j ∈ slots q) := by
  classical simp [tokenPairs,tube]

theorem card_tokenPairs_le {ι : Type*} (L h : ℕ) (m : ι → ℝ) (slots : Cell → Finset ι)
    {cap : ℕ} (hc : ∀ p, #(slots p) ≤ cap) :
    #(tokenPairs L h m slots) ≤ cap^2 * (2*L+1)^3 * (2*h+2) := by
  classical
  let T := tokens (box L) slots
  let f (u : Cell × ι) := tokens (tube L h (m u.2) u.1) slots
  have hT : T.card ≤ (2*L+1)^2 * cap := (card_box L) ▸ card_tokens_le _ _ (fun p _ => hc p)
  have hf u : (f u).card ≤ (2*L+1)*(2*h+2)*cap := (card_tokens_le _ _ (fun p _ => hc p)).trans
    (Nat.mul_le_mul_right _ (card_tube_le ..))
  calc
    _ ≤ ∑ u ∈ T, #((f u).image fun v => (u,v)) := card_biUnion_le
    _ ≤ ∑ _u ∈ T, (2*L+1)*(2*h+2)*cap := sum_le_sum (fun u _ => card_image_le.trans (hf u))
    _ = T.card * ((2*L+1)*(2*h+2)*cap) := by simp
    _ ≤ ((2*L+1)^2*cap) * ((2*L+1)*(2*h+2)*cap) := Nat.mul_le_mul_right _ hT
    _ = _ := by ring

/-- Finite parallel-slope count. For each good site `q`, `A q,B q` are samples
of at least `R` distinct future marked sites on its two chosen strands `a q,b q`.
The only geometric hypothesis is the strip containing every ordered pair of samples.
The preferred slope may vary arbitrarily from one chosen strand to another. -/
theorem strip_charge {ι : Type*} [DecidableEq ι] (S : Finset Cell) (a b : Cell → ι)
    (slots : Cell → Finset ι) (m : ι → ℝ) (A B : Cell → Finset Cell)
    {L h R cap co : ℕ} (hc : ∀ p, #(slots p) ≤ cap)
    (hco : ∀ i j, #(S.filter fun q => a q = i ∧ b q = j) ≤ co)
    (hsizes : ∀ q ∈ S, R ≤ (A q).card ∧ R ≤ (B q).card)
    (hA : ∀ q ∈ S, ∀ p ∈ A q, p ∈ box L ∧ a q ∈ slots p)
    (hB : ∀ q ∈ S, ∀ t ∈ B q, t ∈ box L ∧ b q ∈ slots t)
    (hstrip : ∀ q ∈ S, ∀ p ∈ A q, ∀ t ∈ B q, |off (m (a q)) p t| ≤ h) :
    S.card * R^2 ≤ co * cap^2 * (2*L+1)^3 * (2*h+2) := by
  classical
  let P := tokenPairs L h m slots
  let rel (q : Cell) (u : (Cell × ι) × (Cell × ι)) := u.1.2 = a q ∧ u.2.2 = b q
  have h : S.card * R^2 ≤ P.card * co := by
    apply card_mul_le_card_mul rel
    · intro q hq
      let f (pt : Cell × Cell) : (Cell × ι) × (Cell × ι) := ((pt.1, a q),(pt.2, b q))
      have hfinj : Function.Injective f := by
        intro x y xy; exact congrArg (fun z => (z.1.1, z.2.1)) xy
      have hsub : ((A q ×ˢ B q).image f) ⊆ P.bipartiteAbove rel q := by
        intro z hz
        obtain ⟨⟨p,t⟩,hpt,rfl⟩ := mem_image.mp hz
        obtain ⟨hp,ht⟩ := mem_product.mp hpt
        refine (mem_bipartiteAbove _).mpr ⟨mem_tokenPairs.mpr ?_,rfl,rfl⟩
        obtain ⟨ht', hb⟩ := hB _ hq _ ht
        exact ⟨hA _ hq _ hp, ⟨ht', hstrip _ hq _ hp _ ht⟩,hb⟩
      calc
        _ ≤ (A q).card * (B q).card := by simpa [pow_two] using Nat.mul_le_mul (hsizes q hq).1 (hsizes q hq).2
        _ = #((A q ×ˢ B q).image f) := by rw [card_image_of_injective _ hfinj, card_product]
        _ ≤ _ := card_le_card hsub
    · intro p _
      refine (card_le_card (t := S.filter fun q => a q = p.1.2 ∧ b q = p.2.2) ?_).trans (hco ..)
      intro q hq
      obtain ⟨hq, hqa, hqb⟩ := (mem_bipartiteBelow _).mp hq
      exact mem_filter.mpr ⟨hq, hqa.symm, hqb.symm⟩
  exact h.trans ((Nat.mul_le_mul_right _ (card_tokenPairs_le _ _ _ _ hc)).trans_eq (by ring))

/-- Data for the horizontal slope chart, with any prescribed pair of roles.
The abstract strand type can distinguish components representing the same true label.
Only the laws of the `goodMask` events need be stationary; for example strand names
can change when re-rooting. -/
structure Chart (ι : Type*) where
  slots : Cell → Finset ι
  mask : Cell → Prop
  l : Cell → ι
  r : Cell → ι
  x : Cell → ℕ → Cell
  y : Cell → ℕ → Cell
  v : Cell → ℝ × ℝ
  w : Cell → ℝ × ℝ
  slope : ι → ℝ

/-- A strip trace of error at most `e`. -/
def Tracks (p q : Cell) (v : ℝ × ℝ) (n : ℕ) (e : ℝ) : Prop :=
  |(p.1 : ℝ) - q.1 - n * v.1| ≤ e ∧ |(p.2 : ℝ) - q.2 - n * v.2| ≤ e

/-- Good roots with a uniform bound on deviations. -/
def Chart.goodMask {ι : Type*} (D : Chart ι) (ε : ℝ) (T : ℕ) (q : Cell) : Prop :=
  D.mask q ∧ ∀ n : ℕ, Tracks (D.x q n) q (D.v q) n (ε*n + T) ∧
    Tracks (D.y q n) q (D.w q) n (ε*n + T)

/-- Structural assumptions on actual parallel roots having bounded mark-clock speeds. -/
structure Chart.Valid {ι : Type*} (D : Chart ι) (V cap co : ℕ) : Prop where
  slots_le : ∀ t, #(D.slots t) ≤ cap
  pair_le : ∀ (s : Finset Cell) i j,
    (∀ q ∈ s, D.mask q ∧ D.l q = i ∧ D.r q = j) → s.card ≤ co
  injL : ∀ q, D.mask q → Function.Injective (D.x q)
  injR : ∀ q, D.mask q → Function.Injective (D.y q)
  memL : ∀ q, D.mask q → ∀ n, D.l q ∈ D.slots (D.x q n)
  memR : ∀ q, D.mask q → ∀ n, D.r q ∈ D.slots (D.y q n)
  boundedL : ∀ q, D.mask q → |(D.v q).1| ≤ V ∧ |(D.v q).2| ≤ V
  boundedR : ∀ q, D.mask q → |(D.w q).1| ≤ V ∧ |(D.w q).2| ≤ V
  chartL : ∀ q, D.mask q → |D.slope (D.l q)| ≤ 1
  slopeL : ∀ q, D.mask q → (D.v q).2 = (D.slope (D.l q)) * (D.v q).1
  slopeR : ∀ q, D.mask q → (D.w q).2 = (D.slope (D.l q)) * (D.w q).1

theorem Tracks.mono {p q v n e e'} (h : Tracks p q v n e) (h' : e ≤ e') : Tracks p q v n e' :=
  ⟨h.1.trans h', h.2.trans h'⟩

private theorem coord_box {p q : ℤ} {v : ℝ} {n R V : ℕ}
    (hlo : -(R : ℤ) ≤ q) (hhi : q ≤ R) (hn : n ≤ R) (hv : |v| ≤ V)
    (hd : |(p : ℝ) - q - n * v| ≤ 2 * (R : ℝ)) :
    -(((V+3)*R : ℕ) : ℤ) ≤ p ∧ p ≤ ((V+3)*R : ℕ) := by
  have hqn : -(R : ℝ) ≤ q := by exact_mod_cast hlo
  have hqp : (q : ℝ) ≤ R := by exact_mod_cast hhi
  have hnr : (n : ℝ) ≤ R := by exact_mod_cast hn
  have hvb : |(n : ℝ) * v| ≤ R * V := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul hnr hv (abs_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨hnt,hnp⟩ := abs_le.mp hvb
  obtain ⟨hdt,hdp⟩ := abs_le.mp hd
  have hlo' : -(((V+3)*R : ℕ) : ℝ) ≤ p := by push_cast; nlinarith
  have hhi' : (p : ℝ) ≤ ((V+3)*R : ℕ) := by push_cast; nlinarith
  exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩

private theorem tracks_in_box {p q v n e R V} (h : Tracks p q v n e) (hn : n ≤ R)
    (hq : q ∈ box R) (hv : |v.1| ≤ (V : ℕ) ∧ |v.2| ≤ V) (hd : e ≤ 2 * (R : ℝ)) :
    p ∈ box ((V+3)*R) := by
  have hh := h.mono hd
  obtain ⟨hx0,hx1,hy0,hy1⟩ := mem_box.mp hq
  obtain ⟨hxp,hxq⟩ := coord_box hx0 hx1 hn hv.1 hh.1
  obtain ⟨hyp,hyq⟩ := coord_box hy0 hy1 hn hv.2 hh.2
  exact mem_box.mpr ⟨hxp,hxq,hyp,hyq⟩

private theorem tracks_off {p q v n e} (h : Tracks p q v n e) {m : ℝ} (hm : |m| ≤ 1)
    (hv : v.2 = m * v.1) : |off m q p| ≤ 2*e := by
  have hr : off m q p = ((p.2:ℝ)-q.2-n*v.2) - m*((p.1:ℝ)-q.1-n*v.1) := by
    dsimp [off]; rw [hv]; ring
  rw [hr]
  calc
    _ ≤ |(p.2:ℝ)-q.2-n*v.2| + |m*((p.1:ℝ)-q.1-n*v.1)| := abs_sub _ _
    _ ≤ e + 1 * e := by rw [abs_mul]; gcongr <;> first | exact h.1 | exact h.2
    _ = _ := by ring

noncomputable def Chart.window {ι : Type*} (D : Chart ι) (ε : ℝ) (T R : ℕ) : Finset Cell := by
  classical exact (box R).filter (D.goodMask ε T)

/-- Main deterministic bound with trace errors `ε·n+T`, valid without any distributional
or step moment hypotheses. -/
theorem Chart.window_bound {ι : Type*} (D : Chart ι) {V cap co : ℕ} (hd : D.Valid V cap co)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) {T R : ℕ} (hTR : T ≤ R) :
    (D.window ε T R).card * R^2 ≤ co * cap^2 * (2*((V+3)*R)+1)^3 * (2*(4*⌈ε*R+T⌉₊)+2) := by
  classical
  let A (q : Cell) := (range R).image (D.x q)
  let B (q : Cell) := (range R).image (D.y q)
  let S := D.window ε T R
  let E := ε * (R : ℝ) + T
  have get {q : Cell} (hq : q ∈ S) : q ∈ box R ∧ D.goodMask ε T q := mem_filter.mp hq
  have he (n : ℕ) (hn : n < R) : ε*n+T ≤ E := by dsimp [E]; gcongr
  have hd' : E ≤ 2*R := by
    have htr : (T : ℝ) ≤ R := by exact_mod_cast hTR
    dsimp [E]; nlinarith [mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg (α := ℝ) R)]
  apply strip_charge S D.l D.r D.slots D.slope A B hd.slots_le
  · intro i j; apply hd.pair_le _ i j
    intro q hq; obtain ⟨hq,hl,hr⟩ := mem_filter.mp hq
    exact ⟨(get hq).2.1, hl, hr⟩
  · intro q hq
    simp [A,B, card_image_of_injective _ (hd.injL _ (get hq).2.1),
      card_image_of_injective _ (hd.injR _ (get hq).2.1)]
  · intro q hq p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    have hg := (get hq).2
    exact ⟨tracks_in_box ((hg.2 n).1) (mem_range.mp hn).le (get hq).1 (hd.boundedL _ hg.1)
      ((he n (mem_range.mp hn)).trans hd'), hd.memL _ hg.1 _⟩
  · intro q hq p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    have hg := (get hq).2
    exact ⟨tracks_in_box ((hg.2 n).2) (mem_range.mp hn).le (get hq).1 (hd.boundedR _ hg.1)
      ((he n (mem_range.mp hn)).trans hd'), hd.memR _ hg.1 _⟩
  · intro q hq p hp t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    have hg := (get hq).2
    have h₁ := tracks_off (((hg.2 n).1).mono (he _ (mem_range.mp hn))) (hd.chartL _ hg.1) (hd.slopeL _ hg.1)
    have h₂ := tracks_off (((hg.2 k).2).mono (he _ (mem_range.mp hk))) (hd.chartL _ hg.1) (hd.slopeR _ hg.1)
    have hdiff : off (D.slope (D.l q)) (D.x q n) (D.y q k) =
        off (D.slope (D.l q)) q (D.y q k) - off (D.slope (D.l q)) q (D.x q n) := by dsimp [off]; ring
    rw [hdiff]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ 2*E+2*E := add_le_add h₂ h₁
      _ ≤ _ := by push_cast; linarith [Nat.le_ceil E]

noncomputable def stripConst (V cap co : ℕ) : ℝ := co * (cap:ℝ)^2 * (2*((V:ℝ)+3)+1)^3

theorem Chart.window_fraction {ι : Type*} (D : Chart ι) {V cap co : ℕ} (hd : D.Valid V cap co)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) {T R : ℕ} (hTR : T ≤ R) (hR : 0 < R) :
    ((D.window ε T R).card : ℝ) ≤ ((box R).card : ℝ) * (stripConst V cap co *
      (8*ε + (8*(T:ℝ)+10)/(R:ℝ))) := by
  let E := ε * R + T
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hRone : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm : ((D.window ε T R).card : ℝ) * R^2 ≤ co * (cap:ℝ)^2 *
      (2*(((V:ℝ)+3)*R)+1)^3 * (2*(4*(⌈E⌉₊:ℝ))+2) := by exact_mod_cast D.window_bound hd hε hε' hTR
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hsize : 2*(((V:ℝ)+3)*R)+1 ≤ (2*((V:ℝ)+3)+1)*R := by nlinarith only [hRone]
  have hceil : 2*(4*(⌈E⌉₊:ℝ))+2 ≤ (8*ε*(R:ℝ)+8*T+10) := by
    have := Nat.ceil_lt_add_one he; dsimp [E] at this; linarith
  have h1 : ((D.window ε T R).card : ℝ) ≤ (R:ℝ)^2 * (stripConst V cap co * (8*ε + (8*(T:ℝ)+10)/(R:ℝ))) := by
    apply le_of_mul_le_mul_right (a := (R:ℝ)^2) _ (sq_pos_of_pos hR')
    calc
      _ ≤ _ := hm
      _ ≤ co*(cap:ℝ)^2 * ((2*((V:ℝ)+3)+1)*R)^3 * (8*ε*(R:ℝ)+8*T+10) := by gcongr
      _ = _ := by dsimp [stripConst]; field_simp; ring
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by unfold stripConst; positivity)
  simp only [card_box]; push_cast
  gcongr; linarith

open MeasureTheory Filter Topology

/-- Expectation of a translated mask in a finite window; no ergodicity or moment
assumptions beyond the probability law. -/
theorem Chart.mean_window {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Chart ι) (ε : ℝ) (T R : ℕ)
    (hb : ∀ q, MeasurableSet {ω | (D ω).goodMask ε T q})
    (hs : ∀ q, μ {ω | (D ω).goodMask ε T q} = μ {ω | (D ω).goodMask ε T 0}) :
    (∫ ω, (((D ω).window ε T R).card : ℝ) ∂μ) =
      ((box R).card : ℝ) * μ.real {ω | (D ω).goodMask ε T 0} := by
  classical
  let s (q : Cell) := {ω | (D ω).goodMask ε T q}
  have hfun (ω : Ω) : (((D ω).window ε T R).card : ℝ) =
      ∑ q ∈ box R, (s q).indicator (fun _ => (1 : ℝ)) ω := by
    simp [Chart.window, Set.indicator_apply,s]
  simp_rw [hfun]
  rw [integral_finsetSum _ (fun q _ => (integrable_const (1:ℝ)).indicator (hb q))]
  simp_rw [integral_indicator_const (1:ℝ) (hb _), smul_eq_mul, mul_one]
  change (∑ q ∈ box R, (μ (s q)).toReal) = _
  simp_rw [show ∀ q, μ (s q) = μ (s 0) from hs]
  simp [s, Measure.real]

private theorem Chart.integrable_window {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Ω → Chart ι) (ε : ℝ) (T R : ℕ) (hb : ∀ q, MeasurableSet {ω | (D ω).goodMask ε T q}) :
    Integrable (fun ω => (((D ω).window ε T R).card : ℝ)) μ := by
  classical
  convert! integrable_finsetSum (box R) (fun q _ => (integrable_const (μ := μ) (1:ℝ)).indicator (hb q)) using 1
  ext; simp [Chart.window,Set.indicator_apply]

/-- A fixed stationary mask with uniform finite-error term has probability O(ε) when
its two mark-clock drifts are parallel and represented in the same slope chart. -/
theorem Chart.goodMask_measure_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Chart ι) {V cap co : ℕ} (hv : ∀ᵐ ω ∂μ, (D ω).Valid V cap co)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (T : ℕ)
    (hb : ∀ q, MeasurableSet {ω | (D ω).goodMask ε T q})
    (hs : ∀ q, μ {ω | (D ω).goodMask ε T q} = μ {ω | (D ω).goodMask ε T 0}) :
    μ.real {ω | (D ω).goodMask ε T 0} ≤ stripConst V cap co * (8*ε) := by
  have ht : Tendsto (fun R : ℕ => (8*(T:ℝ)+10) / (R:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim := ht.const_add (8*ε) |>.const_mul (stripConst V cap co)
  rw [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 1] with R hTR hR
  have hmono := integral_mono_ae (Chart.integrable_window μ D ε T R hb)
    (integrable_const (((box R).card : ℝ) * (stripConst V cap co * (8*ε + (8*(T:ℝ)+10)/(R:ℝ)))))
    (by filter_upwards [hv] with ω hω; exact (D ω).window_fraction hω hε hε' hTR hR)
  rw [Chart.mean_window μ D ε T R hb hs, integral_const] at hmono
  simp only [probReal_univ, one_smul] at hmono
  apply le_of_mul_le_mul_left hmono
  simp; positivity

/-- A mark-clock law of large numbers from the indicated rank site. -/
def Drifts (x : ℕ → Cell) (q : Cell) (v : ℝ × ℝ) : Prop :=
  Tendsto (fun n : ℕ => ((x n).1 - q.1 : ℝ) / n) atTop (𝓝 v.1) ∧
  Tendsto (fun n : ℕ => ((x n).2 - q.2 : ℝ) / n) atTop (𝓝 v.2)

private theorem coord_exists_bound {f : ℕ → ℝ} {v : ℝ}
    (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n : ℕ, |f n - n*v| ≤ ε*n + T := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hf ε hε
  let E (n : ℕ) := |f n - n*v|
  let T := ⌈∑ k ∈ range (N+1), E k⌉₊
  refine ⟨T,fun n => ?_⟩
  by_cases hn : n < N+1
  · refine (Finset.single_le_sum (f := E) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)).trans ?_
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdist := hN n (by omega)
    rw [Real.dist_eq] at hdist
    have hex : f n - n*v = (f n / n - v)*n := by field_simp
    rw [hex, abs_mul, abs_of_pos hpos]
    nlinarith [mul_le_mul_of_nonneg_right hdist.le hpos.le, Nat.cast_nonneg (α := ℝ) T]

theorem Drifts.exists_tracks {x q v} (h : Drifts x q v) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n : ℕ, Tracks (x n) q v n (ε*n+T) := by
  obtain ⟨T₁,h₁⟩ := coord_exists_bound h.1 hε
  obtain ⟨T₂,h₂⟩ := coord_exists_bound h.2 hε
  refine ⟨T₁+T₂, fun n => ⟨(h₁ _).trans ?_,(h₂ _).trans ?_⟩⟩ <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) T₁,Nat.cast_nonneg (α := ℝ) T₂]

theorem Chart.exists_goodMask {ι : Type*} (D : Chart ι) {q : Cell} (hq : D.mask q)
    (hx : Drifts (D.x q) q (D.v q)) (hy : Drifts (D.y q) q (D.w q)) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ, D.goodMask ε T q := by
  obtain ⟨T₁,h₁⟩ := hx.exists_tracks he
  obtain ⟨T₂,h₂⟩ := hy.exists_tracks he
  refine ⟨T₁+T₂,hq,fun n => ⟨(h₁ n).mono ?_,(h₂ n).mono ?_⟩⟩ <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) T₁,Nat.cast_nonneg (α := ℝ) T₂]

/-- In a stationary array with distinct mark-clock traces and bounded pair codegree,
a designated pair at the root cannot have parallel drifts in a bounded chart. Apply
a countable union in `V` and the two lattice-coordinate choices for all drift pairs.
Only the laws of countably many explicitly localizable events need be shift invariant.
In particular, one does NOT need a finite-direction distribution or integrability of
a squared intensity. -/
theorem Chart.mask_null {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Chart ι) {V cap co : ℕ} (hv : ∀ᵐ ω ∂μ, (D ω).Valid V cap co)
    (hconv : ∀ᵐ ω ∂μ, (D ω).mask 0 → Drifts ((D ω).x 0) 0 ((D ω).v 0) ∧
       Drifts ((D ω).y 0) 0 ((D ω).w 0))
    (hb : ∀ (k T : ℕ) q, MeasurableSet {ω | (D ω).goodMask (1/((k:ℝ)+1)) T q})
    (hs : ∀ (k T : ℕ) q, μ {ω | (D ω).goodMask (1/((k:ℝ)+1)) T q} =
        μ {ω | (D ω).goodMask (1/((k:ℝ)+1)) T 0}) : μ {ω | (D ω).mask 0} = 0 := by
  have hi (k : ℕ) : μ.real {ω | (D ω).mask 0} ≤ stripConst V cap co * (8*(1/((k:ℝ)+1))) := by
    let ε : ℝ := 1 / ((k:ℝ)+1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hε' : ε ≤ 1 := by dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    let s (T : ℕ) : Set Ω := {ω | (D ω).goodMask ε T 0}
    have hmono : Monotone s := by
      intro T U hTU ω hω
      obtain ⟨hm,hr⟩ := hω
      have hTU' : (T : ℝ) ≤ U := by exact_mod_cast hTU
      exact ⟨hm,fun n => ⟨((hr n).1).mono (by linarith),((hr n).2).mono (by linarith)⟩⟩
    have hfull : {ω | (D ω).mask 0} =ᵐ[μ] ⋃ T, s T := by
      filter_upwards [hconv] with ω hω
      apply propext
      change (D ω).mask 0 ↔ (ω ∈ (⋃ T, s T))
      simp only [Set.mem_iUnion]
      exact ⟨fun hm => (D ω).exists_goodMask hm (hω hm).1 (hω hm).2 hε, fun ⟨_,ht⟩ => ht.1⟩
    rw [measureReal_congr hfull]
    have hlim := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ j, s j))).comp (tendsto_measure_iUnion_atTop (μ := μ) hmono)
    exact le_of_tendsto' hlim fun T => D |> Chart.goodMask_measure_le μ (hv := hv) (ε := ε) (T := T) (hε := hε.le) (hε' := hε') (hb := hb k T) (hs := hs k T)
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (8 : ℝ) |>.const_mul (stripConst V cap co)
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  exact le_antisymm (by simpa only [mul_zero] using ge_of_tendsto' hlim hi) measureReal_nonneg

end Erdos104.ParallelDrift
