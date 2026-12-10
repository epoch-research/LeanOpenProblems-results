import Submission.P773GateData
import Submission.P773PeakEnergy

/-! # Signed records and endpoints from the native gate

Swap the label and the signed time without identifying records. At a fixed nonzero
horizontal displacement the positive coefficient divides its absolute value, and
its label determines the signed time. All three marks use the *same* native site
before applying the deterministic reciprocal grid of `P773PeakEnergy`.
-/

namespace P773Gate
noncomputable section
open Finset P773Native P773Fold

abbrev Signed := ℤ × (ℕ × ℕ)

/-- The oriented native lengths, in the order hypotenuse, difference leg, product leg. -/
def mnDir (p : ℕ × ℕ) : Dirs := ⟨p.1^2+p.2^2, p.1^2-p.2^2, 2*p.1*p.2⟩

/-- This is only a permutation of the tags, not an image of the times or the directions. -/
def signedRecords (E : Finset (ℕ × ℕ)) (N : ℕ) (f g w : ℤ → ℂ) (b : ℝ) : Finset Signed :=
  (goodRecords E mnDir N f g w b).map (Equiv.prodComm _ _).toEmbedding

@[simp] theorem signedRecords_card (E : Finset (ℕ × ℕ)) (N : ℕ) (f g w : ℤ → ℂ) (b : ℝ) :
    (signedRecords E N f g w b).card = (goodRecords E mnDir N f g w b).card := card_map _

variable {E : Finset (ℕ × ℕ)} {P N K : ℕ} {f g w : ℤ → ℂ} {b : ℝ} {r : Signed}

theorem mem_signedRecords : r ∈ signedRecords E N f g w b ↔
    r.2 ∈ E ∧ r.1 ∈ times N (mnDir r.2).q ∧ HighSite N (mnDir r.2) f g w r.1 b := by
  classical
  rw [signedRecords, mem_map_equiv]
  change (r.2, r.1) ∈ goodRecords E mnDir N f g w b ↔ _
  simp only [goodRecords, mem_filter, mem_product]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  have hw : (((2*N/(mnDir r.2).q : ℕ):ℤ)) ≤ ((2*N:ℕ):ℤ) := by
    exact_mod_cast Nat.div_le_self (2*N) (mnDir r.2).q
  exact Icc_subset_Icc (neg_le_neg hw) hw (mem_sdiff.mp h.2.1).1

/-- `true` selects the product leg; `false` the difference leg. -/
def legCoeff (productLeg : Bool) (c : Dirs) : ℕ := if productLeg then c.v else c.u

/-- Horizontals are exact signed integers, with no modular reduction. -/
def horizontal (a : Dirs → ℕ) (r : Signed) : ℤ := (a (mnDir r.2):ℤ)*r.1

private theorem scale_pos (H : Family E mnDir P N K) : 0 < P ∧ 0 < N := by
  have hk : 0 < K := lt_of_lt_of_le (by decide) H.bigK
  have hp : 0 < P := (pow_pos hk 4).trans_le H.short
  exact ⟨hp, H.scale ▸ pow_pos hp 32⟩

private theorem time_bounds {q : ℕ} {t : ℤ} (ht : t ∈ times N q) :
    t ≠ 0 ∧ |t| ≤ ((2*N/q : ℕ):ℤ) := by
  have h := mem_sdiff.mp ht
  exact ⟨fun he => h.2 (mem_singleton.mpr he), abs_le.mpr (mem_Icc.mp h.1)⟩

/-- The signed time and the pair bounds, without losing a sign or a shell power. -/
theorem signed_box (H : Family E mnDir P N K)
    (hpairs : ∀ i ∈ E, 1 ≤ i.2 ∧ i.2 < i.1 ∧ i.1 ≤ 4*P)
    (hr : r ∈ signedRecords E N f g w b) :
    r.1 ≠ 0 ∧ |r.1| ≤ ((2*N/P^2 : ℕ):ℤ) ∧
      1 ≤ r.2.2 ∧ r.2.2 < r.2.1 ∧ r.2.1 ≤ 4*P := by
  obtain ⟨hi,ht,-⟩ := mem_signedRecords.mp hr
  obtain ⟨hne,hle⟩ := time_bounds ht
  have hd : 2*N/(mnDir r.2).q ≤ 2*N/P^2 :=
    Nat.div_le_div_left (H.heights r.2 hi).1 (pow_pos (scale_pos H).1 2)
  exact ⟨hne, hle.trans (by exact_mod_cast hd), hpairs _ hi⟩

private theorem role_length {a : Dirs → ℕ} (ha : a ∈ ({Dirs.q, Dirs.u, Dirs.v} : Set _))
    {c : Dirs} (hc : c.Proper) : 0 < a c ∧ a c ≤ c.q := by
  have hpy := hc.2.2.2.2.2.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨hc.1, le_rfl⟩
  · exact ⟨hc.2.1, (Nat.pow_le_pow_iff_left two_ne_zero).mp (by omega)⟩
  · exact ⟨hc.2.2.1, (Nat.pow_le_pow_iff_left two_ne_zero).mp (by omega)⟩

/-- Every allowed coefficient gives a nonzero displacement of size at most `2*N`. -/
theorem signed_horizontal (H : Family E mnDir P N K) {a : Dirs → ℕ}
    (ha : a ∈ ({Dirs.q, Dirs.u, Dirs.v} : Set _)) (hr : r ∈ signedRecords E N f g w b) :
    horizontal a r ≠ 0 ∧ |horizontal a r| ≤ 2*(N:ℤ) := by
  obtain ⟨hi,ht,-⟩ := mem_signedRecords.mp hr
  obtain ⟨hne,hle⟩ := time_bounds ht
  obtain ⟨hpos,hq⟩ := role_length ha (H.proper r.2 hi)
  have hapos : (0:ℤ) < a (mnDir r.2) := Nat.cast_pos.mpr hpos
  have hnat := Nat.mul_div_le (2*N) (mnDir r.2).q
  refine ⟨mul_ne_zero hapos.ne' hne, ?_⟩
  rw [horizontal, abs_mul, abs_of_nonneg hapos.le]
  calc
    _ ≤ ((mnDir r.2).q:ℤ)*((2*N/(mnDir r.2).q : ℕ):ℤ) :=
      mul_le_mul (by exact_mod_cast hq) hle (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by exact_mod_cast hnat

/-- At one fixed signed horizontal, a label determines its time. The admissible
labels lie in at most `τ(|h|)` coefficient fibers. This lemma includes `h=0`
(the fiber is then empty), both signs, and the region outside the box. -/
theorem horizontal_cap (H : Family E mnDir P N K)
    (divCap : ∀ j : ℕ, 0 < j → j ≤ 2*N → j.divisors.card ≤ K)
    {a : Dirs → ℕ} (ha : a ∈ ({Dirs.q, Dirs.u, Dirs.v} : Set _)) (h : ℤ) :
    ((signedRecords E N f g w b).filter (fun r => horizontal a r = h)).card ≤ K^2 := by
  classical
  let S := (signedRecords E N f g w b).filter (fun r => horizontal a r = h)
  change S.card ≤ K^2
  by_cases hs : S.Nonempty
  · obtain ⟨r0,hr0⟩ := hs
    obtain ⟨hr,he⟩ := mem_filter.mp hr0
    obtain ⟨hne,hb⟩ := signed_horizontal H ha hr
    rw [he] at hne hb
    have hh : h.natAbs ≤ 2*N := by
      rw [← Int.natCast_natAbs] at hb; exact_mod_cast hb
    let F (j : ℕ) := E.filter (fun i => a (mnDir i) = j)
    have hmem (x : Signed) (hx : x ∈ S) : x.2 ∈ h.natAbs.divisors.biUnion F := by
      obtain ⟨hx',hex⟩ := mem_filter.mp hx
      have hd : a (mnDir x.2) ∣ h.natAbs := by
        rw [←hex, horizontal, Int.natAbs_mul]; simp
      exact mem_biUnion.mpr ⟨_, Nat.mem_divisors.mpr ⟨hd,(Int.natAbs_pos.mpr hne).ne'⟩,
        mem_filter.mpr ⟨(mem_signedRecords.mp hx').1, rfl⟩⟩
    have hinj : Set.InjOn Prod.snd (S : Set Signed) := by
      intro x hx y hy hxy
      obtain ⟨hx',heX⟩ := mem_filter.mp hx
      have heY := (mem_filter.mp hy).2
      have hpos := (role_length ha (H.proper _ (mem_signedRecords.mp hx').1)).1
      change x.2 = y.2 at hxy
      apply Prod.ext _ hxy
      apply mul_left_cancel₀ (a := (a (mnDir x.2):ℤ)) (Int.natCast_ne_zero.mpr hpos.ne')
      change (a (mnDir x.2):ℤ)*x.1 = _ at heX
      change (a (mnDir y.2):ℤ)*y.1 = _ at heY
      rw [←hxy] at heY
      exact heX.trans heY.symm
    calc
      _ ≤ _ := card_le_card_of_injOn Prod.snd (fun x hx => hmem x hx) hinj
      _ ≤ h.natAbs.divisors.card*K := card_biUnion_le_card_mul _ F K (fun j _ => H.fiber a ha j)
      _ ≤ _ := by simpa [sq] using Nat.mul_le_mul_right K (divCap _ (Int.natAbs_pos.mpr hne) hh)
  · simp [not_nonempty_iff_eq_empty.mp hs]

/-- Sum the horizontal cap in just the hypotenuse role. -/
theorem signed_upper (H : Family E mnDir P N K)
    (divCap : ∀ j : ℕ, 0 < j → j ≤ 2*N → j.divisors.card ≤ K) :
    (signedRecords E N f g w b).card ≤ K^3*N := by
  have hN := (scale_pos H).2
  have hK : 5 ≤ K := (by decide : 5 ≤ 65536).trans H.bigK
  have ha : Dirs.q ∈ ({Dirs.q, Dirs.u, Dirs.v} : Set _) := by simp
  have hbox (r) (hr : r ∈ signedRecords E N f g w b) :
      horizontal Dirs.q r ∈ MidpointCombGram773.box (2*N) := by
    apply mem_Icc.mpr; simpa using abs_le.mp (signed_horizontal H ha hr).2
  have hc := card_le_mul_card_image_of_maps_to hbox (K^2) (fun h _ => horizontal_cap H divCap ha h)
  have hB : (MidpointCombGram773.box (2*N)).card ≤ 5*N := by
    rw [MidpointCombGram773.box, Int.card_Icc]; omega
  calc
    _ ≤ _ := hc
    _ ≤ K^2*(5*N) := Nat.mul_le_mul_left _ hB
    _ ≤ K^2*(K*N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)
    _ = _ := by ring

abbrev cutoff (K : ℕ) : ℝ := 1/(K:ℝ)^96
abbrev markHeight (K : ℕ) : ℝ := 1/(K:ℝ)^97
abbrev gridSize (K N : ℕ) : ℕ := 32*K^96*N

/-- Zero off high sites; on a high site, one common ordinate for all roles. -/
def recordTheta (N : ℕ) (f g w : ℤ → ℂ) (b : ℝ) (r : Signed) : ℝ := by
  classical
  exact if h : HighSite N (mnDir r.2) f g w r.1 b then
    ordinate (sampleL N*(mnDir r.2).prod) (Classical.choose h) else 0

/-- Unrounded queries on a record. The three inequalities hold at one chosen `θ r`,
not at three independently chosen sites. -/
def JointHigh (N : ℕ) (f g w : ℤ → ℂ) (b : ℝ) (θ : Signed → ℝ) (r : Signed) : Prop :=
  b < av N f (horizontal Dirs.q r) (((mnDir r.2).q:ℝ)*θ r) ∧
  b < av N g (horizontal Dirs.u r) (((mnDir r.2).u:ℝ)*θ r) ∧
  b < av N w (horizontal Dirs.v r) (((mnDir r.2).v:ℝ)*θ r)

theorem joint_high (hr : r ∈ signedRecords E N f g w b) :
    JointHigh N f g w b (recordTheta N f g w b) r := by
  classical
  have hh := (mem_signedRecords.mp hr).2.2
  simpa only [JointHigh, recordTheta, dif_pos hh, site, horizontal] using (Classical.choose_spec hh).2

/-- Select the slot matching `legCoeff`. -/
def legSlot (productLeg : Bool) (g w : ℤ → ℂ) := if productLeg then w else g

/-- The unrounded interface used by the arbitrary-record endpoint arithmetic.
This part needs no divisor cap, no bounded-slot hypothesis, and no grid. -/
structure GateQueries (R : Finset Signed) (P N K : ℕ) (f g w : ℤ → ℂ) : Prop where
  posP : 0 < P
  posN : 0 < N
  bigK : 65536 ≤ K
  dense : N ≤ K^12*R.card
  window : ∀ r ∈ R, (0 < r.2.2 ∧ r.2.2 < r.2.1) ∧ r.1 ∈ times N (mnDir r.2).q
  heights : ∀ r ∈ R, P^2 ≤ (mnDir r.2).q ∧ (mnDir r.2).q ≤ 16*P^2
  query : ∀ (productLeg : Bool), ∀ r ∈ R, ∃ θ : ℝ,
    cutoff K ≤ av N f (horizontal Dirs.q r) (((mnDir r.2).q:ℝ)*θ) ∧
    cutoff K ≤ av N (legSlot productLeg g w) (horizontal (legCoeff productLeg) r)
      ((legCoeff productLeg (mnDir r.2):ℝ)*θ)

theorem gateQueries (H : Family E mnDir P N K)
    (hpairs : ∀ i ∈ E, 1 ≤ i.2 ∧ i.2 < i.1 ∧ i.1 ≤ 4*P)
    (f g w : ℤ → ℂ) (dense : N ≤ K^12*(goodRecords E mnDir N f g w (cutoff K)).card) :
    GateQueries (signedRecords E N f g w (cutoff K)) P N K f g w where
  posP := (scale_pos H).1
  posN := (scale_pos H).2
  bigK := H.bigK
  dense := by simpa only [signedRecords_card] using dense
  window r hr := by
    obtain ⟨hi,ht,-⟩ := mem_signedRecords.mp hr
    exact ⟨⟨(hpairs _ hi).1,(hpairs _ hi).2.1⟩,ht⟩
  heights r hr := H.heights _ (mem_signedRecords.mp hr).1
  query pl r hr := by
    have h := joint_high hr
    refine ⟨recordTheta N f g w (cutoff K) r, h.1.le, ?_⟩
    cases pl
    · exact h.2.1.le
    · exact h.2.2.le

/-- Apply the reciprocal grid only after fixing the common native ordinate. -/
def endpoint (L : ℕ) (θ : Signed → ℝ) (a : Dirs → ℕ) (r : Signed) : ℤ × ZMod L :=
  (horizontal a r, P773PeakEnergy.grid L ((a (mnDir r.2):ℝ)*θ r))

/-- Ordinary representative used by selection and the raw polar marks. -/
def liftPoint (L : ℕ) (p : ℤ × ZMod L) : ℤ × ℝ := (p.1, (p.2.val:ℝ)/L)

/-- One role of the mixed-group selection input. `near` exhibits the integer turn,
and `cap` is on *all records*, not only on the distinct endpoint points. -/
structure RawRole (R : Finset Signed) (θ : Signed → ℝ) (N K : ℕ) (a : Dirs → ℕ)
    (F : ℤ → ℂ) : Prop where
  bound : slot N F
  box : ∀ r ∈ R, |(endpoint (gridSize K N) θ a r).1| ≤ 2*(N:ℤ)
  cap : ∀ h : ℤ, (R.filter (fun r => (endpoint (gridSize K N) θ a r).1 = h)).card ≤ K^2
  near : ∀ r ∈ R, ∃ k : ℤ, |(a (mnDir r.2):ℝ)*θ r -
    ((liftPoint (gridSize K N) (endpoint (gridSize K N) θ a r)).2 + k)| ≤ 1/(2*(gridSize K N:ℝ))
  peak : ∀ r ∈ R, markHeight K ≤ av N F (endpoint (gridSize K N) θ a r).1
    ((liftPoint (gridSize K N) (endpoint (gridSize K N) θ a r)).2)

/-- Positive grid and no-wrap margin required by the endpoint energy theorem. -/
theorem gridSize_gt (hK : 0 < K) (hN : 0 < N) : 2*N < gridSize K N := by
  have hp : 0 < K^96 := pow_pos hK _
  exact (show 2*N < 32*N by omega).trans_le (Nat.mul_le_mul_right N (by omega : 32 ≤ 32*K^96))

/-- The grid fits the single selection parameter `J=K^97`. -/
theorem gridSize_fit (hK : 32 ≤ K) : gridSize K N ≤ K^97*N := by
  apply Nat.mul_le_mul_right N
  rw [pow_succ K 96, Nat.mul_comm (K^96) K]
  exact Nat.mul_le_mul_right _ hK

private theorem rawRole (H : Family E mnDir P N K)
    (divCap : ∀ j : ℕ, 0 < j → j ≤ 2*N → j.divisors.card ≤ K)
    (θ : Signed → ℝ) (a : Dirs → ℕ) (ha : a ∈ ({Dirs.q, Dirs.u, Dirs.v} : Set _))
    (F : ℤ → ℂ) (hF : slot N F) (peaks : ∀ r ∈ signedRecords E N f g w (cutoff K),
      cutoff K ≤ av N F (horizontal a r) ((a (mnDir r.2):ℝ)*θ r)) :
    RawRole (signedRecords E N f g w (cutoff K)) θ N K a F := by
  have hN := (scale_pos H).2
  have hk₂ : 2 ≤ K := (by decide : 2 ≤ 65536).trans H.bigK
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have : NeZero (gridSize K N) := ⟨(Nat.zero_lt_of_lt (gridSize_gt (by omega) hN)).ne'⟩
  have mesh : 24*(N:ℝ) ≤ cutoff K*(gridSize K N:ℝ) := by
    change 24*(N:ℝ) ≤ 1/(K:ℝ)^96*((32*K^96*N:ℕ):ℝ)
    push_cast
    rw [show 1/(K:ℝ)^96*(32*(K:ℝ)^96*N) = 32*N by field_simp]
    linarith only [Nat.cast_nonneg (α:=ℝ) N]
  have half : markHeight K ≤ cutoff K/2 := by
    change 1/(K:ℝ)^97 ≤ 1/(K:ℝ)^96/2
    rw [div_div, pow_succ (K:ℝ) 96]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk₂) (by positivity)
  exact ⟨hF, fun _ hr => (signed_horizontal H ha hr).2,
    horizontal_cap H divCap ha, fun r _ => P773PeakEnergy.grid_near (L:=gridSize K N) _,
    fun r hr => half.trans (P773PeakEnergy.rounded_peak (L:=gridSize K N) hN F hF _ _ _ mesh (peaks r hr))⟩

/-- Full transport package. Applications may instead use `gateQueries` if supplying
only the unrounded inputs to an independent endpoint-selection theorem. -/
structure RecordData (E : Finset (ℕ × ℕ)) (R : Finset Signed) (θ : Signed → ℝ)
    (P N K : ℕ) (f g w : ℤ → ℂ) : Prop extends GateQueries R P N K f g w where
  upper : R.card ≤ K^3*N
  label : ∀ r ∈ R, r.2 ∈ E
  box : ∀ r ∈ R, r.1 ≠ 0 ∧ |r.1| ≤ ((2*N/P^2 : ℕ):ℤ) ∧
    1 ≤ r.2.2 ∧ r.2.2 < r.2.1 ∧ r.2.1 ≤ 4*P
  times : ∀ r ∈ R, r.1 ∈ P773Native.times N (mnDir r.2).q
  high : ∀ r ∈ R, JointHigh N f g w (cutoff K) θ r
  q : RawRole R θ N K Dirs.q f
  u : RawRole R θ N K Dirs.u g
  v : RawRole R θ N K Dirs.v w

/-- From the raw gate count (e.g. `P773Gate.count`), without any new analytic
input besides the slots used in the rounding lemma. -/
theorem recordData (H : Family E mnDir P N K)
    (hpairs : ∀ i ∈ E, 1 ≤ i.2 ∧ i.2 < i.1 ∧ i.1 ≤ 4*P)
    (divCap : ∀ j : ℕ, 0 < j → j ≤ 2*N → j.divisors.card ≤ K)
    (f g w : ℤ → ℂ) (hf : slot N f) (hg : slot N g) (hw : slot N w)
    (dense : N ≤ K^12*(goodRecords E mnDir N f g w (cutoff K)).card) :
    RecordData E (signedRecords E N f g w (cutoff K)) (recordTheta N f g w (cutoff K)) P N K f g w where
  toGateQueries := gateQueries H hpairs f g w dense
  upper := signed_upper H divCap
  label _ hr := (mem_signedRecords.mp hr).1
  box _ := signed_box H hpairs
  times _ hr := (mem_signedRecords.mp hr).2.1
  high _ := joint_high
  q := rawRole H divCap _ _ (by simp) _ hf (fun _ hr => (joint_high hr).1.le)
  u := rawRole H divCap _ _ (by simp) _ hg (fun _ hr => (joint_high hr).2.1.le)
  v := rawRole H divCap _ _ (by simp) _ hw (fun _ hr => (joint_high hr).2.2.le)

/- Raw consumers: selection before taking a marked subset; polar marks afterwards -/

variable {R S : Finset Signed} {θ : Signed → ℝ} {a : Dirs → ℕ} {F : ℤ → ℂ}

/-- Peak heights are inherited by arbitrary subsets of endpoint images, even when
several records give the same endpoint. -/
theorem RawRole.peak_image (A : RawRole R θ N K a F) {p : ℤ × ZMod (gridSize K N)}
    (hp : p ∈ R.image (endpoint (gridSize K N) θ a)) :
    markHeight K ≤ av N F p.1 ((p.2.val:ℝ)/(gridSize K N:ℝ)) := by
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
  exact A.peak r hr

/-- In particular every point of either selected *real* graph has an actual
peak, since those graphs are subsets of these lifted images. -/
theorem RawRole.peak_lifted (A : RawRole R θ N K a F) {p : ℤ × ℝ}
    (hp : p ∈ R.image (fun r => liftPoint _ (endpoint (gridSize K N) θ a r))) :
    markHeight K ≤ av N F p.1 p.2 := by
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
  exact A.peak r hr

/-- The literal all-subsets inequality of `P773Select.PeakBound`. All analytic
work is the imported `P773PeakEnergy.peak_energy`, not an energy hypothesis. -/
theorem RawRole.peakBound (A : RawRole R θ N K a F) (hL : 2*N < gridSize K N) :
    ∀ U ⊆ R.image (endpoint (gridSize K N) θ a),
      (markHeight K*(N:ℝ))^4*(U.card:ℝ)^4 ≤ (gridSize K N:ℝ)^5*(addEnergy U U:ℝ) := by
  have : NeZero (gridSize K N) := ⟨(Nat.zero_lt_of_lt hL).ne'⟩
  exact fun U hU => P773PeakEnergy.peak_energy hL F A.bound U (by unfold markHeight; positivity)
    (fun _ hp => A.peak_image (hU hp))

/-- Optional stronger natural energy input, directly from the existing natural peak bound. -/
theorem RawRole.natEnergy (A : RawRole R θ N K a F) (hN : 0 < N) (hK : 0 < K) :
    ∀ U ⊆ R.image (endpoint (gridSize K N) θ a),
      U.card^4 ≤ 81*(K^97)^4*gridSize K N*addEnergy U U := by
  have hL := gridSize_gt hK hN
  have : NeZero (gridSize K N) := ⟨(Nat.zero_lt_of_lt hL).ne'⟩
  exact fun U hU => P773PeakEnergy.peak_energy_nat hN (pow_pos hK 97) hL F A.bound U
    (fun _ hp => by simpa only [markHeight, Nat.cast_pow] using A.peak_image (hU hp))

/-- Access either rounded leg and its correct slot through a variable Bool. -/
theorem RecordData.leg (D : RecordData E R θ P N K f g w) (productLeg : Bool) :
    RawRole R θ N K (legCoeff productLeg) (legSlot productLeg g w) := by
  cases productLeg
  · exact D.u
  · exact D.v

/-- All inputs to mixed-group two-role selection, in its published argument order.
The two lower height bounds coincide, so `hb` can be used in both positions. -/
structure SelectInputs {L : ℕ} (R : Finset Signed) (e₀ e₁ : Signed → ℤ × ZMod L)
    (N J : ℕ) (β : ℝ) : Prop where
  big : 2 ≤ J
  posN : 0 < N
  posL : 0 < L
  fit : L ≤ J*N
  dense : N ≤ J*R.card
  upper : R.card ≤ J*N
  hb : 1 ≤ (J:ℝ)*β
  box₀ : ∀ r ∈ R, |(e₀ r).1| ≤ 2*(N:ℤ)
  box₁ : ∀ r ∈ R, |(e₁ r).1| ≤ 2*(N:ℤ)
  cap₀ : ∀ h : ℤ, (R.filter (fun r => (e₀ r).1 = h)).card ≤ J
  cap₁ : ∀ h : ℤ, (R.filter (fun r => (e₁ r).1 = h)).card ≤ J
  raw₀ : ∀ U ⊆ R.image e₀, (β*(N:ℝ))^4*(U.card:ℝ)^4 ≤ (L:ℝ)^5*(addEnergy U U:ℝ)
  raw₁ : ∀ U ⊆ R.image e₁, (β*(N:ℝ))^4*(U.card:ℝ)^4 ≤ (L:ℝ)^5*(addEnergy U U:ℝ)

/-- Feed `select_two_peaks` at `J=K^97`; no hypotheses beyond `recordData`. -/
theorem RecordData.selectInputs (D : RecordData E R θ P N K f g w) (productLeg : Bool) :
    SelectInputs R (endpoint (gridSize K N) θ Dirs.q) (endpoint (gridSize K N) θ (legCoeff productLeg))
      N (K^97) (markHeight K) := by
  have hK := D.bigK
  have hk : 0 < K := by omega
  have hk97 : K ≤ K^97 := Nat.le_self_pow (by decide) K
  have hL := gridSize_gt hk D.posN
  have hcap := Nat.pow_le_pow_right (j:=97) hk (by decide : 2 ≤ 97)
  have hc : 1 ≤ ((K^97:ℕ):ℝ)*markHeight K := by
    simp [markHeight, hk.ne']
  exact ⟨by omega, D.posN, Nat.zero_lt_of_lt hL, gridSize_fit (by omega),
    D.dense.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by decide))),
    D.upper.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by decide))), hc,
    D.q.box, (D.leg productLeg).box, fun h => (D.q.cap h).trans hcap,
    fun h => ((D.leg productLeg).cap h).trans hcap, D.q.peakBound hL, (D.leg productLeg).peakBound hL⟩

/-- Exact raw-mark shape of the signed native polar consumer. The `∃ k : ℤ`
clauses are its `ZNear` predicates, written literally to avoid a module dependency. -/
def RawMarked (productLeg : Bool) (X Y : Finset (ℤ × ℝ)) (δ : ℝ) (r : Signed) : Prop :=
  ∃ p ∈ X, ∃ p' ∈ Y, p.1 = r.1*((mnDir r.2).q:ℤ) ∧
    p'.1 = r.1*(legCoeff productLeg (mnDir r.2):ℤ) ∧ ∃ t : ℝ,
    (∃ k : ℤ, |p.2-((mnDir r.2).q:ℝ)*t-(k:ℝ)| ≤ δ) ∧
    (∃ k : ℤ, |p'.2-(legCoeff productLeg (mnDir r.2):ℝ)*t-(k:ℝ)| ≤ δ)

private theorem turn_near {x y ε δ : ℝ} (h : ∃ k : ℤ, |x-(y+k)| ≤ ε) (hle : ε ≤ δ) :
    ∃ k : ℤ, |y-x-(k:ℝ)| ≤ δ := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [Int.cast_neg, show y-x- -(k:ℝ) = -(x-(y+k)) by ring, abs_neg]
  exact hk.trans hle

/-- A selection may remove records and trim each graph separately. Only the two
selected endpoint memberships on each surviving record are used here. -/
theorem RecordData.rawMarks (D : RecordData E R θ P N K f g w) (productLeg : Bool) {X Y : Finset (ℤ × ℝ)} {δ : ℝ}
    (hδ : 1/(2*(gridSize K N:ℝ)) ≤ δ) (hSR : S ⊆ R)
    (members : ∀ r ∈ S,
      liftPoint _ (endpoint (gridSize K N) θ Dirs.q r) ∈ X ∧
      liftPoint _ (endpoint (gridSize K N) θ (legCoeff productLeg) r) ∈ Y) :
    ∀ r ∈ S, RawMarked productLeg X Y δ r := by
  intro r hr
  obtain ⟨hx,hy⟩ := members r hr
  refine ⟨_,hx,_,hy,mul_comm _ _,mul_comm _ _,θ r,?_,?_⟩
  · exact turn_near (D.q.near r (hSR hr)) hδ
  · exact turn_near ((D.leg productLeg).near r (hSR hr)) hδ

/-- At every (possibly inflated) loss `1 ≤ J`, the same marks have error `J/N`.
The ordinate representative is the one actually used in selection. -/
theorem RecordData.nativeMarks (D : RecordData E R θ P N K f g w) (productLeg : Bool) {X Y : Finset (ℤ × ℝ)} {J : ℕ}
    (hJ : 1 ≤ J) (hSR : S ⊆ R)
    (members : ∀ r ∈ S,
      liftPoint _ (endpoint (gridSize K N) θ Dirs.q r) ∈ X ∧
      liftPoint _ (endpoint (gridSize K N) θ (legCoeff productLeg) r) ∈ Y) :
    ∀ r ∈ S, RawMarked productLeg X Y ((J:ℝ)/N) r := by
  apply D.rawMarks productLeg _ hSR members
  have hK := D.bigK
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr D.posN
  have hL : 2*(N:ℝ) < (gridSize K N:ℝ) := by exact_mod_cast gridSize_gt (by omega : 0 < K) D.posN
  calc
    _ ≤ 1/(N:ℝ) := div_le_div_of_nonneg_left (by norm_num) hn (by linarith only [hn,hL])
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hJ) hn.le

/-- Absolute-value version of the native signed window. -/
theorem RecordData.time_abs (D : RecordData E R θ P N K f g w) (r : Signed) (hr : r ∈ R) :
    0 < |r.1| ∧ |r.1| ≤ ((2*N/P^2 : ℕ):ℤ) :=
  ⟨abs_pos.mpr (D.box r hr).1, (D.box r hr).2.1⟩

/-- Volume of the signed-record parameter box, including the floor in the time window. -/
theorem signedVolume_le (P N : ℕ) : (2*N/P^2)*(4*P)^2 ≤ 32*N := calc
  _ = 16*((2*N/P^2)*P^2) := by ring
  _ ≤ 16*(2*N) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self (2*N) (P^2))
  _ = _ := by ring

/-- The remaining record-specific hypotheses of `native_records_to_polar`.
`GraphOK` for the two graphs is supplied by the selection itself. -/
structure PolarInputs (M N T J : ℕ) (productLeg : Bool) (S : Finset Signed) (X Y : Finset (ℤ × ℝ)) : Prop where
  posN : 0 < N
  big : 2 ≤ J
  fit : T*M^2 ≤ J*N
  box : ∀ r ∈ S, r.1 ≠ 0 ∧ |r.1| ≤ (T:ℤ) ∧ 1 ≤ r.2.2 ∧ r.2.2 < r.2.1 ∧ r.2.1 ≤ M
  dense : T*M^2 ≤ J*S.card
  marks : ∀ r ∈ S, RawMarked productLeg X Y ((J:ℝ)/N) r

set_option exponentiation.threshold 3000 in
/-- Following two-role peak selection at `K^97`, its record density exponent is
`220` and its common graph exponent is `3000`. At *that very same* graph loss
all other inputs to the signed polar theorem hold, for the selected joint records. -/
theorem RecordData.selectedPolarInputs (D : RecordData E R θ P N K f g w) (productLeg : Bool)
    {X Y : Finset (ℤ × ℝ)} (hSR : S ⊆ R) (hd : N ≤ (K^97)^220*S.card)
    (members : ∀ r ∈ S,
      liftPoint _ (endpoint (gridSize K N) θ Dirs.q r) ∈ X ∧
      liftPoint _ (endpoint (gridSize K N) θ (legCoeff productLeg) r) ∈ Y) :
    PolarInputs (4*P) N (2*N/P^2) ((K^97)^3000) productLeg S X Y := by
  let J := K^97
  have hK := D.bigK
  have h32 : 32 ≤ J := (show 32 ≤ K by omega).trans (Nat.le_self_pow (by decide) K)
  have hlarge : 32 ≤ J^3000 := h32.trans (Nat.le_self_pow (by decide : (3000:ℕ) ≠ 0) J)
  have loss : 32*J^220 ≤ J^3000 := calc
    _ ≤ J*J^220 := Nat.mul_le_mul_right _ h32
    _ = J^221 := by rw [pow_succ J 220, Nat.mul_comm]
    _ ≤ J^3000 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨D.posN, (by decide : 2 ≤ 32).trans hlarge,
    (signedVolume_le P N).trans (Nat.mul_le_mul_right N hlarge),
    fun r hr => D.box r (hSR hr), ?_, D.nativeMarks productLeg ((by decide : 1 ≤ 32).trans hlarge) hSR members⟩
  calc
    _ ≤ 32*N := signedVolume_le P N
    _ ≤ 32*(J^220*S.card) := Nat.mul_le_mul_left _ hd
    _ = (32*J^220)*S.card := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ loss

end
end P773Gate
