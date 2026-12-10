import FormalConjecturesUtil

/-! Local upper-mass estimates for digit charts supported on graphs with bounded vertical
fibres, and their mixed-radix products. -/
namespace Erdos66.Occ17

open Finset

/-- Square-root local occupancy of an integer set, tested in ordinary half-open intervals. -/
def LocalBound (A : Finset ℕ) (C : ℝ) : Prop := ∀ start len : ℕ,
  (((A ∩ Ico start (start + len)).card : ℕ) : ℝ) ≤ C * Real.sqrt len

private theorem in_rows {x s t m : ℕ} (hx : x ∈ Ico s (s+t)) :
    x/m ∈ Ico (s/m) (s/m + (t/m+2)) := by
  rcases mem_Ico.1 hx with ⟨hl,hu⟩
  apply mem_Ico.2
  refine ⟨Nat.div_le_div_right hl, ?_⟩
  have h₁ := Nat.div_le_div_right (c := m) hu.le
  have h₂ := Nat.add_div_le_div_add_div_add_one s t m
  omega

private theorem card_le_fibers (A : Finset ℕ) (m c : ℕ) (R : Finset ℕ)
    (hR : ∀ x ∈ A, x/m ∈ R)
    (hc : ∀ q ∈ R, (A.filter (· / m = q)).card ≤ c) : A.card ≤ R.card * c := by
  have hsub : A ⊆ R.biUnion (fun q => A.filter (· / m = q)) := by
    intro x hx
    exact mem_biUnion.mpr ⟨x/m, hR x hx, mem_filter.mpr ⟨hx,rfl⟩⟩
  calc A.card ≤ _ := card_le_card hsub
    _ ≤ ∑ q ∈ R, (A.filter (· / m = q)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ R, c := sum_le_sum hc
    _ = _ := by simp

/-- A chart in rows of constant width, at most as many rows as the width, has
square-root occupancy if its vertical fibres are uniformly small. -/
theorem localBound_of_rows (A : Finset ℕ) (width rows cap : ℕ) (hw : 0 < width)
    (hr : rows ≤ width) (hsupp : ∀ x ∈ A, x / width < rows)
    (hfib : ∀ q, (A.filter (· / width = q)).card ≤ cap) :
    LocalBound A (3*cap) := by
  intro s t
  let B := A ∩ Ico s (s+t)
  have hBA : B ⊆ A := inter_subset_left
  have hfB : ∀ q, (B.filter (· / width = q)).card ≤ cap := fun q =>
    le_trans (card_le_card (filter_subset_filter _ hBA)) (hfib q)
  have h₁ : B.card ≤ (t/width+2)*cap := by
    have hc := card_le_fibers B width cap (Ico (s/width) (s/width + (t/width+2)))
      (fun x hx => in_rows (mem_inter.1 hx).2) (fun q _ => hfB q)
    simpa using hc
  have h₂ : B.card ≤ width*cap := by
    have hc := card_le_fibers B width cap (range rows)
      (fun x hx => mem_range.2 (hsupp x (hBA hx))) (fun q _ => hfB q)
    exact le_trans (by simpa using hc) (Nat.mul_le_mul_right cap hr)
  change (B.card : ℝ) ≤ _
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst t; simp [B]
  have ht1 : 1 ≤ Real.sqrt (t : ℝ) := by
    exact Real.one_le_sqrt.2 (by exact_mod_cast ht)
  have hsqrt := Real.sq_sqrt (show (0:ℝ) ≤ t by positivity)
  by_cases hsmall : Real.sqrt (t:ℝ) ≤ width
  · have divle : ((t/width : ℕ) : ℝ) ≤ Real.sqrt (t : ℝ) := by
      have hN := Nat.div_mul_le_self t width
      have hR : ((t/width : ℕ) : ℝ) * (width:ℝ) ≤ t := by exact_mod_cast hN
      have hwR : (0:ℝ) < width := by exact_mod_cast hw
      have hpro : ((t/width : ℕ):ℝ)*width ≤ Real.sqrt (t:ℝ)*width := by
        nlinarith [mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg (t:ℝ))]
      exact le_of_mul_le_mul_right hpro hwR
    have hR : (B.card : ℝ) ≤ ((((t / width : ℕ):ℝ))+2)*(cap : ℝ) := by exact_mod_cast h₁
    nlinarith [mul_le_mul_of_nonneg_right (show (((t/width : ℕ):ℝ))+2 ≤ 3 * Real.sqrt (t:ℝ) by linarith) (show (0:ℝ) ≤ cap by positivity)]
  · have hR : (B.card : ℝ) ≤ (width:ℝ)*(cap:ℝ) := by exact_mod_cast h₂
    nlinarith [mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hsmall)) (show (0:ℝ) ≤ cap by positivity), mul_nonneg (Real.sqrt_nonneg (t:ℝ)) (show (0:ℝ) ≤ cap by positivity)]

/-- Ordinary mixed-radix concatenation, where `m` is the radix of the low digit. -/
def pack (m : ℕ) (low high : Finset ℕ) : Finset ℕ :=
  (high ×ˢ low).image fun z => m*z.1+z.2

/-- Local square-root occupancy is preserved up to a constant under mixed-radix
concatenation. This is valid for arbitrary shifts of the interval, including wrap at
low-word or high-word boundaries. -/
theorem localBound_pack {low high : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hlm : ∀ a ∈ low, a < m) {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hlC : LocalBound low C) (hhD : LocalBound high D) :
    LocalBound (pack m low high) (2*C*D) := by
  classical
  intro s t
  let R := high ∩ Ico (s/m) (s/m + (t/m+2))
  let L : ℕ → Finset ℕ := fun q => low ∩ Ico (s-m*q) ((s-m*q)+t)
  let B := pack m low high ∩ Ico s (s+t)
  have hsub : B ⊆ R.biUnion (fun q => (L q).image fun x => m*q+x) := by
    intro x hx
    obtain ⟨hx₀,hx₁⟩ := mem_inter.1 hx
    rcases mem_image.1 hx₀ with ⟨⟨q,r⟩,hpair,rfl⟩
    obtain ⟨hqh,hrl⟩ := mem_product.1 hpair
    have hrm := hlm _ hrl
    have he : (m*q+r)/m=q := by simp [Nat.mul_add_div hm, Nat.div_eq_of_lt hrm]
    have hqr : q ∈ R := mem_inter.2 ⟨hqh, he ▸ in_rows hx₁⟩
    have hrl' : r ∈ L q := by
      refine mem_inter.2 ⟨hrl, mem_Ico.2 ?_⟩
      rcases mem_Ico.1 hx₁ with ⟨h₁,h₂⟩
      dsimp only at h₁ h₂
      omega
    exact mem_biUnion.2 ⟨q,hqr,mem_image.2 ⟨r, hrl',rfl⟩⟩
  have hcardN : B.card ≤ ∑ q ∈ R, (L q).card := by
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_biUnion_le
      _ ≤ _ := sum_le_sum fun q _ => card_image_le
  have hcard : (B.card:ℝ) ≤ ∑ q ∈ R, ((L q).card : ℝ) := by exact_mod_cast hcardN
  have hL (q : ℕ) : ((L q).card:ℝ) ≤ C*Real.sqrt t := hlC _ _
  have hLm (q : ℕ) : ((L q).card:ℝ) ≤ C*Real.sqrt m := by
    have h : L q ⊆ low ∩ Ico 0 (0+m) := by
      intro x hx
      obtain ⟨hxl,_⟩ := mem_inter.1 hx
      exact mem_inter.2 ⟨hxl,mem_Ico.2 (by have := hlm x hxl; omega)⟩
    exact le_trans (by exact_mod_cast card_le_card h) (hlC _ _)
  have hnn : 0 ≤ C*Real.sqrt (t:ℝ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  change (B.card:ℝ) ≤ _
  by_cases ht : t < m
  · have hr₂ : R.card ≤ 2 := by
      have h := @card_le_card _ R (Ico (s/m) (s/m + (t/m+2))) inter_subset_right
      simpa [Nat.div_eq_of_lt ht] using h
    have hS : (B.card:ℝ) ≤ (R.card:ℝ)*(C*Real.sqrt t) := by
      calc _ ≤ _ := hcard
        _ ≤ ∑ _ ∈ R, C*Real.sqrt t := sum_le_sum fun q _ => hL q
        _ = _ := by simp
    have hrR : (R.card:ℝ) ≤ 2 := by exact_mod_cast hr₂
    nlinarith [mul_le_mul_of_nonneg_right hrR hnn,
      mul_le_mul_of_nonneg_right hD (show 0 ≤ 2 * (C*Real.sqrt (t:ℝ)) by positivity)]
  · have ht' : m ≤ t := Nat.le_of_not_gt ht
    have hS : (B.card:ℝ) ≤ (R.card:ℝ)*(C*Real.sqrt m) := by
      calc _ ≤ _ := hcard
        _ ≤ ∑ _ ∈ R, C*Real.sqrt m := sum_le_sum fun q _ => hLm q
        _ = _ := by simp
    have hR : (R.card:ℝ) ≤ D * Real.sqrt (t/m+2 : ℕ) := hhD _ _
    have hr := mul_le_mul_of_nonneg_right hR (mul_nonneg (show 0 ≤ C by linarith) (Real.sqrt_nonneg (m:ℝ)))
    have hmul : (t/m+2)*m ≤ 4*t := by
      rw [Nat.add_mul]; have := Nat.div_mul_le_self t m; omega
    have hmR : ((t/m+2:ℕ):ℝ) * (m:ℝ) ≤ 4*t := by exact_mod_cast hmul
    have hs : Real.sqrt (((t/m+2:ℕ):ℝ)) * Real.sqrt (m:ℝ) ≤ 2 * Real.sqrt (t:ℝ) := by
      rw [←Real.sqrt_mul (by positivity : (0:ℝ)≤(t/m+2:ℕ))]
      calc _ ≤ Real.sqrt (4*(t:ℝ)) := Real.sqrt_le_sqrt hmR
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]; norm_num
    have hCD : 0 ≤ C*D := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hs hCD]

/-- One digit chart, including its radix and local square-root loss. -/
structure DigitChart where
  radix : ℕ
  elems : Finset ℕ
  C : ℝ
  pos : 0 < radix
  fit : ∀ x ∈ elems, x < radix
  one_le : 1 ≤ C
  bound : LocalBound elems C

/-- Assemble charts given least significant first. -/
def bundle : List DigitChart → Finset ℕ
  | [] => {0}
  | ch :: rest => pack ch.radix ch.elems (bundle rest)

/-- Total square-root loss for a mixed radix product. -/
def loss : List DigitChart → ℝ
  | [] => 1
  | ch :: rest => 2*ch.C*loss rest

theorem loss_one_le (cs : List DigitChart) : 1 ≤ loss cs := by
  induction cs with
  | nil => rfl
  | cons c t ht => dsimp [loss]; nlinarith [c.one_le, mul_le_mul c.one_le ht zero_le_one (by linarith [c.one_le])]

theorem localBound_bundle (cs : List DigitChart) : LocalBound (bundle cs) (loss cs) := by
  induction cs with
  | nil =>
    intro s t
    rcases Nat.eq_zero_or_pos t with ht | ht
    · simp [bundle,loss,ht]
    have hb : ((bundle [] ∩ Ico s (s+t)).card : ℝ) ≤ 1 := by
      have h := @card_le_card ℕ (bundle [] ∩ Ico s (s+t)) (bundle []) inter_subset_left
      exact_mod_cast (show (bundle [] ∩ Ico s (s+t)).card ≤ 1 by simpa [bundle] using h)
    simpa [loss] using le_trans hb (Real.one_le_sqrt.2 (by exact_mod_cast ht) : 1 ≤ Real.sqrt (t:ℝ))
  | cons c t ht => exact localBound_pack c.pos c.fit c.one_le (loss_one_le t) c.bound ht

section Parabola

variable (p : ℕ) [Fact p.Prime] (s : ℕ) (h : ZMod p)

/-- Encode a quadratic graph point, with an independent buffer digit as spacer. -/
def curveVal (xi : ZMod p × ℕ) : ℕ :=
  (p*s)*(xi.1^2/h).val+(p*xi.2+xi.1.val)

/-- Subcharts can restrict the buffer and the abscissa arbitrarily. -/
noncomputable def curveSet (X : Finset (ZMod p)) (W : Finset ℕ) : Finset ℕ :=
  (X ×ˢ W).image (curveVal p s h)

private theorem curve_row (hs : 0 < s) {x : ZMod p} {w : ℕ} (hw : w < s) :
    curveVal p s h (x,w) / (p*s) = (x^2/h).val := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  have hm : p*w+x.val < p*s := calc
    _ < p*w+p := Nat.add_lt_add_left x.val_lt _
    _ = p*(w+1) := (Nat.mul_succ p w).symm
    _ ≤ p*s := Nat.mul_le_mul_left _ hw
  simp [curveVal, Nat.mul_add_div (Nat.mul_pos hp hs), Nat.div_eq_of_lt hm]

private theorem quad_abscissa_le_two (hh : h ≠ 0) (X : Finset (ZMod p)) (y : ℕ) :
    (X.filter fun x => (x^2/h).val = y).card ≤ 2 := by
  classical
  let T := X.filter fun x => (x^2/h).val = y
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · simp [he]
  have hAy : (a^2/h).val=y := (mem_filter.1 ha).2
  have hsub : T ⊆ {a,-a} := by
    intro x hx
    have hxy : (x^2/h).val=(a^2/h).val := (mem_filter.1 hx).2.trans hAy.symm
    have he := ZMod.val_injective p hxy
    have hs : x^2 = a^2 := by
      have := congrArg (fun z : ZMod p => z*h) he
      simpa [hh] using this
    simpa only [mem_insert, mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.1 hs
  exact (card_le_card hsub).trans (by simpa using card_insert_le a ({-a} : Finset (ZMod p)))

/-- Any horizontal truncation/hue selection is allowed. One allowed buffer word costs
at most 6 in the local mass bound, even for multiple repeated coordinates. -/
theorem localBound_curve (hs : 0 < s) (hh : h ≠ 0) (X : Finset (ZMod p))
    (W : Finset ℕ) (hW : ∀ w ∈ W, w < s) :
    LocalBound (curveSet p s h X W) (6*(W.card:ℝ)) := by
  classical
  have hp : 0 < p := Nat.Prime.pos Fact.out
  have hm : 0 < p*s := Nat.mul_pos hp hs
  have hbound := localBound_of_rows (curveSet p s h X W) (p*s) p (2*W.card) hm
    (Nat.le_mul_of_pos_right _ hs) (by
      intro z hz
      obtain ⟨⟨x,w⟩,hpair,rfl⟩ := mem_image.1 hz
      rw [curve_row p s h hs (hW _ (mem_product.1 hpair).2)]
      exact ZMod.val_lt _)
  have hf : ∀ q, ((curveSet p s h X W).filter (· / (p*s) = q)).card ≤ 2*W.card := by
    intro q
    let T := X.filter fun x => (x^2/h).val=q
    have hin : (curveSet p s h X W).filter (· / (p*s) = q) ⊆
        (T ×ˢ W).image (curveVal p s h) := by
      intro z hz
      rcases mem_filter.1 hz with ⟨hzx,hzrow⟩
      rcases mem_image.1 hzx with ⟨⟨x,w⟩,hw,rfl⟩
      rcases mem_product.1 hw with ⟨hx,hw'⟩
      rw [curve_row p s h hs (hW _ hw')] at hzrow
      exact mem_image.2 ⟨(x,w),mem_product.2 ⟨mem_filter.2 ⟨hx,hzrow⟩,hw'⟩,rfl⟩
    calc _ ≤ _ := card_le_card hin
      _ ≤ (T ×ˢ W).card := card_image_le
      _ = _ := card_product T W
      _ ≤ 2*W.card := Nat.mul_le_mul_right _ (quad_abscissa_le_two p h hh X q)
  convert hbound hf using 1
  push_cast
  ring

/-- The single-digit chart fits in the expected radix. -/
theorem curveSet_lt {X : Finset (ZMod p)} {W : Finset ℕ}
    (hs : 0 < s) (hW : ∀ w ∈ W, w < s) {z : ℕ} (hz : z ∈ curveSet p s h X W) :
    z < p * (p*s) := by
  obtain ⟨⟨x,w⟩,hxw,rfl⟩ := mem_image.1 hz
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (show 0<p from Nat.Prime.pos Fact.out) hs)).1
  rw [curve_row p s h hs (hW _ (mem_product.1 hxw).2)]
  exact ZMod.val_lt _

/-- Helper bundling the previous two bounds, for subsequent calls to `localBound_bundle`. -/
noncomputable def curveChart (hs : 0<s) (hh : h≠0) (X : Finset (ZMod p))
    (W : Finset ℕ) (hW : ∀ w ∈ W, w < s) : DigitChart where
  radix := p*(p*s)
  elems := curveSet p s h X W
  C := max 1 (6*(W.card:ℝ))
  pos := Nat.mul_pos (Nat.Prime.pos Fact.out) (Nat.mul_pos (Nat.Prime.pos Fact.out) hs)
  fit := fun _ hz => curveSet_lt p s h hs hW hz
  one_le := le_max_left _ _
  bound := fun a t => (localBound_curve p s h hs hh X W hW a t).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end Parabola

end Erdos66.Occ17
