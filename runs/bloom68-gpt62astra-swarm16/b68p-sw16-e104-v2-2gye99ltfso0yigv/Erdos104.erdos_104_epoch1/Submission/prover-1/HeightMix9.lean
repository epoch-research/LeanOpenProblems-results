import Mathlib

/-! Finite-height capture. -/

namespace Erdos104.HeightMix

open Filter

variable {ι K : Type*}

def BoundedHeight {l : Filter ι} (h : K → ℕ) (x : Germ l K) : Prop :=
  ∃ H : ℕ, Germ.LiftPred (fun a => h a ≤ H) x

theorem boundedHeight_const (l : Filter ι) (h : K → ℕ) (a : K) :
    BoundedHeight h (Germ.const a : Germ l K) :=
  ⟨h a, Germ.liftPred_const le_rfl⟩

def Controls₂ (h : K → ℕ) (op : K → K → K) : Prop :=
  ∀ A B : ℕ, ∃ C : ℕ, ∀ x y, h x ≤ A → h y ≤ B → h (op x y) ≤ C

def Controls₁ (h : K → ℕ) (op : K → K) : Prop :=
  ∀ A : ℕ, ∃ C : ℕ, ∀ x, h x ≤ A → h (op x) ≤ C

private theorem bounded_map₂ {l : Filter ι} {h : K → ℕ} {op : K → K → K}
    (c : Controls₂ h op) (x y : Germ l K) :
    BoundedHeight h x → BoundedHeight h y → BoundedHeight h (Germ.map₂ op x y) := by
  induction x, y using Germ.inductionOn₂ with
  | _ f g =>
    rintro ⟨A, hf⟩ ⟨B, hg⟩
    obtain ⟨C, hc⟩ := c A B
    refine ⟨C, ?_⟩
    change ∀ᶠ i in l, h (op (f i) (g i)) ≤ C
    filter_upwards [Germ.liftPred_coe.mp hf, Germ.liftPred_coe.mp hg] with i hi hj
    exact hc _ _ hi hj

private theorem bounded_map {l : Filter ι} {h : K → ℕ} {op : K → K} (c : Controls₁ h op)
    (x : Germ l K) : BoundedHeight h x → BoundedHeight h (Germ.map op x) := by
  induction x using Germ.inductionOn with
  | _ f =>
    rintro ⟨A, hf⟩
    obtain ⟨C, hc⟩ := c A
    exact ⟨C, (Germ.liftPred_coe.mp hf).mono fun _ hi => hc _ hi⟩

section Field

variable [DivisionRing K] {h : K → ℕ}

structure HeightControl (h : K → ℕ) : Prop where
  add_bound : Controls₂ h (· + ·)
  mul_bound : Controls₂ h (· * ·)
  inv_bound : Controls₁ h (·⁻¹)

theorem HeightControl.of_subadditive
    (ha : ∀ x y, h (x + y) ≤ h x + h y) (hm : ∀ x y, h (x * y) ≤ h x + h y)
    (hi : ∀ x, h (x⁻¹) ≤ h x) : HeightControl h where
  add_bound A B := ⟨A + B, fun x y hx hy => (ha x y).trans (Nat.add_le_add hx hy)⟩
  mul_bound A B := ⟨A + B, fun x y hx hy => (hm x y).trans (Nat.add_le_add hx hy)⟩
  inv_bound A := ⟨A, fun x hx => (hi x).trans hx⟩

variable (U : Ultrafilter ι) (c : HeightControl h)

def boundedSubfield : Subfield (Germ (U : Filter ι) K) where
  carrier := {x | BoundedHeight h x}
  zero_mem' := boundedHeight_const _ h 0
  one_mem' := boundedHeight_const _ h 1
  add_mem' := bounded_map₂ c.add_bound _ _
  mul_mem' := bounded_map₂ c.mul_bound _ _
  neg_mem' := bounded_map (op := Neg.neg) (fun A => by
    obtain ⟨C, hC⟩ := c.mul_bound (h (-1)) A
    exact ⟨C, fun x hx => by simpa only [neg_one_mul] using hC (-1) x le_rfl hx⟩) _
  inv_mem' := bounded_map c.inv_bound

end Field

theorem not_bounded_iff_tendsto (U : Ultrafilter ι) (v : ι → ℕ) :
    (¬ ∃ H : ℕ, ∀ᶠ i in U, v i ≤ H) ↔ Tendsto v U atTop := by
  constructor
  · intro hn
    apply tendsto_atTop.mpr
    intro H
    have hnH : ¬∀ᶠ i in U, v i ≤ H := fun he => hn ⟨H, he⟩
    exact (Ultrafilter.eventually_not.mpr hnH).mono fun _ hi => (lt_of_not_ge hi).le
  · rintro ht ⟨H, hb⟩
    obtain ⟨i, hi, hgt⟩ := (hb.and (ht.eventually_gt_atTop H)).exists
    exact (not_lt_of_ge hi) hgt

variable [DivisionRing K] {h : K → ℕ} (U : Ultrafilter ι) (c : HeightControl h)

def siteHeight {L : Type*} (v : L → ℕ) (p : L × L) : ℕ := max (v p.1) (v p.2)

def germSite (p : ι → K × K) : Germ (U : Filter ι) K × Germ (U : Filter ι) K :=
  (Germ.ofFun fun i => (p i).1, Germ.ofFun fun i => (p i).2)

def Over {L : Type*} [DivisionRing L] (F : Subfield L) (p : L × L) : Prop :=
  p.1 ∈ F ∧ p.2 ∈ F

theorem over_germSite_iff (p : ι → K × K) :
    Over (boundedSubfield U c) (germSite U p) ↔
      ∃ H : ℕ, ∀ᶠ n in U, siteHeight h (p n) ≤ H := by
  constructor
  · rintro ⟨⟨A, ha⟩, ⟨B, hb⟩⟩
    refine ⟨max A B, ?_⟩
    change (∀ᶠ n in U, h (p n).1 ≤ A) at ha
    change (∀ᶠ n in U, h (p n).2 ≤ B) at hb
    filter_upwards [ha, hb] with n hn hn'
    exact max_le_max hn hn'
  · rintro ⟨H, hp⟩
    exact ⟨⟨H, hp.mono fun _ he => (le_max_left _ _).trans he⟩,
      ⟨H, hp.mono fun _ he => (le_max_right _ _).trans he⟩⟩

theorem not_over_germSite_iff (p : ι → K × K) :
    ¬Over (boundedSubfield U c) (germSite U p) ↔ Tendsto (fun n => siteHeight h (p n)) U atTop :=
  (over_germSite_iff U c p).not.trans (not_bounded_iff_tendsto U _)

variable {J : Type*}

def Mixed {L : Type*} [DivisionRing L] (F : Subfield L) (p : J → L × L) : Prop :=
  (∃ b, Over F (p b)) ∧ ∃ f, ¬Over F (p f)

theorem mixed_of_slow_fast (p : ι → J → K × K) {b f : J}
    (hb : ∃ H : ℕ, ∀ᶠ n in U, siteHeight h (p n b) ≤ H)
    (hf : Tendsto (fun n => siteHeight h (p n f)) U atTop) :
    Mixed (boundedSubfield U c) (fun j => germSite U (fun n => p n j)) :=
  ⟨⟨b, (over_germSite_iff U c _).mpr hb⟩, ⟨f, (not_over_germSite_iff U c _).mpr hf⟩⟩

def Marked {L : Type*} (v : L → ℕ) (H cut : ℕ) (p : J → L × L) : Prop :=
  (∃ b, siteHeight v (p b) ≤ H) ∧ ∃ f, cut ≤ siteHeight v (p f)

def starHeight {L : Type*} (v : L → ℕ) (S : Finset J) (p : J → L × L) : ℕ :=
  S.sup fun j => siteHeight v (p j)

theorem marked_of_lt_starHeight {L : Type*} {v : L → ℕ} {p : J → L × L} {H cut : ℕ}
    (slow : ∃ b, siteHeight v (p b) ≤ H) {S : Finset J} (fast : cut < starHeight v S p) :
    Marked v H cut p := by
  obtain ⟨f, _, hf⟩ := Finset.lt_sup_iff.mp fast
  exact ⟨slow, ⟨f, hf.le⟩⟩

theorem mixed_of_marks [Finite J] (p : ι → J → K × K) {H : ℕ} {cut : ι → ℕ}
    (hcut : Tendsto cut U atTop) (hm : ∀ᶠ n in U, Marked h H (cut n) (p n)) :
    Mixed (boundedSubfield U c) (fun j => germSite U (fun n => p n j)) := by
  obtain ⟨b, hb⟩ := Ultrafilter.eventually_exists_iff.mp (hm.mono fun _ m => m.1)
  obtain ⟨f, hf⟩ := Ultrafilter.eventually_exists_iff.mp (hm.mono fun _ m => m.2)
  exact mixed_of_slow_fast U c p (b := b) (f := f) ⟨H, hb⟩ (tendsto_atTop_mono' _ hf hcut)

variable {I V T : Type*}

structure Pattern (I J V : Type*) where
  stars : Finset I
  slot : I → J → V

instance [Finite I] [Finite J] [Finite V] : Finite (Pattern I J V) :=
  Finite.of_injective (fun t : Pattern I J V => (t.stars, t.slot)) (by
    rintro ⟨_, _⟩ ⟨_, _⟩ he; cases he; rfl)

def Pattern.AllMarked {L : Type*} (t : Pattern I J V) (v : L → ℕ) (H cut : ℕ)
    (p : V → L × L) : Prop :=
  ∀ i ∈ t.stars, Marked v H cut (fun j => p (t.slot i j))

open Classical in
noncomputable def Pattern.mixedStars {L : Type*} [DivisionRing L] (t : Pattern I J V)
    (F : Subfield L) (p : V → L × L) : Finset I :=
  t.stars.filter fun i => Mixed F (fun j => p (t.slot i j))

theorem Pattern.mixedStars_eq_self_iff {L : Type*} [DivisionRing L] (t : Pattern I J V)
    (F : Subfield L) (p : V → L × L) : t.mixedStars F p = t.stars ↔
      ∀ i ∈ t.stars, Mixed F (fun j => p (t.slot i j)) := by
  classical exact Finset.filter_eq_self

def germSites (p : ι → V → K × K) (v : V) := germSite U (fun n => p n v)

theorem exists_fixed_all_mixed [Finite T] [Finite J] (pat : T → Pattern I J V)
    (p : ι → V → K × K) {Realizes : ι → T → Prop} {H : ℕ} {cut : ι → ℕ}
    (hcut : Tendsto cut U atTop)
    (samples : ∀ᶠ n in U, ∃ t, Realizes n t ∧ (pat t).AllMarked h H (cut n) (p n)) :
    ∃ t, (∀ᶠ n in U, Realizes n t) ∧
      (pat t).mixedStars (boundedSubfield U c) (germSites U p) = (pat t).stars := by
  obtain ⟨t, ht⟩ := Ultrafilter.eventually_exists_iff.mp samples
  refine ⟨t, ht.mono fun _ hs => hs.1, (Pattern.mixedStars_eq_self_iff ..).mpr ?_⟩
  intro i hi
  exact mixed_of_marks U c (fun n j => p n ((pat t).slot i j)) hcut
    (ht.mono fun _ hs => hs.2 i hi)

theorem false_of_sparse_samples [Finite T] [Finite J] (pat : T → Pattern I J V)
    (p : ι → V → K × K) {Realizes : ι → T → Prop} {H B : ℕ} {cut : ι → ℕ}
    (hcut : Tendsto cut U atTop)
    (samples : ∀ᶠ n in U, ∃ t, (Realizes n t ∧ B < (pat t).stars.card) ∧
      (pat t).AllMarked h H (cut n) (p n))
    (sparse : ∀ t, (∀ᶠ n in U, Realizes n t) →
      ((pat t).mixedStars (boundedSubfield U c) (germSites U p)).card ≤ B) : False := by
  obtain ⟨t, ht, hall⟩ := exists_fixed_all_mixed U c pat p hcut samples
  have hle := sparse t (ht.mono fun _ hn => hn.1)
  rw [hall] at hle
  obtain ⟨_, _, hgt⟩ := ht.exists
  exact (not_lt_of_ge hle) hgt

theorem frequently_many_fast {E : ι → Type*} (l : Filter ι) (s : (n : ι) → Finset (E n))
    (w : (n : ι) → E n → ℕ) {lo hi : ι → ℕ}
    (room : ∀ᶠ n in l, lo n + hi n ≤ (s n).card)
    (fail : ¬∃ H : ℕ, ∀ᶠ n in l, lo n ≤ ((s n).filter fun e => w n e ≤ H).card) :
    ∀ H : ℕ, ∃ᶠ n in l, hi n ≤ ((s n).filter fun e => H < w n e).card := by
  intro H
  have hbad : ¬∀ᶠ n in l, lo n ≤ ((s n).filter fun e => w n e ≤ H).card :=
    fun he => fail ⟨H, he⟩
  refine ((not_eventually.mp hbad).and_eventually room).mono fun n ⟨hn, hr⟩ => ?_
  have hc := Finset.card_filter_add_card_filter_not (s := s n) (fun e => w n e ≤ H)
  simp only [not_le] at hc
  omega

theorem capture_of_sparse_tiles (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (c : HeightControl h) [Finite T] [Finite J] (pat : T → Pattern I J V)
    {E : ℕ → Type*} (s : (n : ℕ) → Finset (E n)) (w : (n : ℕ) → E n → ℕ)
    {lo hi : ℕ → ℕ} {Hslow B : ℕ} {Realizes : ℕ → T → (V → K × K) → Prop}
    (room : ∀ᶠ n in atTop, lo n + hi n ≤ (s n).card)
    (sample : ∀ r : ℕ, ∀ᶠ n in atTop, hi n ≤ ((s n).filter fun e => r < w n e).card →
      ∃ (p : V → K × K) (t : T), (Realizes n t p ∧ B < (pat t).stars.card) ∧
        (pat t).AllMarked h Hslow r p)
    (sparse : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (p : ℕ → V → K × K) t,
      (∀ᶠ r in U, Realizes (φ r) t (p r)) →
        ((pat t).mixedStars (boundedSubfield U c) (germSites U p)).card ≤ B) :
    ∃ H : ℕ, ∀ᶠ n in atTop, lo n ≤ ((s n).filter fun e => w n e ≤ H).card := by
  by_contra fail

  have draw (r : ℕ) := ((frequently_many_fast atTop s w room fail r).and_eventually (sample r)).mono
    fun _ hn => hn.2 hn.1
  obtain ⟨φ, hφ, rows⟩ := extraction_forall_of_frequently draw

  choose p hp using rows
  exact false_of_sparse_samples U c pat p (Realizes := fun r t => Realizes (φ r) t (p r))
    (cut := id) (tendsto_id.mono_left hU) (Eventually.of_forall hp) (sparse φ hφ p)

end Erdos104.HeightMix
