import Submission.Scales773
import Submission.PrimeShell773
import FormalConjecturesUtil

/-!
# From a signed square-collision estimate to a power saving for Sidon roots

The only analytic input in the final implication is a **hypothesis** about a
count on the finite signed interval. The maximum is the actual finite Sidon
maximum, not a supremum assumed to be attained. `NearFull m` unfolds to the
eventual lower bound for the squares of `[1,N]`; this file does not import a
statement of that conjecture.
-/

namespace Finish773
noncomputable section
open Finset Filter Scales773

/-- Squares of a finite set of natural roots. -/
def squares (B : Finset ℕ) : Finset ℕ := B.image (fun n => n ^ 2)

/-- The exact maximum for the squares of the positive roots up to `N`. -/
def m (N : ℕ) : ℕ := (squares (Icc 1 N)).maxSidonSubsetCard

private lemma square_injective : Function.Injective (fun n : ℕ => n ^ 2) :=
  (Nat.pow_left_strictMono (by decide : 2 ≠ 0)).injective

@[simp] lemma card_squares (B : Finset ℕ) : (squares B).card = B.card :=
  card_image_of_injective _ square_injective

/-- A largest Sidon subset exists, even when `A` is empty. -/
theorem exists_max_sidon (A : Finset ℕ) :
    ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ S.card = A.maxSidonSubsetCard := by
  let t := A.powerset.filter (fun S : Finset ℕ => IsSidon (S : Set ℕ))
  have he : ∅ ∈ t := by simp [t, IsSidon]
  obtain ⟨S, hS, hcard⟩ := t.exists_mem_eq_sup ⟨_, he⟩ Finset.card
  obtain ⟨hsub, hsid⟩ := mem_filter.mp hS
  exact ⟨S, mem_powerset.mp hsub, hsid, hcard.symm⟩

/-- Pull a maximizing set of squares back to its positive roots without
changing cardinality. No nonemptiness assumption on the interval is needed. -/
theorem exists_max_roots (N : ℕ) :
    ∃ B ⊆ Icc 1 N, IsSidon (squares B : Set ℕ) ∧ B.card = m N := by
  obtain ⟨S, hS, hsid, hcard⟩ := exists_max_sidon (squares (Icc 1 N))
  let B := (Icc 1 N).filter (fun b => b ^ 2 ∈ S)
  have him : squares B = S := by
    ext s
    constructor
    · rintro hs
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hs
      exact (mem_filter.mp hb).2
    · intro hs
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (hS hs)
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hs⟩, rfl⟩
  exact ⟨B, filter_subset _ _, him ▸ hsid,
    (card_squares B).symm.trans ((congrArg Finset.card him).trans hcard)⟩

/-- A fixed choice of maximizer, independent of all scales and ultrafilters. -/
def roots (N : ℕ) : Finset ℕ := (exists_max_roots N).choose

theorem roots_spec (N : ℕ) :
    roots N ⊆ Icc 1 N ∧ IsSidon (squares (roots N) : Set ℕ) ∧ (roots N).card = m N :=
  (exists_max_roots N).choose_spec

theorem m_le (N : ℕ) : m N ≤ N := by
  rw [← (roots_spec N).2.2]
  simpa using card_le_card (roots_spec N).1

/-- Conversely every admissible set of roots is bounded by `m`. -/
theorem card_le_m {N : ℕ} {B : Finset ℕ} (hB : B ⊆ Icc 1 N)
    (hS : IsSidon (squares B : Set ℕ)) : B.card ≤ m N := by
  rw [← card_squares B]
  exact Finset.le_sup (f := Finset.card)
    (mem_filter.mpr ⟨mem_powerset.mpr (image_subset_image hB), hS⟩)

/-- The near-linear eventual lower bound, abstracted from the finite extremum. -/
def NearFull (a : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - ε) ≤ (a n : ℝ)

/-- One fixed exponent saving, attained at arbitrarily large natural arguments. -/
def CofinalSaving (a : ℕ → ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (n : ℝ) ^ (1 - 2 * ε)

/-- The factor `2` leaves room for a *strict* contradiction at `n > 1`. -/
theorem not_nearFull_of_cofinalSaving {a : ℕ → ℕ} (h : CofinalSaving a) : ¬ NearFull a := by
  rintro hlower
  obtain ⟨ε, hε, hbad⟩ := h
  obtain ⟨n, hn, hlow, hhi⟩ := (hbad.and_eventually
    ((hlower ε hε).and (eventually_gt_atTop (1 : ℕ)))).exists
  have hlt : (n : ℝ) ^ (1 - 2 * ε) < (n : ℝ) ^ (1 - ε) :=
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hhi) (by linarith)
  exact hlt.not_ge (hlow.trans hn)

/-- The cofinal-saving formulation is equivalent to the full negation. -/
theorem cofinalSaving_iff_not_nearFull (a : ℕ → ℕ) : CofinalSaving a ↔ ¬ NearFull a := by
  refine ⟨not_nearFull_of_cofinalSaving, ?_⟩
  intro h
  unfold NearFull at h
  push Not at h
  obtain ⟨δ, hδ, hf⟩ := h
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  rw [show 2 * (δ / 2) = δ by ring]
  exact hf.mono fun _ hi => hi.le

/-- Evaluate `a(n)/n` as a real number; its value at zero is immaterial. -/
def density (a : ℕ → ℕ) (n : ℕ) : ℝ := (a n : ℝ) / n

private lemma density_le_iff {a : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    |density a n| ≤ (n : ℝ) ^ (-δ) ↔ (a n : ℝ) ≤ (n : ℝ) ^ (1 - δ) := by
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [density, abs_of_nonneg (by positivity),
    show -δ = (1 - δ) - 1 by ring, Real.rpow_sub_one h.ne', div_le_div_iff_of_pos_right h]

variable {ι : Type*} {U : Ultrafilter ι} {N : ι → ℕ}

/-- On any diverging scale, power-small normalized size is exactly an eventual
upper bound with a fixed exponent gap. -/
theorem tiny_density_iff {a : ℕ → ℕ} (hN : Tendsto N U atTop) :
    Tiny U (fun i => (N i : ℝ)) (fun i => density a (N i)) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in U, (a (N i) : ℝ) ≤ (N i : ℝ) ^ (1 - 2 * ε) := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    rw [show 2 * (δ / 2) = δ by ring]
    filter_upwards [h, hN.eventually_gt_atTop 0] with i hi hn using (density_le_iff hn δ).mp hi
  · rintro ⟨ε, hε, h⟩
    refine ⟨2 * ε, by positivity, ?_⟩
    filter_upwards [h, hN.eventually_gt_atTop 0] with i hi hn using (density_le_iff hn _).mpr hi

theorem cofinalSaving_of_tiny {a : ℕ → ℕ} (hN : Tendsto N U atTop)
    (ht : Tiny U (fun i => (N i : ℝ)) (fun i => density a (N i))) : CofinalSaving a := by
  obtain ⟨ε, hε, h⟩ := (tiny_density_iff hN).mp ht
  exact ⟨ε, hε, hN.frequently h.frequently⟩

theorem not_tiny_density_of_nearFull {a : ℕ → ℕ} (h : NearFull a) (hN : Tendsto N U atTop) :
    ¬ Tiny U (fun i => (N i : ℝ)) (fun i => density a (N i)) :=
  fun ht => not_nearFull_of_cofinalSaving (cofinalSaving_of_tiny hN ht) h

/-- Conversely the identity scale on natural indices detects every failure:
refine the cofinal bad set to a single ultrafilter. -/
theorem nearFull_iff_forall_not_tiny (a : ℕ → ℕ) :
    NearFull a ↔ ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop →
      ¬ Tiny V (fun n => (n : ℝ)) (density a) := by
  refine ⟨fun h _ hV => not_tiny_density_of_nearFull h (tendsto_id'.mpr hV), ?_⟩
  intro hall
  by_contra hn
  obtain ⟨ε, hε, hf⟩ := (cofinalSaving_iff_not_nearFull a).mpr hn
  obtain ⟨V, hV⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hf)
  have ht := hV.trans inf_le_left
  apply hall V ht
  exact (tiny_density_iff (tendsto_id'.mpr ht)).mpr
    ⟨ε, hε, le_principal_iff.mp (hV.trans inf_le_right)⟩

/-- Under the eventual lower bound, the chosen Sidon roots have non-tiny
density on *every* ultrafilter along which `N` tends to infinity. -/
theorem not_tiny_roots (h : NearFull m) (hN : Tendsto N U atTop) :
    ¬ Tiny U (fun i => (N i : ℝ)) (fun i => ((roots (N i)).card : ℝ) / N i) := by
  simpa only [(roots_spec _).2.2, density] using not_tiny_density_of_nearFull h hN

/- ## The signed root interval and its indicator -/

abbrev I (n : ℕ) := Fin (2 * n + 1)

abbrev Count (n : ℕ) := (I n → ℝ) → ℝ

/-- Read a finite index as the actual signed coordinate `x.val - n`. -/
def coord {n : ℕ} (x : I n) : ℤ := (x.val : ℤ) - n

def absRoot {n : ℕ} (x : I n) : ℕ := (coord x).natAbs

theorem coord_mem {n : ℕ} (x : I n) : coord x ∈ Set.Icc (-(n : ℤ)) n := by
  have := x.isLt
  change -(n : ℤ) ≤ (x.val : ℤ) - n ∧ (x.val : ℤ) - n ≤ n
  omega

/-- The finite model enumerates each integer in `[-n,n]` once. -/
def coordEquiv (n : ℕ) : I n ≃ Set.Icc (-(n : ℤ)) n where
  toFun x := ⟨coord x, coord_mem x⟩
  invFun z := ⟨(z.1 + n).toNat, by have hz := z.property.2; omega⟩
  left_inv x := by apply Fin.ext; simp [coord]
  right_inv z := by
    apply Subtype.ext
    change (((z.val + n).toNat : ℤ) - n) = z.val
    have hz := z.property.1
    omega

/-- Evaluate a signed-interval test on an actual integer, extending by zero
outside the interval. This allows count labels without range certificates. -/
def eval {n : ℕ} (f : I n → ℝ) (z : ℤ) : ℝ :=
  if hz : z ∈ Set.Icc (-(n : ℤ)) n then f ((coordEquiv n).symm ⟨z, hz⟩) else 0

@[simp] theorem eval_coord {n : ℕ} (f : I n → ℝ) (x : I n) : eval f (coord x) = f x := by
  rw [eval, dif_pos (coord_mem x)]
  exact congrArg f ((coordEquiv n).symm_apply_apply x)

/-- Reflect a root set on both halves of the signed interval. -/
def indicator (n : ℕ) (B : Finset ℕ) (x : I n) : ℝ := if absRoot x ∈ B then 1 else 0

lemma indicator_mem (n : ℕ) (B : Finset ℕ) (x : I n) : indicator n B x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold indicator
  split <;> simp

/-- Probability average over `2*n+1` signed coordinates (not a sum divided by `n`). -/
def avg {n : ℕ} (f : I n → ℝ) : ℝ := (∑ x, f x) / Fintype.card (I n)

theorem avg_eq_sum_div {n : ℕ} (f : I n → ℝ) : avg f = (∑ x, f x) / (2 * (n : ℝ) + 1) := by
  simp [avg, I]

/-- For nonnegative tests the alternate `1/n` sum normalization gives an even
larger quartic main term. -/
theorem avg_le_sum_div_n {n : ℕ} (hn : 0 < n) {f : I n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    avg f ≤ (∑ x, f x) / (n : ℝ) := by
  rw [avg_eq_sum_div]
  exact div_le_div_of_nonneg_left (sum_nonneg fun x _ => hf x) (Nat.cast_pos.mpr hn) (by linarith)

private def signedRoots (B : Finset ℕ) : Finset ℤ :=
  (B.image fun b : ℕ => (b : ℤ)) ∪ (B.image fun b : ℕ => -(b : ℤ))

private lemma mem_signedRoots {z : ℤ} {B : Finset ℕ} : z ∈ signedRoots B ↔ z.natAbs ∈ B := by
  simp only [signedRoots, mem_union, mem_image]
  constructor
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) <;> simpa using hb
  · intro h
    rcases le_total 0 z with hz | hz
    · exact Or.inl ⟨_, h, Int.ofNat_natAbs_of_nonneg hz⟩
    · exact Or.inr ⟨_, h, by simp [Int.ofNat_natAbs_of_nonpos hz]⟩

private lemma card_signedRoots {n : ℕ} {B : Finset ℕ} (hB : B ⊆ Icc 1 n) :
    (signedRoots B).card = 2 * B.card := by
  have hd : Disjoint (B.image fun b : ℕ => (b : ℤ)) (B.image fun b : ℕ => -(b : ℤ)) := by
    apply Finset.disjoint_left.mpr
    rintro _ hz hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨b, _, h⟩ := mem_image.mp hw
    have := (mem_Icc.mp (hB ha)).1
    omega
  rw [signedRoots, card_union_of_disjoint hd, card_image_of_injective _ Nat.cast_injective,
    card_image_of_injective B (show Function.Injective (fun b : ℕ => -(b : ℤ)) from
      neg_injective.comp Nat.cast_injective), two_mul]

/-- Exact signed probability mass, including the empty interval of positive roots at `n=0`. -/
theorem avg_indicator {n : ℕ} {B : Finset ℕ} (hB : B ⊆ Icc 1 n) :
    avg (indicator n B) = 2 * (B.card : ℝ) / (2 * (n : ℝ) + 1) := by
  let s := univ.filter (fun x : I n => absRoot x ∈ B)
  have hs : s.card = (signedRoots B).card := by
    apply card_bij (fun x _ => coord x)
    · intro x hx
      exact mem_signedRoots.mpr (mem_filter.mp hx).2
    · intro a _ b _ hab
      apply (coordEquiv n).injective
      exact Subtype.ext hab
    · intro z hz
      have h : (z.natAbs : ℤ) ≤ n := by exact_mod_cast (mem_Icc.mp (hB (mem_signedRoots.mp hz))).2
      rw [Int.natCast_natAbs, abs_le] at h
      let x := (coordEquiv n).symm ⟨z, h⟩
      have hx : coord x = z := congrArg Subtype.val ((coordEquiv n).apply_symm_apply ⟨z, h⟩)
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, by simpa only [absRoot, hx] using mem_signedRoots.mp hz⟩, hx⟩
  rw [avg_eq_sum_div]
  simp only [indicator, Finset.sum_boole]
  change (s.card : ℝ) / _ = _
  rw [hs, card_signedRoots hB, Nat.cast_mul, Nat.cast_ofNat]

/-- The signed probability density controls the original root density by an absolute constant. -/
theorem root_density_le_twice_avg {n : ℕ} {B : Finset ℕ} (hn : 0 < n) (hB : B ⊆ Icc 1 n) :
    (B.card : ℝ) / n ≤ 2 * avg (indicator n B) := by
  rw [avg_indicator hB, ← mul_div_assoc]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by positivity)).mpr
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) (sub_nonneg.mpr h)]

/- ## Collision support -/

/-- A true integer equal sum of two squares, with four distinct absolute roots. -/
def IntCollision (a b c d : ℤ) : Prop :=
  a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 ∧ [a.natAbs, b.natAbs, c.natAbs, d.natAbs].Nodup

def Collision {n : ℕ} (a b c d : I n) : Prop :=
  IntCollision (coord a) (coord b) (coord c) (coord d)

/-- Sidonicity pairs the actual absolute values, irrespective of signs. -/
theorem abs_pairing {B : Finset ℕ} (hS : IsSidon (squares B : Set ℕ))
    {a b c d : ℤ} (ha : a.natAbs ∈ B) (hb : b.natAbs ∈ B) (hc : c.natAbs ∈ B) (hd : d.natAbs ∈ B)
    (he : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a.natAbs = c.natAbs ∧ b.natAbs = d.natAbs) ∨ (a.natAbs = d.natAbs ∧ b.natAbs = c.natAbs) := by
  have hn : a.natAbs ^ 2 + b.natAbs ^ 2 = c.natAbs ^ 2 + d.natAbs ^ 2 := by
    exact_mod_cast (by simpa only [Int.natCast_natAbs, sq_abs] using he :
      (a.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2 = (c.natAbs : ℤ) ^ 2 + (d.natAbs : ℤ) ^ 2)
  rcases hS _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hc) _ (mem_image_of_mem _ hb)
    _ (mem_image_of_mem _ hd) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨square_injective h₁, square_injective h₂⟩
  · exact Or.inr ⟨square_injective h₁, square_injective h₂⟩

theorem collision_product_zero {n : ℕ} {B : Finset ℕ} (hS : IsSidon (squares B : Set ℕ))
    {a b c d : I n} (h : Collision a b c d) :
    indicator n B a * indicator n B b * indicator n B c * indicator n B d = 0 := by
  by_cases ha : absRoot a ∈ B <;> by_cases hb : absRoot b ∈ B <;>
    by_cases hc : absRoot c ∈ B <;> by_cases hd : absRoot d ∈ B <;> simp [indicator, *]
  have hout := (List.nodup_cons.mp h.2).1
  change absRoot a ∉ [absRoot b, absRoot c, absRoot d] at hout
  rcases abs_pairing hS ha hb hc hd h.1 with ⟨he, _⟩ | ⟨he, _⟩
  · change absRoot a = absRoot c at he
    exact hout (by simp [he])
  · change absRoot a = absRoot d at he
    exact hout (by simp [he])

/-- Minimal support requirement: annihilating all true collision monomials
annihilates the count. It imposes no normalization or positivity on the weights. -/
def CountsCollisions {n : ℕ} (C : (I n → ℝ) → ℝ) : Prop :=
  ∀ f, (∀ a b c d, Collision a b c d → f a * f b * f c * f d = 0) → C f = 0

lemma count_indicator_zero {n : ℕ} {C : (I n → ℝ) → ℝ} (hs : CountsCollisions C)
    {B : Finset ℕ} (hS : IsSidon (squares B : Set ℕ)) : C (indicator n B) = 0 :=
  hs _ fun _ _ _ _ => collision_product_zero hS

/-- Finite weighted counts on actual, distinct-absolute collisions satisfy the
support interface. The weights can even be signed and labels can be repeated. -/
theorem countsCollisions_sum {κ : Type*} {n : ℕ} (s : Finset κ) (w : κ → ℝ)
    (a b c d : κ → I n) (hs : ∀ j ∈ s, Collision (a j) (b j) (c j) (d j)) :
    CountsCollisions (fun f => ∑ j ∈ s, w j * (f (a j) * f (b j) * f (c j) * f (d j))) := by
  intro f hf
  exact sum_eq_zero fun j hj => by rw [hf _ _ _ _ (hs j hj), mul_zero]

/-- The same support certificate for a weighted chart in actual integer
coordinates. There is no need to cut down the label set to enforce `[-n,n]`:
`eval` makes every out-of-interval term zero. -/
theorem countsCollisions_sum_int {κ : Type*} (n : ℕ) (s : Finset κ) (w : κ → ℝ)
    (a b c d : κ → ℤ) (hs : ∀ j ∈ s, IntCollision (a j) (b j) (c j) (d j)) :
    CountsCollisions (fun f : I n → ℝ => ∑ j ∈ s,
      w j * (eval f (a j) * eval f (b j) * eval f (c j) * eval f (d j))) := by
  intro f hf
  apply sum_eq_zero
  intro j hj
  by_cases ha : a j ∈ Set.Icc (-(n : ℤ)) n
  case neg => simp [eval, ha]
  by_cases hb : b j ∈ Set.Icc (-(n : ℤ)) n
  case neg => simp [eval, hb]
  by_cases hc : c j ∈ Set.Icc (-(n : ℤ)) n
  case neg => simp [eval, hc]
  by_cases hd : d j ∈ Set.Icc (-(n : ℤ)) n
  case neg => simp [eval, hd]
  simp only [eval, dif_pos ha, dif_pos hb, dif_pos hc, dif_pos hd]
  apply mul_eq_zero_of_right
  apply hf
  have hcoord (z : Set.Icc (-(n : ℤ)) n) : coord ((coordEquiv n).symm z) = z.val :=
    congrArg Subtype.val ((coordEquiv n).apply_symm_apply z)
  simpa only [Collision, hcoord] using hs j hj

/- ## The power saving from a count lower bound -/

/-- A positive integer power is power-small only if the base is power-small. -/
theorem tiny_of_pow {X F : ι → ℝ} (hX : Tendsto X U atTop) {k : ℕ} (hk : k ≠ 0)
    (h : Tiny U X (fun i => F i ^ k)) : Tiny U X F := by
  obtain ⟨δ, hδ, he⟩ := h
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  refine ⟨δ / k, div_pos hδ hk', ?_⟩
  filter_upwards [he, hX.eventually_ge_atTop 0] with i hi hx
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (Real.rpow_nonneg hx _) hk).mp
  rw [← abs_pow, ← Real.rpow_mul_natCast hx, neg_mul, div_mul_cancel₀ _ hk'.ne']
  exact hi

/-- An upper bound on `c * F^4` by a signed tiny error forces `F` tiny. -/
theorem tiny_of_quartic_le {X F e : ι → ℝ} (hX : Tendsto X U atTop)
    {c : ℝ} (hc : 0 < c) (he : Tiny U X e) (h : ∀ᶠ i in U, c * F i ^ 4 ≤ e i) : Tiny U X F := by
  apply tiny_of_pow hX (k := 4) (by decide)
  apply (he.mul_subpow (Subpow.const hX c⁻¹) hX).of_eventually_le
  filter_upwards [h] with i hi
  calc
    |F i ^ 4| = F i ^ 4 := abs_of_nonneg (by positivity)
    _ ≤ e i / c := (le_div_iff₀ hc).mpr (by rwa [mul_comm])
    _ ≤ |e i * c⁻¹| := by simpa only [div_eq_mul_inv] using le_abs_self (e i / c)

/-- The lower estimate is needed only for `[0,1]`-valued tests. The tiny error
may depend on the *whole family* of tests; no uniform selection is required. -/
def CountLower (U : Ultrafilter ι) (N : ι → ℕ) (C : (i : ι) → Count (N i)) (c : ℝ) : Prop :=
  ∀ f : (i : ι) → I (N i) → ℝ, (∀ i x, f i x ∈ Set.Icc 0 1) →
    ∃ e : ι → ℝ, Tiny U (fun i => (N i : ℝ)) e ∧
      ∀ᶠ i in U, c * avg (f i) ^ 4 - e i ≤ C i (f i)

variable {C : (i : ι) → Count (N i)} {c : ℝ}

/-- A common error and an eventual uniform finite lower bound suffice. -/
theorem countLower_of_uniform {e : ι → ℝ} (he : Tiny U (fun i => (N i : ℝ)) e)
    (h : ∀ᶠ i in U, ∀ f : I (N i) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) → c * avg f ^ 4 - e i ≤ C i f) :
    CountLower U N C c := fun f hf => ⟨e, he, h.mono fun i hi => hi (f i) (hf i)⟩

/-- Most economical interface: the quartic bound is needed only on the
maximizing indicators after subtracting a count known to vanish there. -/
theorem tiny_m_of_indicator_bound (hN : Tendsto N U atTop) (hc : 0 < c) {e : ι → ℝ}
    (he : Tiny U (fun i => (N i : ℝ)) e)
    (hl : ∀ᶠ i in U, c * avg (indicator (N i) (roots (N i))) ^ 4 ≤ e i) :
    Tiny U (fun i => (N i : ℝ)) (fun i => density m (N i)) := by
  have hX : Tendsto (fun i => (N i : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hN
  have hm := tiny_of_quartic_le hX hc he hl
  apply (hm.mul_subpow (Subpow.const hX 2) hX).of_eventually_le
  filter_upwards [hN.eventually_gt_atTop 0] with i hi
  rw [density, abs_of_nonneg (by positivity), ← (roots_spec (N i)).2.2]
  exact (root_density_le_twice_avg hi (roots_spec (N i)).1).trans
    ((mul_comm _ _).le.trans (le_abs_self _))

/-- Abstract collision-to-density implication, for arbitrary diverging natural
scales on an arbitrary ultrafilter, not just for the prime-shell sequence. -/
theorem tiny_m_of_counts (hN : Tendsto N U atTop) (hs : ∀ᶠ i in U, CountsCollisions (C i))
    (hc : 0 < c) (hl : CountLower U N C c) :
    Tiny U (fun i => (N i : ℝ)) (fun i => density m (N i)) := by
  let f := fun i => indicator (N i) (roots (N i))
  obtain ⟨e, he, hle⟩ := hl f fun _ _ => indicator_mem _ _ _
  apply tiny_m_of_indicator_bound hN hc he
  filter_upwards [hs, hle] with i hsi hi
  have hz : C i (f i) = 0 := count_indicator_zero hsi (roots_spec (N i)).2.1
  rw [hz, sub_nonpos] at hi
  exact hi

theorem eventual_saving_of_counts (hN : Tendsto N U atTop) (hs : ∀ᶠ i in U, CountsCollisions (C i))
    (hc : 0 < c) (hl : CountLower U N C c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in U, (m (N i) : ℝ) ≤ (N i : ℝ) ^ (1 - 2 * ε) :=
  (tiny_density_iff hN).mp (tiny_m_of_counts hN hs hc hl)

/-- One exponent and one eventual set work *simultaneously* for all Sidon root sets. -/
theorem eventual_all_roots_le_of_counts (hN : Tendsto N U atTop)
    (hs : ∀ᶠ i in U, CountsCollisions (C i)) (hc : 0 < c) (hl : CountLower U N C c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in U, ∀ B ⊆ Icc 1 (N i), IsSidon (squares B : Set ℕ) →
      (B.card : ℝ) ≤ (N i : ℝ) ^ (1 - 2 * ε) := by
  obtain ⟨ε, hε, he⟩ := eventual_saving_of_counts hN hs hc hl
  exact ⟨ε, hε, he.mono fun _ hi _ hB hS => (Nat.cast_le.mpr (card_le_m hB hS)).trans hi⟩

theorem not_nearFull_of_counts (hN : Tendsto N U atTop) (hs : ∀ᶠ i in U, CountsCollisions (C i))
    (hc : 0 < c) (hl : CountLower U N C c) : ¬ NearFull m :=
  not_nearFull_of_cofinalSaving (cofinalSaving_of_tiny hN (tiny_m_of_counts hN hs hc hl))

/- ## The good prime shells -/

/-- Here `P=4^k` is the *rational norm scale*, the bottom of the prime shell. -/
def shellP (k : ℕ) : ℕ := 4 ^ k

def shellN (k : ℕ) : ℕ := shellP k ^ 32

/-- The same sequence of shell indices works for every exponent loss. -/
def RichShells (k : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
    (shellP (k j) : ℝ) ^ (1 - δ) ≤ (PrimeShell773.splitPrimes (k j)).card

theorem exists_rich_shells : ∃ k : ℕ → ℕ, StrictMono k ∧ RichShells k := by
  obtain ⟨k, hk, _, hgood⟩ := PrimeShell773.exists_dyadic_sequence
  refine ⟨k, hk, fun δ hδ => ?_⟩
  simpa only [shellP, Nat.cast_pow, Nat.cast_ofNat, pow_right_comm (2 : ℝ) _ 2,
    show (2 : ℝ) ^ 2 = 4 by norm_num] using hgood δ hδ

theorem tendsto_shellN {k : ι → ℕ} {L : Filter ι} (hk : Tendsto k L atTop) :
    Tendsto (fun i => shellN (k i)) L atTop :=
  (tendsto_pow_atTop (α := ℕ) (n := 32) (by decide)).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ))).comp hk)

/-- Purely analytic input expected on a selected sequence: a supported count
and a positive constant in its lower bound (both may depend on the sequence). -/
def HasCountEstimate (U : Ultrafilter ι) (N : ι → ℕ) : Prop :=
  ∃ (C : (i : ι) → Count (N i)) (c : ℝ), 0 < c ∧ (∀ᶠ i in U, CountsCollisions (C i)) ∧
    CountLower U N C c

/-- An estimate on one already-chosen subsequence suffices; no uniformity
in the choice of the good shell sequence is required. -/
theorem not_nearFull_of_one_primeShell {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop)
    {k : ℕ → ℕ} (hk : StrictMono k) (estimate : HasCountEstimate V (fun j => shellN (k j))) :
    ¬ NearFull m := by
  obtain ⟨C, c, hc, hs, hl⟩ := estimate
  exact not_nearFull_of_counts (tendsto_shellN (hk.tendsto_atTop.mono_left hV)) hs hc hl

/-- Choose a good prime-shell subsequence and retain the actual upper-bound
witness there. `U` is any ultrafilter refining `atTop` on the sequence index. -/
theorem primeShell_saving (V : Ultrafilter ℕ) (hV : (V : Filter ℕ) ≤ atTop)
    (estimate : ∀ k : ℕ → ℕ, StrictMono k → RichShells k →
      HasCountEstimate V (fun j => shellN (k j))) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ RichShells k ∧ Tendsto (fun j => shellN (k j)) V atTop ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in V, (m (shellN (k j)) : ℝ) ≤ (shellN (k j) : ℝ) ^ (1 - 2 * ε) := by
  obtain ⟨k, hk, hr⟩ := exists_rich_shells
  obtain ⟨C, c, hc, hs, hl⟩ := estimate k hk hr
  have hN := tendsto_shellN (hk.tendsto_atTop.mono_left hV)
  exact ⟨k, hk, hr, hN, eventual_saving_of_counts hN hs hc hl⟩

/-- The full negation on natural arguments, although the count estimate is
used only on *one* sequence of rich prime shells `N=(4^(k j))^32`. -/
theorem not_nearFull_of_primeShell (V : Ultrafilter ℕ) (hV : (V : Filter ℕ) ≤ atTop)
    (estimate : ∀ k : ℕ → ℕ, StrictMono k → RichShells k →
      HasCountEstimate V (fun j => shellN (k j))) : ¬ NearFull m := by
  obtain ⟨_, _, _, hN, ε, hε, he⟩ := primeShell_saving V hV estimate
  exact not_nearFull_of_cofinalSaving ⟨ε, hε, hN.frequently he.frequently⟩

end
end Finish773
