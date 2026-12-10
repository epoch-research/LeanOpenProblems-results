import FormalConjecturesUtil

/-!
# Avoiding algebraic lengths in an ultraproduct

`algMenu m` consists of exactly `m` algebraic reals. If the menu size parameter
along an ultrafilter tends to infinity, eventual avoidance makes the real germ
transcendental over `ℚ`. Only a *single polynomial's* finite set of real roots
has to be in the menu at a time.
-/

namespace Erdos104.MobileGerm

open Filter Polynomial

noncomputable section

private def algEnum : ℕ ≃ {x : ℝ // IsAlgebraic ℚ x} :=
  Classical.choice <| Cardinal.eq.mp <| Cardinal.mk_nat.trans
    (Algebraic.cardinalMk_of_countable_of_charZero ℚ ℝ).symm

private def algValue : ℕ ↪ ℝ := algEnum.toEmbedding.trans (Function.Embedding.subtype _)

/-- The first `m` entries of a fixed bijective enumeration of the algebraic reals. -/
def algMenu (m : ℕ) : Finset ℝ := (Finset.range m).map algValue

theorem algMenu_strictMono : StrictMono algMenu :=
  fun _ _ h => Finset.map_ssubset_map.mpr (Finset.strictMono_range h)

theorem algMenu_mono : Monotone algMenu := algMenu_strictMono.monotone

@[simp] theorem card_algMenu (m : ℕ) : (algMenu m).card = m := by simp [algMenu]

theorem card_algMenu_le (m : ℕ) : (algMenu m).card ≤ m := (card_algMenu m).le

theorem isAlgebraic_of_mem_algMenu {m : ℕ} {x : ℝ} (hx : x ∈ algMenu m) : IsAlgebraic ℚ x := by
  obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp hx
  exact (algEnum n).property

/-- Every fixed algebraic real belongs to all sufficiently large menus. -/
theorem eventually_mem_algMenu {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∀ᶠ m in atTop, x ∈ algMenu m := by
  let a : {z : ℝ // IsAlgebraic ℚ z} := ⟨x, hx⟩
  filter_upwards [eventually_gt_atTop (algEnum.symm a)] with m hm
  exact Finset.mem_map.mpr
    ⟨_, Finset.mem_range.mpr hm, congrArg Subtype.val (algEnum.apply_symm_apply a)⟩

/-- A single large menu covers every real root of a fixed nonzero rational polynomial.
For `p = 0`, Mathlib defines `p.rootSet ℝ` to be empty. -/
theorem eventually_rootSet_subset_algMenu (p : ℚ[X]) :
    ∀ᶠ m in atTop, p.rootSet ℝ ⊆ (algMenu m : Set ℝ) :=
  eventually_subset_of_finite (p.rootSet_finite ℝ) fun _ hx =>
    eventually_mem_algMenu ⟨p, mem_rootSet.mp hx⟩

variable {α : Type*}

/-- Rational polynomial evaluation commutes with passage to a germ. -/
theorem aeval_ofFun {l : Filter α} {K : Type*} [Ring K] [Algebra ℚ K] [Algebra ℚ (Germ l K)]
    (d : α → K) (p : ℚ[X]) :
    aeval (Germ.ofFun d : Germ l K) p = Germ.ofFun (fun i => aeval (d i) p) := by
  let φ := (Germ.coeRingHom (R := K) l).toRatAlgHom
  change aeval (φ d) p = φ _
  rw [aeval_algHom_apply, aeval_pi_apply]

/-- Equality to zero of a rational polynomial in a germ is eventual equality to zero. -/
theorem aeval_ofFun_eq_zero_iff {l : Filter α} {K : Type*} [Ring K] [Algebra ℚ K]
    [Algebra ℚ (Germ l K)] (d : α → K) (p : ℚ[X]) :
    aeval (Germ.ofFun d : Germ l K) p = 0 ↔ ∀ᶠ i in l, aeval (d i) p = 0 := by
  rw [aeval_ofFun]
  exact Germ.coe_eq (g := fun _ => 0)

variable {u : Ultrafilter α} {m : α → ℕ}

/-- Transfer from avoidance of growing finite menus to transcendence of the real germ. -/
theorem transcendental_of_avoid_algMenu (hm : Tendsto m u atTop) {d : α → ℝ}
    (hd : ∀ᶠ i in u, d i ∉ algMenu (m i)) :
    Transcendental ℚ (Germ.ofFun d : Germ (u : Filter α) ℝ) := by
  rintro ⟨p, hp, hz⟩
  have hroots := hm.eventually (eventually_rootSet_subset_algMenu p)
  have hzero := (aeval_ofFun_eq_zero_iff (l := u.toFilter) d p).mp hz
  obtain ⟨i, hi, hz', hd'⟩ := (hroots.and (hzero.and hd)).exists
  exact hd' (hi ((mem_rootSet_of_ne hp).mpr hz'))

/-- Representative-free form: `LiftRel` is eventual pointwise avoidance for any representatives.
In particular `d` can be `(x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2` in the real germ field. -/
theorem transcendental_of_liftRel_avoid_algMenu (hm : Tendsto m u atTop)
    {d : Germ u.toFilter ℝ}
    (hd : Germ.LiftRel (fun z n => z ∉ algMenu n) d (Germ.ofFun m)) : Transcendental ℚ d := by
  induction d using Germ.inductionOn with
  | h d => exact transcendental_of_avoid_algMenu hm hd

/-- Squared Cartesian distance of two pairs of real coordinate germs, with the avoidance
hypothesis stated directly on the four input sequences. -/
theorem transcendental_sqDist_of_avoid_algMenu (hm : Tendsto m u atTop) {x₁ x₂ y₁ y₂ : α → ℝ}
    (hd : ∀ᶠ i in u, (x₁ i - x₂ i) ^ 2 + (y₁ i - y₂ i) ^ 2 ∉ algMenu (m i)) :
    Transcendental ℚ ((Germ.ofFun x₁ - Germ.ofFun x₂) ^ 2 +
      (Germ.ofFun y₁ - Germ.ofFun y₂) ^ 2 : Germ u.toFilter ℝ) :=
  transcendental_of_avoid_algMenu hm hd

/-- Version for four arbitrary real germs with pointwise avoidance on their chosen representatives. -/
theorem transcendental_sqDist_of_out_avoid_algMenu (hm : Tendsto m u atTop)
    {x₁ x₂ y₁ y₂ : Germ u.toFilter ℝ}
    (hd : ∀ᶠ i in u, (x₁.out i - x₂.out i) ^ 2 + (y₁.out i - y₂.out i) ^ 2 ∉ algMenu (m i)) :
    Transcendental ℚ ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  have out_eq (x : Germ u.toFilter ℝ) : Germ.ofFun x.out = x := Quotient.out_eq x
  simpa only [out_eq] using transcendental_sqDist_of_avoid_algMenu hm hd

/-- In particular this supplies characteristic zero for complex germs, without an order.
Use `open scoped Erdos104.MobileGerm` to enable it outside the namespace. -/
scoped instance germCharZero (l : Filter α) [NeBot l] (K : Type*) [AddMonoidWithOne K]
    [CharZero K] : CharZero (Germ l K) :=
  ⟨fun _ _ h => Nat.cast_injective (R := K) ((Germ.const_inj (l := l)).mp h)⟩

/-- Applying `Complex.ofReal` coordinatewise preserves transcendence of a real germ. -/
theorem transcendental_map_ofReal {z : Germ u.toFilter ℝ} (hz : Transcendental ℚ z) :
    Transcendental ℚ (Germ.map Complex.ofReal z) := by
  induction z using Germ.inductionOn with
  | h d =>
    rintro ⟨p, hp, hzero⟩
    have hc := (aeval_ofFun_eq_zero_iff (l := u.toFilter) (fun i => (d i : ℂ)) p).mp hzero
    exact hz ⟨p, hp, (aeval_ofFun_eq_zero_iff (l := u.toFilter) d p).mpr <|
      hc.mono fun i hi => (aeval_algebraMap_eq_zero_iff ℂ (d i) p).mp hi⟩

/-- The hypercomplex image of a sequence avoiding the real menus is transcendental. -/
theorem transcendental_ofReal_of_avoid_algMenu (hm : Tendsto m u atTop) {d : α → ℝ}
    (hd : ∀ᶠ i in u, d i ∉ algMenu (m i)) :
    Transcendental ℚ (Germ.ofFun (fun i => (d i : ℂ)) : Germ u.toFilter ℂ) :=
  transcendental_map_ofReal (transcendental_of_avoid_algMenu hm hd)

end

end Erdos104.MobileGerm
