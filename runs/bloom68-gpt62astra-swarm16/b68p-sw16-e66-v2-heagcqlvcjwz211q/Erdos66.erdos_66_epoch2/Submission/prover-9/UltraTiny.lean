import Submission.E66World
import Submission.FarSlab

/-! # Uniform negligibility of representations with an ultra-small operand

If `a < X`, for `X` shorter than the big era's low period, the complementary coordinates
`ctx (n−a)` are all distinct. We need not use anything about membership of `a` in the set,
only whether these independent complementary vertices have been activated. Their tail is
a single elementary product bound, with no bipartite degrees or color multiplicity.
-/
namespace Erdos66.Tiny
open Finset MeasureTheory Filter
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Ordered actual pairs for which at least one of the two summands is tiny. -/
def pairs (A : Set ℕ) (n X : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun z ↦ z.1∈A ∧ z.2∈A ∧ min z.1 z.2 < X

/-- Big endpoints of all potential tiny-side points. -/
def pool (S : Window.Layout) (n X : ℕ) : Finset Window.Raw :=
  (range X).image fun a ↦ S.ctx (n-a)

lemma mem_pool {S : Window.Layout} {n X : ℕ} {v : Window.Raw} :
    v ∈ pool S n X ↔ ∃ a < X, S.ctx (n-a) = v := by simp [pool]

lemma card_pool_le (S : Window.Layout) (n X : ℕ) : (pool S n X).card ≤ X :=
  (card_image_le.trans_eq (card_range _))

/-- The geometry condition for distinct complementary vertices, relaxing any requirement on
which of several big eras each vertex occupies. -/
structure Fits (S : Window.Layout) (n X : ℕ) : Prop where
  target : X≤n+1
  low : ∀a<X, X≤S.L (S.ctx (n-a)).era

lemma ctx_injOn {S : Window.Layout} {n X : ℕ} (fit : Fits S n X) :
    Set.InjOn (fun a ↦ S.ctx (n-a)) (range X : Set ℕ) := by
  intro a ha b hb e
  have ha' : a<X := mem_range.mp ha
  have hb' : b<X := mem_range.mp hb
  let i := (S.ctx (n-a)).era
  have he : i=(S.ctx (n-b)).era := congrArg Window.Raw.era e
  have hl := congrArg Window.Raw.low e
  change (n-a)%S.L i=(n-b)%S.L (S.ctx (n-b)).era at hl
  rw [← he] at hl
  have hsub : n-a ≡ n-b [MOD S.L i] := hl
  have htot : (n-a)+a ≡ (n-b)+b [MOD S.L i] := by
    have hX := fit.target
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
  exact (hsub.add_left_cancel htot).eq_of_lt_of_lt (ha'.trans_le (fit.low a ha'))
    (hb'.trans_le (fit.low a ha'))

/-- Count of all potentially active big operands in the `a<X` matching. -/
def live (G : World) (n X : ℕ) (ω : G.Ω) : Finset Window.Raw :=
  (pool G.layout n X).filter fun v ↦ (ω v).isSome

lemma pairs_le_live (G : World) {n X : ℕ} (fit : Fits G.layout n X) (ω : G.Ω) :
    (pairs (G.A ω) n X).card ≤ 2*(live G n X ω).card := by
  let T := (range X).filter fun a ↦ (ω (G.ctx (n-a))).isSome
  have hact {a} (ha : a∈G.A ω) : (ω (G.ctx a)).isSome = true := by
    rw [(G.mem_A ω a).mp ha |>.2.2]; rfl
  have hsub : pairs (G.A ω) n X ⊆ (T.image (fun a ↦ (a,n-a))) ∪ (T.image (fun a ↦ (n-a,a))) := by
    rintro ⟨a,b⟩ hp
    have ⟨hn,ha,hb,hmin⟩ := mem_filter.mp hp
    change (a,b)∈antidiagonal n at hn
    have hab : a+b=n := by simpa using hn
    have hy : n-a=b := by omega
    have hx : n-b=a := by omega
    change min a b<X at hmin
    rcases (min_lt_iff.mp hmin) with h | h
    · apply mem_union_left; apply mem_image.mpr; exact ⟨a,mem_filter.mpr ⟨mem_range.mpr h,hy ▸ hact hb⟩,by rw [hy]⟩
    · apply mem_union_right; apply mem_image.mpr; exact ⟨b,mem_filter.mpr ⟨mem_range.mpr h,hx ▸ hact ha⟩,by rw [hx]⟩
  have hT : T.card ≤ (live G n X ω).card := by
    have hc : (T.image fun a ↦ G.ctx (n-a)).card = T.card :=
      card_image_of_injOn (ctx_injOn fit |>.mono <| by intro a ha; exact (mem_filter.mp ha).1)
    rw [←hc]; apply card_le_card; intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_pool.mpr ⟨a,mem_range.mp (mem_filter.mp ha).1,rfl⟩,(mem_filter.mp ha).2⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le ..
    _ ≤ T.card + T.card := add_le_add card_image_le card_image_le
    _ ≤ _ := by omega

section ProductTail
variable {V : Type*} {B : V → Type*} [∀v,MeasurableSpace (B v)]
    (P : (v:V)→Measure (B v)) [∀ v,IsProbabilityMeasure (P v)]

/-- A union over subsets of a fixed cardinality, directly in the full product measure. -/
lemma active_tail (born : (v:V)→Set (B v)) (hb : ∀ v, MeasurableSet (born v))
    (S : Finset V) (r : ℕ) (q : ℝ≥0∞) (hq : ∀v∈S, P v (born v) ≤ q) :
    (Measure.infinitePi P) {ω | r ≤ (S.filter (fun v ↦ ω v ∈ born v)).card} ≤
      ((S.card:ℝ≥0∞)*q)^r := by
  classical
  let μ := Measure.infinitePi P
  have hsub : {ω | r ≤ (S.filter (fun v ↦ ω v ∈ born v)).card} ⊆
      ⋃ t ∈ S.powersetCard r, Set.pi (t : Set V) born := by
    intro ω h
    obtain ⟨t,ht,hcard⟩ := exists_subset_card_eq h
    exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨mem_powersetCard.mpr ⟨ht.trans (filter_subset ..),hcard⟩,
      Set.mem_pi.mpr (fun v hv ↦ (mem_filter.mp (ht hv)).2)⟩⟩
  have hpow (t : Finset V) (ht : t∈S.powersetCard r) : μ (Set.pi t born) ≤ q^r := by
    obtain ⟨ht,hcard⟩ := mem_powersetCard.mp ht
    rw [show μ=Measure.infinitePi P from rfl,Measure.infinitePi_pi _ (fun v _ ↦ hb v)]
    simpa [hcard] using (prod_le_prod' (g := fun _ ↦ q) (fun v hv ↦ hq v (ht hv)))
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_biUnion_finset_le (S.powersetCard r) _
    _ ≤ ∑ _∈S.powersetCard r, q^r := sum_le_sum hpow
    _ ≤ _ := by
      rw [sum_const,card_powersetCard,nsmul_eq_mul,mul_pow]
      exact mul_le_mul' (by exact_mod_cast Nat.choose_le_pow S.card r) le_rfl

end ProductTail


/-- Event that the complementary raw vertex is on; its graph color need not equal the one
actually required by its represented integer. -/
def born (G : World) (v : Window.Raw) : Set (Option (G.Palette v)) := {o | o.isSome}

lemma measurable_born (G : World) [∀v,MeasurableSpace (Option (G.Palette v))]
    [∀v,MeasurableSingletonClass (Option (G.Palette v))] (v : Window.Raw) :
    MeasurableSet (born G v) := by
  have e : born G v = ({none} : Set (Option (G.Palette v)))ᶜ := by
    ext o; cases o <;> simp [born]
  rw [e]; exact (measurableSet_singleton _).compl

section Tail
variable (G : World) [∀v,MeasurableSpace (Option (G.Palette v))]
    [∀v,MeasurableSingletonClass (Option (G.Palette v))]
    (P : (v:Window.Raw)→ Measure (Option (G.Palette v))) [∀v,IsProbabilityMeasure (P v)]

/-- Easy numerical version: `X q_v ≤ B` separately for each possible big vertex suffices,
without a further global max over unrelated eras. -/
lemma live_tail {n X : ℕ} {q : Window.Raw→ℝ} (hP : ∀v, P v (born G v) ≤ ENNReal.ofReal (q v))
    {B : ℝ} (hB : 0≤B) (hq : ∀ a<X, (X:ℝ)*q (G.ctx (n-a)) ≤ B) (r : ℕ) :
    (Measure.infinitePi P) {ω | r ≤ (live G n X ω).card} ≤ ENNReal.ofReal (B^r) := by
  by_cases hx : X=0
  · subst X; cases r <;> simp [live,pool]
  have hX : (0:ℝ)<X := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
  have hqv (v : Window.Raw) (hv : v∈pool G.layout n X) : P v (born G v) ≤ ENNReal.ofReal (B/X) := by
    obtain ⟨a,ha,rfl⟩ := mem_pool.mp hv
    exact (hP _).trans (ENNReal.ofReal_le_ofReal <| (le_div_iff₀ hX).mpr (by simpa [mul_comm] using hq a ha))
  have h := active_tail P (born G) (measurable_born G) (pool G.layout n X) r (ENNReal.ofReal (B/X)) hqv
  have e : {ω : G.Ω | r≤(live G n X ω).card} =
      {ω | r ≤ ((pool G.layout n X).filter (fun v ↦ ω v∈born G v)).card} := by
    ext ω
    change r≤(live G n X ω).card ↔ _
    have hf : live G n X ω = (pool G.layout n X).filter (fun v ↦ ω v ∈ born G v) := by
      ext v; constructor
      · intro h; exact Finset.mem_filter.mpr (Finset.mem_filter.mp h)
      · intro h; exact Finset.mem_filter.mpr (Finset.mem_filter.mp h)
    rw [hf]; rfl
  rw [e]
  refine h.trans ?_
  rw [ENNReal.ofReal_pow hB]
  apply pow_le_pow_left' _ r
  have hpool : ((pool G.layout n X).card:ℝ≥0∞)≤X := by exact_mod_cast card_pool_le G.layout n X
  calc
    _ ≤ (X:ℝ≥0∞)*ENNReal.ofReal (B/X) := mul_le_mul' hpool le_rfl
    _ = _ := by rw [← ENNReal.ofReal_natCast X, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; field_simp

/-- Tiny side o(j), simultaneously for all targets in all late dyadic slabs, on one
probability-one set. Geometry and mass conditions are only imposed eventually. -/
theorem ae_small {X : ℕ→ℕ} {δ : ℕ→ℝ} {q : Window.Raw→ℝ}
    (hP : ∀v, P v (born G v) ≤ ENNReal.ofReal (q v))
    (hfit : ∀ᶠ j : ℕ in atTop, ∀ n, 2^j≤n → n<2^(j+1) → Fits G.layout n (X j))
    (hmass : ∀ᶠ j : ℕ in atTop, ∀ n, 2^j≤n → n<2^(j+1) →
      ∀a<X j, (X j:ℝ)*q (G.ctx (n-a)) ≤ Real.exp (-δ j*j))
    (hδ : ∀ᶠ j in atTop, 0≤δ j ∧ δ j≤1)
    (hgrow : Tendsto (fun j : ℕ ↦ δ j*Real.sqrt ((j:ℝ)/2)) atTop atTop) :
    ∀ᵐ ω ∂Measure.infinitePi P, ∀ ε:ℝ, 0<ε → ∀ᶠ j : ℕ in atTop,
      ∀ n, 2^j≤n → n<2^(j+1) → ((pairs (G.A ω) n (X j)).card:ℝ) ≤ ε*j := by
  let F j n (ω : G.Ω) := (pairs (G.A ω) n (X j)).card
  let Z j n (ω : G.Ω) := (live G n (X j) ω).card
  apply FarSlab.ae_forall_eventually_far_le (F := F) (Z := Z) (W := fun _ ↦ 2)
    (δ:=δ) (M:=fun _ ↦ 0) (C:=0)
  · filter_upwards [hfit] with j hj n hn hn' ω; exact pairs_le_live G (hj n hn hn') ω
  · filter_upwards [hmass] with j hj n hn hn' r hr
    have h := live_tail G P hP (Real.exp_pos _).le (hj n hn hn') r
    have hr' : r ≤ 2*r*r := by nlinarith only [Nat.mul_le_mul_left r (show 1≤r by omega)]
    calc
      _ ≤ (Measure.infinitePi P) {ω | r ≤ (live G n (X j) ω).card} :=
        measure_mono (fun ω hw ↦ hr'.trans hw)
      _ ≤ _ := h
      _ = _ := by simp [← Real.exp_nat_mul]; congr 2; ring
  · filter_upwards with j; simp
  · exact hδ
  · simpa using hgrow

end Tail

/-- A common slab-numerical calibration, for `X ≈ exp(f S/4)` and
`q_big ≪ exp(−3 f S/8)`. -/
lemma budget_of_exp {X : ℕ} {q F : ℝ} (hX : (X:ℝ) ≤ Real.exp (F/4))
    (hq : q ≤ Real.exp (-3*F/8)) : X*q ≤ Real.exp (-F/8) := by
  calc
    _ ≤ (X:ℝ)*Real.exp (-3*F/8) := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hX (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)

end
end Erdos66.Tiny
