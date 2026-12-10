import Submission.GrowClean
import Submission.StableRoot

/-!
# From dense finite charts to a common prepared mark root

All counts use the thinned chart *including* the exceptional marks. Constants
are chosen before thinning. The caller may then choose any standard bottom
exponent above the stopping level, without specifying a target top exponent.
-/

noncomputable section

namespace Erdos104.ChooseRoot

open Filter Finset RootPrep GridMax
open scoped Classical

/-- Numerical data for retained density `δ/2`. The cutoff `c` is a parameter,
not a choice made in response to any of the root-preparation constants. -/
structure Constants (C : ℕ) (K δ c : ℝ) where
  α : ℝ
  γ : ℝ
  β : ℝ
  θ : ℝ
  η : ℝ
  a : ℝ
  κ : ℝ
  L : ℝ
  B : ℕ
  K_pos : 0 < K
  δ_pos : 0 < δ
  c_pos : 0 < c
  thin_cost : c * ((C:ℝ)+1) ≤ δ/2
  α_pos : 0 < α
  γ_pos : 0 < γ
  β_pos : 0 < β
  θ_pos : 0 < θ
  η_pos : 0 < η
  a_pos : 0 < a
  κ_pos : 0 < κ
  L_pos : 0 < L
  B_pos : 0 < B
  budget : rootCost C B K L α γ β θ η ≤ (δ/2)/2
  θ_lt_β : θ < β
  β_lt_one : β < 1
  startSize : a ≤ Real.sqrt ((β-θ)*γ/(K*L))
  growth : 24*θ + 12*K*a^2 ≤ a*c
  κ_eq : κ = α*γ/4

/-- First choose the bin cutoff; its entire thinning bill is at most `δ/2`. -/
theorem exists_cutoff (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c * ((C:ℝ)+1) ≤ δ/2 := by
  have hp : 0 < (C:ℝ)+1 := by positivity
  exact ⟨(δ/2)/(C+1), by positivity, (div_mul_cancel₀ _ hp.ne').le⟩

/-- Works for *any* previously fixed positive cutoff with the stated bill.
Allocate `d = δ/16` to each of the four terms of `rootCost`. Once `L,B,β`
are fixed take `γ = h a²`, `θ = ac/64`, `α = η = a²`. The last cost term
is exactly `a M/c` for a positive constant `M` independent of `a`. -/
theorem constants_of_cutoff (C : ℕ) {K δ c : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hc : 0 < c) (hthin : c * ((C:ℝ)+1) ≤ δ/2) : Nonempty (Constants C K δ c) := by
  let d := δ/16
  have hd : 0 < d := by dsimp [d]; positivity
  let L := 100*((C:ℝ)+2)/d
  have hL : 0 < L := by dsimp [L]; positivity
  have costL : 100*((C:ℝ)+2)/L ≤ d := (div_le_iff₀ hL).mpr <| by
    dsimp [L]; rw [mul_comm d, div_mul_cancel₀ _ hd.ne']
  obtain ⟨B, hB⟩ := exists_nat_gt (16/d)
  have hB' : 0 < (B:ℝ) := lt_trans (by positivity) hB
  have costB : 16/(B:ℝ) ≤ d := (div_le_iff₀ hB').mpr <| by
    simpa only [mul_comm d] using ((div_lt_iff₀ hd).mp hB).le
  let β := min (d/4) (1/2:ℝ)
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  have costβ : 4*β ≤ d := by linarith only [min_le_left (d/4) (1/2:ℝ)]
  let h := 2*K*L/β
  have hh : 0 < h := by dsimp [h]; positivity
  let M := 1600*(1+4*(L^2/2+K*h*L))
  have hM : 0 < M := by dsimp [M]; positivity
  let a := min (d*c/M) (min (32*β/c) (c/(24*K)))
  have ha : 0 < a := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have a₁ : a*M ≤ d*c := (le_div_iff₀ hM).mp (min_le_left ..)
  have a₂ : a*c ≤ 32*β := (le_div_iff₀ hc).mp ((min_le_right ..).trans (min_le_left ..))
  have a₃ : a*(24*K) ≤ c := (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  let γ := h*a^2
  let θ := a*c/64
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have halfβ : β/2 ≤ β-θ := by dsimp [θ]; linarith only [a₂]
  have costθ : 25*(a^2 + 4*(a^2*L^2/2 + K*γ*L))/θ ≤ d := calc
    _ = a*M/c := by dsimp [M,γ,θ]; field_simp; ring
    _ ≤ d := (div_le_iff₀ hc).mpr a₁
  refine ⟨⟨a^2,γ,β,θ,a^2,a,a^2*γ/4,L,B,hK,hδ,hc,hthin,by positivity,hγ,hβ,hθ,
    by positivity,ha,by positivity,hL,by exact_mod_cast hB',?_,by linarith only [hβ,halfβ],
    (min_le_right ..).trans_lt (by norm_num : (1/2:ℝ)<1),?_,?_,rfl⟩⟩
  · unfold rootCost
    linarith only [costL,costB,costβ,costθ,show d = δ/16 from rfl]
  · apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (mul_pos hK hL)).mpr
    calc a^2*(K*L) = (β/2)*γ := by dsimp [γ,h]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right halfβ hγ.le
  · dsimp [θ]; nlinarith only [mul_le_mul_of_nonneg_left a₃ ha.le, (mul_pos ha hc).le]

/-- Convenience form of the ordered pair of choices. -/
theorem exists_constants (C : ℕ) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c * ((C:ℝ)+1) ≤ δ/2 ∧ Nonempty (Constants C K δ c) := by
  obtain ⟨c,hc,ht⟩ := exists_cutoff C hδ
  exact ⟨c,hc,ht,constants_of_cutoff C hK hδ hc ht⟩


universe uι uE

variable {ι : Type uι} {E : Type uE} {V : Type*} {C : ℕ} {K δ c : ℝ}

/-- Delete marks, but do not change locations, supports, paths or the global site set. -/
def restrictChart {n : ℕ} (D : Chart E V n C K) (H : Finset E) (hH : H ⊆ D.H) :
    Chart E V n C K where
  H := H
  sites := D.sites
  loc := D.loc
  supp := D.supp
  path := D.path
  bounded e he := D.bounded e (hH he)
  inj := D.inj.mono (coe_subset.mpr hH)
  card_sites := D.card_sites
  lip := D.lip
  genuine e he := D.genuine e (hH he)
  cap := D.cap.mono hH Subset.rfl

/-- The inclusive coordinate square, not an assumption on the size of the ambient type. -/
lemma chart_card_le {n : ℕ} (D : Chart E V n C K) : D.H.card ≤ (n+1)^2 := by
  let I := range (n+1)
  have bound : D.H.card ≤ (I ×ˢ I).card := by
    apply card_le_card_of_injOn D.loc _ D.inj
    intro e he
    obtain ⟨hx,hy⟩ := D.bounded e he
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx),mem_range.mpr (Nat.lt_succ_of_le hy)⟩
  simpa only [card_product,I,card_range,pow_two] using bound

/-- Output of thinning before any bottom or top scale is chosen. Bounds on
thinning and on the exception are pointwise; density and each **fixed** bin
window are eventual. `time` is the original odometer, not one re-chosen after
restriction. -/
structure PrepFamily (u : Ultrafilter ι) {N : ι → ℕ} (D : (i : ι) → Chart E V (N i) C K)
    (time : ι → V → E → ℕ) (p : Constants C K δ c) where
  H : ι → Finset E
  ex : ι → Finset E
  j0 : ℕ
  hN : Tendsto N u atTop
  sub : ∀ i, H i ⊆ (D i).H
  loss : ∀ i, (((D i).H \ H i).card : ℝ) ≤ c * ((C:ℝ)+1) * (N i:ℝ)^2
  ex_sub : ∀ i, ex i ⊆ H i
  ex_small : ∀ i, ((ex i).card : ℝ) ≤ p.η * (N i:ℝ)^2
  density : ∀ᶠ i in u, δ/2 * (N i:ℝ)^2 ≤ ((H i).card : ℝ)
  realizes : ∀ i, ∀ e ∈ H i, ∀ v ∈ (D i).supp e, (D i).path v (time i v e) = (D i).loc e
  time_le : ∀ i, ∀ e ∈ H i, ∀ v ∈ (D i).supp e, time i v e ≤ C * N i
  flags : ∀ J, ∀ᶠ i in u, DominatedBins.badMarks (GrowClean.slots (D i).supp (time i))
    (H i) c j0 J ⊆ ex i

/-- Obtain one thinned family and one exception per index, simultaneously for
all standard windows. No inhabitance assumption on the original mark type. -/
theorem exists_prepFamily (u : Ultrafilter ι) {N : ι → ℕ} (hN : Tendsto N u atTop)
    (D : (i : ι) → Chart E V (N i) C K) (time : ι → V → E → ℕ) (p : Constants C K δ c)
    (density : ∀ᶠ i in u, δ*(N i:ℝ)^2 ≤ ((D i).H.card : ℝ))
    (realizes : ∀ i, ∀ e ∈ (D i).H, ∀ v ∈ (D i).supp e, (D i).path v (time i v e) = (D i).loc e)
    (time_le : ∀ i, ∀ e ∈ (D i).H, ∀ v ∈ (D i).supp e, time i v e ≤ C*N i) :
    Nonempty (PrepFamily u D time p) := by
  let slots i := GrowClean.slots (D i).supp (time i)
  have bound i : ∀ e ∈ (D i).H, ∀ b ∈ slots i e, b.1 ∈ (D i).sites ∧ b.2 ≤ C*N i := by
    intro e he b hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact ⟨((D i).genuine e he v hv).1,time_le i e he v hv⟩
  obtain ⟨H,ex,j0,hh,hflag⟩ := DominatedBins.exists_thinning_with_exception u N hN
    (fun i => (D i).H) (fun i => (D i).sites) slots p.c_pos.le p.η_pos (fun i => (D i).card_sites) bound
  refine ⟨⟨H,ex,j0,hN,fun i => (hh i).1,fun i => (hh i).2.1,fun i => (hh i).2.2.1,
    fun i => (hh i).2.2.2,?_,fun i e he => realizes i e ((hh i).1 he),
    fun i e he => time_le i e ((hh i).1 he),hflag⟩⟩
  filter_upwards [density] with i hi
  have hl := (hh i).2.1.trans (mul_le_mul_of_nonneg_right p.thin_cost (sq_nonneg (N i : ℝ)))
  rw [cast_card_sdiff (hh i).1] at hl
  linarith only [hi,hl]

/-- The finite-fiber uniform version of `StableRoot.exists_stable_root` (Coord #763).
This explicit interface also permits using the extraction proof independently
of how that compactness result is provided. -/
abbrev StableRootStatement.{u,v} : Prop :=
  ∀ {I : Type u} {X : I → Type v} (u : Ultrafilter I) [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (H : (i : I) → ℕ → Set (X i)),
    (∃ p : ℝ, 0 < p ∧ ∀ r, ∀ᶠ i in u, p ≤ ((H i r).ncard : ℝ) / Nat.card (X i)) →
    ∃ t : Set ℕ, t.Infinite ∧ ∃ w : Ultrafilter (Sigma X),
      w.map Sigma.fst = u ∧ ∀ r ∈ t, {x | x.2 ∈ H x.1 r} ∈ w

namespace PrepFamily

variable {u : Ultrafilter ι} {N : ι → ℕ} {D : (i : ι) → Chart E V (N i) C K}
    {time : ι → V → E → ℕ} {p : Constants C K δ c} (F : PrepFamily u D time p)

/-- The actual restricted chart; its non-mark fields are definitionally the original ones. -/
abbrev chart (i : ι) : Chart E V (N i) C K := restrictChart (D i) (F.H i) (F.sub i)

/-- Finite-root preparation before passing to the projecting ultrafilter. The
partition here is common to the whole large set `G` at that finite index. -/
theorem eventually_many (s J : ℕ) (hsJ : s ≤ J) :
    ∀ᶠ i in u, ∃ (P : Grid → Finset (Finset V)) (G : Finset E),
      (F.chart i).Decomposition (p.B*2^J) p.L p.α p.γ P ∧ G ⊆ F.H i ∧
      (δ/2)/2*(N i:ℝ)^2 ≤ (G.card : ℝ) ∧ ∀ x ∈ G,
        RootGood (F.chart i) (F.ex i) (2^s) (2^J) (p.B*2^J) p.L p.α p.γ p.β p.θ P x := by
  filter_upwards [F.density,F.hN.eventually_ge_atTop (p.B*2^J)] with i hd hN'
  exact exists_many (F.chart i) (F.ex i) (Nat.two_pow_pos s) (Nat.pow_le_pow_right (by decide) hsJ)
    p.B_pos rfl hN' p.L_pos p.α_pos.le p.γ_pos.le p.K_pos.le p.β_pos.le p.θ_pos (F.ex_small i) hd p.budget

/-- A good event on the finite type of *actual retained marks*. -/
def event (s J : ℕ) (i : ι) : Set ↥(F.H i) := {x | ∃ P : Grid → Finset (Finset V),
  RootGood (F.chart i) (F.ex i) (2^s) (2^J) (p.B*2^J) p.L p.α p.γ p.β p.θ P x.val}

/-- Normalized finite density for each fixed top scale, with a positive lower
bound independent of BOTH standard exponents. No global inhabitation of `H i`
is needed for this assertion. -/
theorem eventually_fraction (s J : ℕ) (hsJ : s ≤ J) : ∀ᶠ i in u,
    δ/16 ≤ ((F.event s J i).ncard : ℝ) / Nat.card ↥(F.H i) := by
  filter_upwards [F.eventually_many s J hsJ,F.hN.eventually_ge_atTop 1] with i hi hn
  obtain ⟨P,G,_,hGH,hm,hg⟩ := hi
  let f (x : ↥G) : ↥(F.event s J i) := ⟨⟨x.val,hGH x.property⟩,P,hg x.val x.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : ↥(F.event s J i) => x.val.val) h)
  have lower : G.card ≤ (F.event s J i).ncard := calc
    G.card = Nat.card ↥G := by simp [Nat.card_eq_fintype_card]
    _ ≤ Nat.card ↥(F.event s J i) := Nat.card_le_card_of_injective f inj
    _ = _ := rfl
  have cardH : Nat.card ↥(F.H i) = (F.H i).card := by simp [Nat.card_eq_fintype_card]
  have hn' : 0 < (N i:ℝ) := by exact_mod_cast hn
  have hd := p.δ_pos
  have hGpos : (0:ℝ) < G.card := lt_of_lt_of_le (by positivity) hm
  have hHpos : (0:ℝ) < (F.H i).card := hGpos.trans_le (Nat.cast_le.mpr (card_le_card hGH))
  have upper : (F.H i).card ≤ 4*(N i)^2 := calc
    _ ≤ (N i+1)^2 := chart_card_le (F.chart i)
    _ ≤ (2*N i)^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring
  rw [cardH]
  apply (le_div_iff₀ hHpos).mpr
  have hbill := mul_le_mul_of_nonneg_left (show ((F.H i).card:ℝ) ≤ 4*(N i:ℝ)^2 by exact_mod_cast upper)
    (show 0 ≤ δ/16 by positivity)
  linarith only [hbill,hm,(Nat.cast_le (α := ℝ)).mpr lower]

/-- The root carries a membership proof at *every* lifted index, not just almost everywhere. -/
abbrev Index := (i : ι) × ↥(F.H i)

abbrev chartAt (z : F.Index) : Chart E V (N z.1) C K := F.chart z.1
abbrev mark (z : F.Index) : E := z.2.val
abbrev timeAt (z : F.Index) : V → E → ℕ := time z.1
abbrev exAt (z : F.Index) : Finset E := F.ex z.1

lemma mark_mem (z : F.Index) : F.mark z ∈ (F.chartAt z).H := z.2.property

/-- A single rooted ultrafilter for the chosen bottom scale and unboundedly
many *standard* top scales. There is no countable intersection in `w`. -/
structure Lift (s : ℕ) where
  w : Ultrafilter F.Index
  map_fst : w.map Sigma.fst = u
  start_le : F.j0 ≤ s
  tops : Set ℕ
  infinite : tops.Infinite
  bottom_le : ∀ J ∈ tops, s ≤ J
  good : ∀ J ∈ tops, ∀ᶠ z in w, ∃ P : Grid → Finset (Finset V),
    RootGood (F.chartAt z) (F.exAt z) (2^s) (2^J) (p.B*2^J) p.L p.α p.γ p.β p.θ P (F.mark z)

/-- For every arbitrarily late choice of `s` *after* thinning. First restrict
`u` to the large set of nonempty mark fibers. Apply stable selection there to
`J = s+r`, then map back to the sigma type of actual retained marks over the
original index type. In particular no choice of a default mark or change to
any off-filter chart is required. -/
theorem exists_lift_of_stableRoot (stable : StableRootStatement.{uι,uE})
    (s : ℕ) (hs : F.j0 ≤ s) : Nonempty (F.Lift s) := by
  let A : Set ι := {i | (F.H i).Nonempty}
  let π : A → ι := Subtype.val
  have hA : A ∈ u := by
    filter_upwards [F.density,F.hN.eventually_ge_atTop 1] with i hd hn
    have hd' := p.δ_pos
    have hn' : 0 < (N i:ℝ) := by exact_mod_cast hn
    have hpos : (0:ℝ) < (F.H i).card := lt_of_lt_of_le (by positivity) hd
    exact card_pos.mp (by exact_mod_cast hpos)
  have hrange : Set.range π ∈ u := by rwa [show Set.range π = A from Subtype.range_coe]
  let v := u.comap (m := π) Subtype.val_injective hrange
  have hπ : Tendsto π v u := tendsto_comap
  have hπmap : v.map π = u := Ultrafilter.eq_of_le hπ
  let X (i : A) := ↥(F.H i.val)
  let inst (i : A) : Nonempty (X i) := Finset.Nonempty.to_subtype i.property
  let events (i : A) (r : ℕ) := F.event s (s+r) i.val
  obtain ⟨t,ht,w,hw,hgood⟩ := stable (X := X) v events ⟨δ/16, div_pos p.δ_pos (by norm_num),
    fun r => hπ.eventually (F.eventually_fraction s (s+r) (Nat.le_add_right ..))⟩
  let liftIndex : Sigma X → F.Index := fun z => ⟨π z.1,z.2⟩
  refine ⟨⟨w.map liftIndex,?_,hs,(fun r => s+r) '' t,ht.image (add_right_injective s).injOn,?_,?_⟩⟩
  · calc (w.map liftIndex).map Sigma.fst = (w.map Sigma.fst).map π := by rw [Ultrafilter.map_map,Ultrafilter.map_map]; rfl
         _ = u := by rw [hw,hπmap]
  · rintro _ ⟨r,_,rfl⟩; exact Nat.le_add_right ..
  · rintro _ ⟨r,hr,rfl⟩; exact hgood r hr

/-- Unconditional common-root extraction at a bottom exponent chosen after `F.j0`. -/
theorem exists_lift (s : ℕ) (hs : F.j0 ≤ s) : Nonempty (F.Lift s) :=
  F.exists_lift_of_stableRoot (by
    intro I X v _ _ H hd
    exact StableRoot.exists_stable_root v H hd) s hs

namespace Lift

variable {F} {s : ℕ} (T : F.Lift s)

/-- Pull arbitrary eventual original-index statements (e.g. arity or coordinate laws)
onto the rooted index. -/
theorem tendsto_fst : Tendsto (fun z : F.Index => z.1) T.w (u : Filter ι) :=
  (congrArg Ultrafilter.toFilter T.map_fst).le

theorem tendsto_size : Tendsto (fun z : F.Index => N z.1) T.w atTop := F.hN.comp T.tendsto_fst

theorem cofinal (m : ℕ) : ∃ J ∈ T.tops, m ≤ J := by
  obtain ⟨J,hJ,hm⟩ := T.infinite.exists_gt m
  exact ⟨J,hJ,hm.le⟩

/-- The original stopping exponent can be passed as `lo` to `GrowClean.capture`. -/
theorem flags (J : ℕ) : ∀ᶠ z in T.w, DominatedBins.badMarks
    (GrowClean.slots (F.chartAt z).supp (F.timeAt z)) (F.chartAt z).H c F.j0 J ⊆ F.exAt z :=
  T.tendsto_fst.eventually (F.flags J)

/-- Optional form with the window starting exactly at the caller's bottom exponent. -/
theorem flags_from_bottom (J : ℕ) : ∀ᶠ z in T.w, DominatedBins.badMarks
    (GrowClean.slots (F.chartAt z).supp (F.timeAt z)) (F.chartAt z).H c s J ⊆ F.exAt z := by
  filter_upwards [T.flags J] with z hz
  intro e he
  obtain ⟨he,j,hj,b,hb,bad⟩ := mem_filter.mp he
  exact hz (mem_filter.mpr ⟨he,j,Icc_subset_Icc T.start_le le_rfl hj,b,hb,bad⟩)

/-- If representatives indexed by the new filter are more convenient, choose a
partition function for each *fixed* good standard `J`. -/
theorem partition (J : ℕ) (hJ : J ∈ T.tops) : ∃ P : F.Index → Grid → Finset (Finset V),
    ∀ᶠ z in T.w, RootGood (F.chartAt z) (F.exAt z) (2^s) (2^J) (p.B*2^J)
      p.L p.α p.γ p.β p.θ (P z) (F.mark z) := Filter.skolem.mp (T.good J hJ)

end Lift
end PrepFamily

/-- The complete countersequence-to-root bridge. This form displays the order of
choices: cutoff, numerical record, thinning with its stopping level, *then*
each requested bottom scale. Top scales belong to the output `Lift`. -/
theorem from_charts (u : Ultrafilter ι) {N : ι → ℕ} (hN : Tendsto N u atTop)
    (D : (i : ι) → Chart E V (N i) C K) (time : ι → V → E → ℕ) (hK : 0 < K) (hδ : 0 < δ)
    (density : ∀ᶠ i in u, δ*(N i:ℝ)^2 ≤ ((D i).H.card : ℝ))
    (realizes : ∀ i, ∀ e ∈ (D i).H, ∀ v ∈ (D i).supp e, (D i).path v (time i v e) = (D i).loc e)
    (time_le : ∀ i, ∀ e ∈ (D i).H, ∀ v ∈ (D i).supp e, time i v e ≤ C*N i) :
    ∃ c : ℝ, 0 < c ∧ c * ((C:ℝ)+1) ≤ δ/2 ∧
      ∃ (p : Constants C K δ c) (F : PrepFamily u D time p), ∀ s, F.j0 ≤ s → Nonempty (F.Lift s) := by
  obtain ⟨c,hc,ht,⟨p⟩⟩ := exists_constants C hK hδ
  obtain ⟨F⟩ := exists_prepFamily u hN D time p density realizes time_le
  exact ⟨c,hc,ht,p,F,F.exists_lift⟩

end Erdos104.ChooseRoot
