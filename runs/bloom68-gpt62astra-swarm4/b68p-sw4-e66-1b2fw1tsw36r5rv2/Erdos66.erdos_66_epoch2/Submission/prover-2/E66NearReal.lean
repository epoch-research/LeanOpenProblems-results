import Submission.E66NearMatch
import Submission.E66NearDegree
import Submission.E66RowReceiver
import Submission.E66Policy

/-!
# Realization of the near matching, degree and tiny defect

Use the literal moving-layout policy of `E66Policy`: one-step activation halos and a
fully observed upper slab. The snapshot and calendar are those of the unconditional
cohort factory. The statements here are uniform over monitor choices and macro prices;
for the expectation use feasible prices at the relevant sites.
-/
noncomputable section
namespace E66NearReal
open E66Layout E66Cohort E66NearKey E66NearMeta E66NearRow E66Time E66Certificate
open E66RowTags Filter Finset MeasureTheory
open scoped E66NearRow

/-- Incidence monitors, slab widths and prices are external choices of the joint policy.
Initialization with a new chance does not touch ANY of the frames or geometric readouts. -/
def policy {q : Requests} (F : Factory q) (mon : ℕ → Finset Link) (span : ℕ → ℕ)
    (chance : ℕ → ℕ → unitInterval) : Policy :=
  ⟨E66Policy.active F.schedule.layout mon,E66Policy.extra F.schedule.layout mon span,chance⟩

variable (F : Factory {}) (mon : ℕ → Finset Link) (span : ℕ → ℕ) (chance : ℕ → ℕ → unitInterval)
local notation "z" => policy F mon span chance
local notation "P" => F.physical z

/-- An unobserved end of a protected link cannot have a hidden shift or missing partner
test, in either transition direction. Concrete binary membership in `extra` suffices. -/
theorem persistence {s t : ℕ} (hs : s ≤ t+1) (ht : t ≤ s+1) {e : Link} (he : e∈protect P s) :
    e∈((P).layout s).links \ (P).active s ∧ e∈((P).layout t).links \ (P).active t := by
  obtain ⟨hm,hn⟩ := mem_protect.mp he
  rcases E66Policy.near_fields F.schedule.layout mon span hs ht hm with hraw|h
  · exact (hn ⟨coveredBy_of_mem hraw.1,coveredBy_of_mem hraw.2⟩).elim
  · exact ⟨mem_sdiff.mpr ⟨hm,h.1⟩,mem_sdiff.mpr h.2⟩

/-- Full f118 frames and f115 coverage on **each actual pair** of represented sites
in the dyadic menu. The bottom slot lies in the left layout, even if it is finer. -/
theorem near_frames : ∀ᶠ k : ℕ in atTop, ∀ x y, inBand k x → inBand k y →
    E66NativeInput.Covered P ((P).era x) ((P).era y) ∧ Frame P ((P).era x) ((P).era y) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (F.sized_sites z)
  filter_upwards [nearStart_tendsto.eventually_ge_atTop N,F.near_tag_guards z,F.near_dyads z]
    with k hk hg hm x y hx hy
  let s := (P).era x; let t := (P).era y
  have l := (hm x hx.1 hx.2).1
  have r := (hm y hy.1 hy.2).1
  have hs : s ≤ t+1 := by dsimp only [s,t]; omega
  have ht : t ≤ s+1 := by dsimp only [s,t]; omega
  have reg := F.schedule.layout_regular s
  have half : 0 < (F.schedule.layout s).half :=
    (Nat.two_pow_pos _).trans_le (F.schedule.layout_half_bounds _).1
  obtain ⟨u,⟨hu,hbit⟩,_⟩ := reg.xpos.2 0 (by omega) half
  obtain ⟨e,he,hxs⟩ := mem_image.mp hu
  have divh := (hg x hx.1 hx.2 y hy.1 hy.2 e he).1
  have divR := (hN x (hk.trans hx.1) e he).2.2.1
  have bottom : Bottom P s u ((P).tagMod t) :=
    ⟨mem_union_left _ hu, Nat.eq_zero_of_le_zero hbit.1, hxs ▸ divh,hxs ▸ divh.trans divR⟩
  refine ⟨E66Policy.covered mon span (F.physical z) hs ht,
      reg, ⟨_,bottom⟩, fun _ h ↦ (persistence F mon span chance hs ht h).1,
      fun _ h ↦ (persistence F mon span chance hs ht h).2,?_⟩
  exact fun e _ i _ j _ ↦ ⟨F.den_ne e.bits (row e) i,F.den_ne e.bits (row e) j,F.sum_ne e.bits (row e) i (row e) j⟩

abbrev D₀ (k : ℕ) := 4*32^(dim F k)

theorem D₀_pos (k : ℕ) : 0 < D₀ F k := by dsimp only [D₀]; positivity

/-- For any late target and **any** original subclip above the near threshold, the
hidden-shift pool intersected with the deterministic main mask is already a matching.
No address-disjointness restriction is necessary for the matching (only for means). -/
theorem near_matching : ∀ᶠ k : ℕ in atTop, ∀ n, n<2^(k+1) → ∀ (S : Finset ℕ),
    (∀ a∈S, nearStart k ≤ a) → ∀ τ : Shift,
    ((mainClip P n S ∩ ((P).host τ).pool n : Finset ℕ) : Set ℕ).PairwiseDisjoint (((P).host τ).support n) := by
  filter_upwards [near_frames F mon span chance,F.near_dyads z] with k frames menu n hn S hs τ
  apply match_mainClip F.time_geometry rfl F.period_eq _ _ (fun _ ↦ Nat.two_pow_pos _) hs hn
  · intro x hx hxx; have hh := (menu x hx hxx).1
    change (F.time.era x = F.time.era (nearStart k) ∨ F.time.era x = F.time.era (nearStart k)+1) at hh
    omega
  · exact fun x y xl xh yl yh ↦ (frames x y ⟨xl,xh⟩ ⟨yl,yh⟩).2

/-- Strong degree bound (for the full pool, not only defect edges), using only the
**represented** era menu. In particular a future layout that never occurs need not be
charged for its degree. This applies to any subfamily, with no color-distinctness test. -/
theorem near_degree : ∀ᶠ k : ℕ in atTop, ∀ n, n<2^(k+1) → ∀ (S : Finset ℕ),
    (∀ a∈S, nearStart k ≤ a) → ∀ τ : Shift, ∀ A⊆ S ∩ ((P).host τ).pool n, ∀ a,
    overlap ((P).host τ) n A a ≤ D₀ F k := by
  classical
  filter_upwards [near_frames F mon span chance,F.near_dyads z,near_rates F z] with k frames hm num n hn S hS τ A hA a
  let R := (Ico (nearStart k) (2^(k+1))).image (P).era
  have H : R ⊆ ({(P).era (nearStart k),(P).era (nearStart k)+1}:Finset ℕ) := by
    intro i hi; obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨l,r⟩ := mem_Ico.mp hx
    simpa only [mem_insert, mem_singleton] using (hm x l r).1
  have hR : R.card ≤ 2 := (card_le_card H).trans (by simp)
  have endpoints {a} (ha : a∈A) : inBand k a ∧ inBand k (n-a) := by
    obtain ⟨hS',hpool⟩ := mem_inter.mp (hA ha)
    have h := hS a hS'; obtain ⟨hr,ho,_⟩ := mem_filter.mp hpool; have := mem_range.mp hr
    dsimp [inBand]; omega
  have G : DegreeGeometry P n A R (dim F k) := {
    menu := fun a ha ↦ ⟨mem_image_of_mem _ (mem_Ico.mpr (endpoints ha).1),mem_image_of_mem _ (mem_Ico.mpr (endpoints ha).2)⟩
    frames := fun a ha ↦ ⟨(frames a (n-a) (endpoints ha).1 (endpoints ha).2).2,(frames (n-a) a (endpoints ha).2 (endpoints ha).1).2⟩
    positive := fun _ _ ↦ Nat.two_pow_pos _
    width := by
      intro t ht; obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact (card_protect_le_links ..).trans (num x x (mem_Ico.mp hx) (mem_Ico.mp hx)).countL }
  exact (overlap_le (hA.trans inter_subset_right) G a).trans (Nat.mul_le_mul_right _ (by omega))

/-- The square of the stage's universal row bill is paid by the round. In particular
the near degree divided by any quadratic dyadic precision is small, with no hypothesis
on an eventual upper bound for `Factory.actual` or for the AP constants. -/
private theorem degree_le_charge (J : E66Cohort.Clock) (ω : E66DynamicSigns.RowTape)
    (st : Menu {} J ω) (s : ℕ) : 4*32^(2^(J (s+4))) ≤ nativeCharge {} J ω st s := by
  let d := 2^(J (s+4))
  let U := (range (s+5)).sup fun u ↦ (setting {} J u).h * (1+(st u).gap.C*(setting {} J u).H)
  change 4 * 32^d ≤ 2^(s+4) * (4*d+1)^2 * (2*U+2)^(26*d+1)
  apply Nat.mul_le_mul
  · have hl : 2^(2:ℕ) ≤ 2^(s+4) := Nat.pow_le_pow_right (by decide) (by omega)
    exact hl.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  · calc
      _ = 2^(5*d) := by rw [pow_mul]; rfl
      _ ≤ 2^(26*d+1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem degree_le_log (inner : ℕ → ℕ) (outer : Charge {}) : let G := tuned inner outer
    ∀ᶠ k : ℕ in atTop, D₀ G k ≤ k.log2 := by
  let G := tuned inner outer
  let r := fun k ↦ G.schedule.roundOf (G.time.era (nearStart k))
  have gr : Tendsto r atTop atTop := G.round_sites.comp nearStart_tendsto
  filter_upwards [gr.eventually (tuned_outer inner outer), nearStart_tendsto.eventually
    (G.time_geometry.eventually_scale G.level_le G.shape_poly G.count_poly G.spacing_poly)]
    with k pay scale
  let s := tagStage G k
  have hsr : s ≤ G.tag (r k+4)+4 := (G.tag.mono (Nat.le_add_right (r k) 4)).trans (Nat.le_add_right ..)
  have cost := pay s hsr
  let c := nativeCharge {} G.shape G.tape G.stage s
  let extraCost := outer G.shape G.tape G.stage s
  change (c+extraCost)^2 ≤ r k at cost
  have hdeg : D₀ G k ≤ c := degree_le_charge G.shape G.tape G.stage s
  have hr : 2^(r k) ≤ k := by
    have hh := scale.1
    have h := G.round_eq (G.time.era (nearStart k))
    change 2 * 2^(round G.time.N (G.time.era (nearStart k))) ≤ (2 ^ (k-depth k) : ℕ).log2 at hh
    rw [← h,Nat.log2_two_pow] at hh
    dsimp [r]; omega
  have hr' : r k ≤ k.log2 := (Nat.le_log2 (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hr))).mpr hr
  have hc : c ≤ (c+extraCost)^2 := by nlinarith [Nat.le_add_right c extraCost, Nat.le_self_pow (by decide : 2 ≠ 0) (c+extraCost)]
  exact hdeg.trans (hc.trans (cost.trans hr'))

/-- Actual tiny expectation with the same explicit degree function as `near_degree`.
The two remaining trim conditions are ordinary range/order and address separation;
`ok` is simply the eventual feasibility of the chosen macro-local prices. -/
theorem tiny (inner : ℕ → ℕ) (outer : Charge {}) (K : ℝ) :
    let G := tuned inner outer; let A := G.physical (policy G mon span chance)
    (∀ᶠ a : ℕ in atTop, E66MixedBad.GateOK A a) → ∀ᶠ k : ℕ in atTop, ∀ n, 2^k≤n → n<2^(k+1) →
      ∀ S : Finset ℕ, (∀ a∈S, nearStart k≤a ∧ a<n-a) → (∀ a∈S, A.addr a≠A.addr (n-a)) →
       (∫ τ, (A.host (A.shift τ)).mass n (badClip A n S ∩ (A.host (A.shift τ)).pool n) ∂A.tableLaw)
          ≤ (k:ℝ)*Real.exp (-(K * D₀ G k))/2 := by
  let G := tuned inner outer
  let pol := policy G mon span chance
  let A := G.physical pol
  dsimp only
  intro prices
  obtain ⟨B,hB⟩ := eventually_atTop.mp prices
  filter_upwards [nearStart_tendsto.eventually_ge_atTop B,near_frames G mon span chance,
      tuned_integral inner outer pol (4*K)] with k hlo frames h n hnl hnr S trim sep
  have near {a} (ha : a∈S) : inBand k a ∧ inBand k (n-a) := by
    obtain ⟨h,o⟩ := trim a ha; dsimp only [inBand]; omega
  have H := h n hnl hnr S trim (fun a ha ↦ ⟨(frames a (n-a) (near ha).1 (near ha).2).1,
      (frames a (n-a) (near ha).1 (near ha).2).2,(frames (n-a) a (near ha).2 (near ha).1).2⟩) sep
    (fun a ha ↦ ⟨hB a (hlo.trans (near ha).1.1),hB (n-a) (hlo.trans (near ha).2.1)⟩)
  convert H using 3; dsimp only [D₀]; push_cast; ring_nf
end E66NearReal
