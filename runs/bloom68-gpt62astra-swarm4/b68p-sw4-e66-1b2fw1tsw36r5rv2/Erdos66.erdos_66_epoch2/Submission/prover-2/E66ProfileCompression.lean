import Submission.E66ProfileNear
import Submission.E66ProfileLimits

/-! Literal certificate profile bound from the finite target decks. The only
entropy input in `compressed` is numerical; no chart/host equivalence is a
hypothesis. Era menus use actual represented sites even in a one-era dyad. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace E66ProfilePhysical
open E66Layout E66Cohort E66Time E66Certificate Finset Filter
open scoped Classical Topology
variable {req : Requests} (F : Factory req) (z : Policy)

def eras (P : SitePlan) (k : ℕ) := (Ico (nearStart k) (2^(k+1))).image P.era
def pairs (P : SitePlan) (k : ℕ) := eras P k ×ˢ eras P k

theorem pairs_card : ∀ᶠ k : ℕ in atTop, (pairs (F.physical z) k).card≤4 := by
  let P := F.physical z
  filter_upwards [F.near_dyads z] with k hk
  have h : eras P k ⊆ {P.era (nearStart k),P.era (nearStart k)+1} := by
    intro e he; obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    simpa only [mem_insert,mem_singleton] using (hk u (mem_Ico.mp hu).1 (mem_Ico.mp hu).2).1
  have H : (eras P k).card ≤ 2 := (card_le_card h).trans (card_le_two)
  exact (card_product ..).le.trans (Nat.mul_le_mul H H)

abbrev display (P : SitePlan) (τ : Shift) (bad : Predicate.Test) (k n : ℕ) :=
  (good P τ bad k n).image ((P.host τ).edge n)

/-- Set union in the true site order. Each member is witnessed by actual
integer endpoints, not merely by an unordered abstract-graph record. -/
theorem display_eq_union (P : SitePlan) (τ : Shift) (bad : Predicate.Test) {n k : ℕ} (hn : n∈band k) :
    display P τ bad k n=(pairs P k).biUnion (fun st => slice P τ bad k n st.1 st.2) := by
  ext v; constructor
  · rintro hv; obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,_⟩ := mem_filter.mp ha
    obtain ⟨hN,hpool⟩ := mem_inter.mp hp
    have hlo := (mem_Ico.mp hN).1
    have lord := (mem_filter.mp hpool).2.1
    have hhi := (mem_Ico.mp hn).2
    have hv (x : ℕ) (h₁ : nearStart k≤x) (h₂ : x<2^(k+1)) : P.era x∈eras P k := mem_image_of_mem _ (mem_Ico.mpr ⟨h₁,h₂⟩)
    refine mem_biUnion.mpr ⟨(P.era a,P.era (n-a)),mem_product.mpr ⟨hv a hlo (by omega),hv (n-a) (by omega) (by omega)⟩,?_⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,rfl,rfl⟩)
  · intro hv; obtain ⟨_,_,hx⟩ := mem_biUnion.mp hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_filter.mp ha).1

/-- Decoder by a canonical representative *of the finite deck*. Selection of
the representative uses neither the realized shifts nor any good-edge sets.
The physical splice theorem proves the result is independent of the choice. -/
def decode (τ : Shift) (bad : Predicate.Test) (k s t : ℕ) (w : (chart F z s t).Code F (2^(k+1))) : Finset (ℕ×ℕ) :=
  if h : ∃ n∈band k, (chart F z s t).encode F z bad (2^(k+1)) n=w then
    slice (F.physical z) τ bad k h.choose s t else ∅

theorem decode_encode (τ : Shift) (bad : Predicate.Test) {k n : ℕ} (hk : Ready F z k) (hn : n∈band k) (s t : ℕ) :
    decode F z τ bad k s t ((chart F z s t).encode F z bad (2^(k+1)) n)=slice (F.physical z) τ bad k n s t := by
  have H := show ∃ m∈band k, (chart F z s t).encode F z bad (2^(k+1)) m=(chart F z s t).encode F z bad (2^(k+1)) n from ⟨n,hn,rfl⟩
  rw [decode,dif_pos H]; exact slice_eq F z bad hk H.choose_spec.1 hn H.choose_spec.2

/-- The literal main set after removing exactly the pre-gate `outside`,
intersecting with the fixed pool, and taking the actual `Host.edge` image. -/
theorem literal_decode (τ : Shift) (bad : Predicate.Test) {k n : ℕ} (hk : Ready F z k) (hn : n∈band k) :
    let P := F.physical z
    (((near P n k \ outside P bad k n) ∩ (P.host τ).pool n).image ((P.host τ).edge n)) =
    (pairs P k).biUnion (fun st => decode F z τ bad k st.1 st.2 ((chart F z st.1 st.2).encode F z bad (2^(k+1)) n)) := by
  dsimp only; rw [←good_eq_sdiff]; exact (display_eq_union _ _ _ hn).trans (biUnion_congr rfl (fun st _ => (decode_encode F z τ bad hk hn st.1 st.2).symm))

/-- Explicit natural budget, a product over at most four pairs of actual
snapshot labels in all sufficiently large dyads. -/
def budget (k : ℕ) := ∏ st ∈ pairs (F.physical z) k, (chart F z st.1 st.2).cost F (2^(k+1))

theorem slice_card (τ : Shift) (bad : Predicate.Test) {k : ℕ} (hk : Ready F z k) (s t : ℕ) :
    ((band k).image (fun n => slice (F.physical z) τ bad k n s t)).card ≤ (chart F z s t).cost F (2^(k+1)) := by
  calc
    _ ≤ (univ.image (decode F z τ bad k s t)).card := card_le_card (image_subset_iff.mpr (fun n hn =>
      mem_image.mpr ⟨_,mem_univ _,decode_encode F z τ bad hk hn s t⟩))
    _ ≤ _ := card_image_le.trans_eq (card_univ .. |>.trans ((chart F z s t).card_code ..))

theorem band_card (τ : Shift) (bad : Predicate.Test) {k : ℕ} (hk : Ready F z k) :
    ((band k).image (fun n => display (F.physical z) τ bad k n)).card ≤ budget F z k := by
  let P := F.physical z
  let D := pairs P k
  let out (i : D) (n : ℕ) := slice P τ bad k n i.val.1 i.val.2
  have eq (n : ℕ) (hn : n∈band k) : display P τ bad k n=univ.biUnion (fun i : D => out i n) := by
    rw [display_eq_union _ _ _ hn]; ext x; simp [D,out]
  rw [show (band k).image (fun n => display P τ bad k n) = _ from image_congr eq]
  calc
    _ ≤ ∏ i : D, ((band k).image (out i)).card := E66ProfileCode.card_combine (band k) out (fun v => univ.biUnion v)
    _ ≤ ∏ i : D, (chart F z i.val.1 i.val.2).cost F (2^(k+1)) := prod_le_prod' (fun i _ => slice_card F z τ bad hk i.val.1 i.val.2)
    _ = _ := prod_coe_sort D (fun i => (chart F z i.1 i.2).cost F (2^(k+1)))

/-- No scalar or combinatorial assumption on the factory, candidate sets,
active/extra policies, or random realization. This is the advertised concrete
finite inequality on the physical `EachSide`/`Guarded`/`collisionAt` test. -/
theorem physical_bound : ∀ᶠ k : ℕ in atTop, ∀ τ : Shift, let P := F.physical z
    ((band k).image (fun n => (((near P n k ∩ (P.host τ).pool n).filter (Predicate.smooth P (Predicate.collision P) n)).image ((P.host τ).edge n)))).card ≤ budget F z k := by
  filter_upwards [ready_eventually F z] with k hk τ; exact band_card F z τ _ hk

theorem band_log {k n : ℕ} (hn : n∈band k) : n.log2=k := by
  have h := mem_Ico.mp hn
  have hp : n≠0 := (lt_of_lt_of_le (pow_pos (by decide : 0<2) _) h.1).ne'
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hp).mpr h.2)) ((Nat.le_log2 hp).mpr h.1)

/-- For an existing `Parts`, only identify its *input sites* (allowing any
finite fallback). No chart decoder / equality of profiles / small-image
assumption is made about those sites. -/
theorem compressed (τ : Shift) (B : Parts ((F.physical z).host τ))
    (parts : ∀ᶠ n : ℕ in atTop, let P := F.physical z
      B.good n=(near P n n.log2 \ outside P (Predicate.collision P) n.log2 n) ∩ (P.host τ).pool n)
    (fit : ∀ δ > (0:ℝ), ∀ᶠ k : ℕ in atTop, (budget F z k : ℝ) ≤ Real.exp (δ*k)) :
    ∀ δ > (0:ℝ), ∀ᶠ k : ℕ in atTop, ((profiles ((F.physical z).host τ) B k).card : ℝ) ≤ Real.exp (δ*k) := by
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp parts
  filter_upwards [eventually_ge_atTop N,ready_eventually F z,fit δ hδ] with k hk hr hf
  have h (n : ℕ) (hn : n∈band k) := hN n (hk.trans ((Nat.le_of_lt (Nat.lt_two_pow_self)).trans (mem_Ico.mp hn).1))
  apply le_trans _ hf; exact_mod_cast (show (profiles _ B k).card ≤ _ from by
    unfold profiles; rw [image_congr (g:=fun n => display (F.physical z) τ (Predicate.collision _) k n) (fun n hn => by
      change (B.good n).image _ = (good _ _ _ _ _).image _; rw [h n hn,band_log hn,good_eq_sdiff])]
    exact band_card F z τ _ hr)

end E66ProfilePhysical
