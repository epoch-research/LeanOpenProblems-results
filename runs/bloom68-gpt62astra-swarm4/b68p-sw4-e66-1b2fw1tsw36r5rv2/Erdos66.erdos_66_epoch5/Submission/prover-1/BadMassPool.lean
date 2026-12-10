import Submission.BadMassCover

/-! # Pooling the irregular, nonloop part of the ordered near antidiagonal -/
noncomputable section
namespace Erdos66.Assembly.Design
open Finset Filter Topology NearMean Schedule
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

open Classical in
/-- The bad support pool. We discard equal *keys*, not merely equal integers;
all remaining ordered natural pairs, including parallel edges, are retained. -/
def rareEdges (n : ℕ) : Finset (ℕ × ℕ) := (nearEdges W.lay n).filter fun z ↦
  ¬ W.lay.Good (W.lay.stage z.1) (W.lay.stage z.2) n z ∧ W.lay.key z.1 ≠ W.lay.key z.2

lemma mem_rareEdges {n : ℕ} {z : ℕ × ℕ} : z ∈ W.rareEdges n ↔ z ∈ nearEdges W.lay n ∧
    ¬ W.lay.Good (W.lay.stage z.1) (W.lay.stage z.2) n z ∧ W.lay.key z.1 ≠ W.lay.key z.2 := by
  classical exact mem_filter

def rareMass (n : ℕ) := ∑ z ∈ W.rareEdges n, W.edgeWeight z

lemma rareMass_nonneg (n : ℕ) : 0 ≤ W.rareMass n := sum_nonneg (fun z _ ↦ W.edgeWeight_nonneg z)

def rareFiber (s t n : ℕ) := (W.rareEdges n).filter fun z ↦ (W.lay.stage z.1,W.lay.stage z.2) = (s,t)

/-- Identify the stage fiber entirely in the local geometry. In particular the
bound on `edges \\ goodEdges` applies before any orientation/loop thinning. -/
lemma mem_rareFiber {s t n : ℕ} {z : ℕ × ℕ} : z ∈ W.rareFiber s t n ↔
    Adj s t ∧ z ∈ W.lay.edges s t n \ W.lay.goodEdges s t n ∧ W.lay.key z.1 ≠ W.lay.key z.2 := by
  classical
  constructor
  · intro hz
    obtain ⟨he,hs,ht⟩ := (mem_filter.mp hz).imp_right Prod.mk.inj
    obtain ⟨h,hb,hk⟩ := W.mem_rareEdges.mp he
    obtain ⟨hn,hd,hl,hr⟩ := mem_nearEdges.mp h
    subst s; subst t
    exact ⟨hd,mem_sdiff.mpr ⟨W.lay.mem_edges.mpr ⟨hn,rfl,rfl,hl,hr⟩,fun g ↦ hb (W.lay.mem_goodEdges.mp g).2⟩,hk⟩
  · rintro ⟨hd,hm,hk⟩; obtain ⟨he,hb⟩ := mem_sdiff.mp hm
    obtain ⟨hn,hs,ht,hl,hr⟩ := W.lay.mem_edges.mp he; subst s; subst t
    exact mem_filter.mpr ⟨W.mem_rareEdges.mpr ⟨mem_nearEdges.mpr ⟨hn,hd,hl,hr⟩,
      fun h ↦ hb (W.lay.mem_goodEdges.mpr ⟨he,h⟩),hk⟩,rfl⟩

lemma rareFiber_subset (s t n : ℕ) : W.rareFiber s t n ⊆ W.lay.edges s t n \ W.lay.goodEdges s t n :=
  fun _ h ↦ (W.mem_rareFiber.mp h).2.1

/-- Exact disjoint sum over the occupied ordered stage pairs. -/
theorem rareMass_eq_sum (n : ℕ) : W.rareMass n =
    ∑ p ∈ nearPairs W.lay n, ∑ z ∈ W.rareFiber p.1 p.2 n, W.edgeWeight z := by
  classical
  symm; apply sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ ↦ (W.lay.stage z.1,W.lay.stage z.2))
  intro z hz; obtain ⟨hn,hd,_,_⟩ := mem_nearEdges.mp (W.mem_rareEdges.mp hz).1
  apply mem_nearPairs.mpr; refine ⟨hd,z.1,mem_slice.mpr ⟨by omega,rfl,?_⟩⟩
  rw [show n-z.1 = z.2 by omega]

/-- Pure normalized-count interface on actual targets: there are at most nine
occupied ordered near pairs, each with at most `m(occ(n))` common factors.
No payment assumptions, count model for irregular edges, or limit for `ε`.
The cutoff is independent of `ε` and the cyclic estimates. -/
theorem rareMass_le_of_cyclic : ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε →
    (∀ p ∈ nearPairs W.lay n, ∀ f ∈ W.commonFactors p.1 p.2,
      densityInv W.S p.1 p.2 * W.cyclicBadFirst p.1 p.2 n f / W.S.B (max p.1 p.2) ≤ ε ∧
      densityInv W.S p.2 p.1 * W.cyclicBadFirst p.2 p.1 n f / W.S.B (max p.1 p.2) ≤ ε) →
    W.rareMass n ≤ 144*(W.S.W.m (W.S.occ 32 n):ℝ)*ε*Real.log n := by
  filter_upwards [eventually_on_pairs W.aligned (by decide) W.sum_bad_le_of_cyclic,
    eventually_near_window W.aligned (by decide),eventually_card_nearPairs W.aligned (by decide)]
    with n h hs hnum ε hε hcy
  let j := W.S.occ 32 n; let m := W.S.W.m j; have hlog := Real.log_natCast_nonneg n
  rw [W.rareMass_eq_sum]
  calc _ ≤ ∑ _ ∈ nearPairs W.lay n, 16*(m:ℝ)*ε*Real.log n := by
         apply sum_le_sum; intro p hp
         apply (h p hp p.1 p.2 n rfl (mem_nearPairs.mp hp).1 ε hε (hcy p hp) _ (W.rareFiber_subset ..)).trans
         have hm : (W.commonFactors p.1 p.2).card ≤ m := (W.card_commonFactors_le ..).trans (W.S.W.length_mono (hs p hp).2)
         gcongr
       _ = ((nearPairs W.lay n).card:ℝ)*(16*(m:ℝ)*ε*Real.log n) := by rw [sum_const,nsmul_eq_mul]
       _ ≤ 9*(16*(m:ℝ)*ε*Real.log n) := by gcongr; exact_mod_cast hnum
       _ = _ := by dsimp only [j,m]; ring

end Erdos66.Assembly.Design
