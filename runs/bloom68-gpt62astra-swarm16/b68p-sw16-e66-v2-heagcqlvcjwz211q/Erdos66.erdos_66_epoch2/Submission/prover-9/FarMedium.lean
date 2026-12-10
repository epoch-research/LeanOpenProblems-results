import Submission.FarActivation
import Submission.FarBudget
import Submission.FarMarginal
import Submission.FarSupport

/-! # The single graph of possible medium-far pairs

This graph has raw-context endpoints. Its activation cost is bounded by partitioning the
deterministic candidates into dyadic / era pieces, then taking the union of the context-pair
images. All estimates use the same immutable fields as the actual sampled set. -/

noncomputable section
namespace Erdos66.FarMedium
open Finset Filter Window Schedule FarScales FarSupport FarActivation
variable {C : ℝ}

structure Aligned (W : World) (G : Geometry C) : Prop where
  prime (j : ℕ) : W.p j = G.p j
  lo (i : ℕ) : W.lo i = G.lo i
  hi (i : ℕ) : W.hi i = G.hi i

namespace Aligned
variable {W : World} {G : Geometry C} (h : Aligned W G)
include h
lemma period (j : ℕ) : W.P j = Schedule.period G.p j := by
  simp only [period_eq_prod, Schedule.period,h.prime]
lemma ctx_era {x : ℕ} (hx : 0 < x) : (W.ctx x).era = G.site x := by
  apply W.radix.era_eq_of_mem W.layout.big
  · change W.P _ ≤ x; rw [h.period]; exact G.site_spec hx
  · change x < W.P _; rw [h.period]; exact G.site_lt_next _
lemma low (i : ℕ) : W.L i = Schedule.period G.p (G.lo i) := by
  change W.P (W.lo i) = _; rw [h.period,h.lo]
lemma upper (i : ℕ) : W.U i = Schedule.period G.p (G.hi i) := by
  change W.P (W.hi i) = _; rw [h.period,h.hi]
lemma slots (i : ℕ) : W.activeSlots i = Ico (G.lo i) (G.hi i) := by rw [World.activeSlots,h.lo,h.hi]
end Aligned

variable (W : World) (G : Geometry C)

/-- First operands of the outcome-independent graph. -/
noncomputable def inputs (N n : ℕ) : Finset ℕ :=
  (candidates W n).filter fun x ↦ tiny G N ≤ x ∧ (x:ℝ) ≤ cap G N

@[simp] lemma mem_inputs {N n x : ℕ} : x ∈ inputs W G N n ↔
    x ∈ candidates W n ∧ tiny G N ≤ x ∧ (x:ℝ) ≤ cap G N := mem_filter

def pair (n x : ℕ) : Raw × Raw := (W.ctx x,W.ctx (n-x))
noncomputable def edges (N n : ℕ) : Finset (Raw × Raw) := (inputs W G N n).image (pair W n)

abbrev Id := ℕ × ℕ × ℕ
def classify (n x : ℕ) : Id := ((W.ctx x).era, (W.ctx (n-x)).era, x.log2)
def keys (n : ℕ) (I : Finset ℕ) := I.image (classify W n)
def piece (n : ℕ) (I : Finset ℕ) (t : Id) := I.filter fun x ↦ classify W n x = t

lemma mem_piece {n : ℕ} {I : Finset ℕ} {i k d x : ℕ} (hx : x ∈ piece W n I (i,k,d)) :
    x ∈ I ∧ (W.ctx x).era=i ∧ (W.ctx (n-x)).era=k ∧ x.log2=d := by
  simpa [piece,classify,and_assoc] using hx

/-- The context-pair image is covered by all the occupied pieces. -/
lemma cover (n : ℕ) (I : Finset ℕ) : I.image (pair W n) ⊆
    (keys W n I).biUnion (fun t ↦ (piece W n I t).image (pair W n)) := by
  rintro e he; obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)⟩

def embed (i : ℕ) : (ℕ×ℕ) ↪ Raw :=
  ⟨fun z ↦ ⟨i,z.1,z.2⟩, fun _ _ h ↦ Prod.ext (congrArg Raw.low h) (congrArg Raw.top h)⟩

lemma ctx_fixed {x i : ℕ} (hx : (W.ctx x).era = i) :
    W.ctx x = embed i (x%W.L i,x/W.U i) := by subst i; rfl

def cuts (i k : ℕ) (hl : W.lo i ≤ W.lo k) (hh : W.hi i ≤ W.hi k) : FarWindow.Cuts :=
  ⟨W.lo i,W.hi i,W.lo k,W.hi k,by simp [World.hi],by simp [World.hi],hl,hh⟩

@[simp] lemma per_W (a : ℕ) : FarWindow.per W.radix.base a = W.P a := (period_eq_prod W a).symm
@[simp] lemma dig_W (x a : ℕ) : FarWindow.dig W.radix.base x a = W.digit x a :=
  (digit_eq_div_prod_mod W x a).symm

private lemma pair_fixed {n x i k : ℕ} (hx : (W.ctx x).era=i) (hy : (W.ctx (n-x)).era=k) :
    pair W n x = ((embed i) (x%W.L i,x/W.U i),(embed k) ((n-x)%W.L k,(n-x)/W.U k)) :=
  Prod.ext (ctx_fixed W hx) (ctx_fixed W hy)

private lemma pair_fixed' {n x i k : ℕ} (hx : (W.ctx x).era=i) (hy : (W.ctx (n-x)).era=k) :
    pair W n x = ((embed i) (x%FarWindow.per W.radix.base (W.lo i),x/FarWindow.per W.radix.base (W.hi i)),
      (embed k) ((n-x)%FarWindow.per W.radix.base (W.lo k),(n-x)/FarWindow.per W.radix.base (W.hi k))) := by
  rw [per_W W,per_W W,per_W W,per_W W]; exact pair_fixed W hx hy

lemma piece_map (n : ℕ) (I : Finset ℕ) (i k d : ℕ) (hl : W.lo i ≤ W.lo k) (hh : W.hi i ≤ W.hi k) :
    ((piece W n I (i,k,d)).image (pair W n)) = (FarWindow.edgeSet W.radix.base
       (cuts W i k hl hh) n (piece W n I (i,k,d))).map ((embed i).prodMap (embed k)) := by
  ext e
  simp only [FarWindow.edgeSet,Finset.mem_map,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have a := mem_piece W hx
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    exact (pair_fixed' W a.2.1 a.2.2.1).symm
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have a := mem_piece W hx
    exact ⟨x,hx,pair_fixed' W a.2.1 a.2.2.1⟩

private lemma binBounds {x d : ℕ} (hx : 0<x) (hd : x.log2=d) : x < 2^(d+1) ∧ 2^(d+1) ≤ 2*x := by
  subst d
  exact ⟨Nat.lt_log2_self,by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ (Nat.log2_self_le hx.ne')⟩

private lemma upper_le_point {x i : ℕ} (hx : 0<x) (hi : (W.ctx x).era=i) : W.U i ≤ x := by
  subst i; exact (W.radix.period_mono (W.ends_le _)).trans (W.radix.left_era W.layout.big hx)

structure Marginal (b : ℕ → ℝ) (q : Raw → ℝ) : Prop where
  profile (x : ℕ) : b x * Real.sqrt x ≤ 1
  nonneg (v : Raw) : 0 ≤ q v
  rate (v : Raw) : W.layout.valid v → q v ≤
      NearBox.rawMass b (Fintype.card (W.Palette v)) (W.L v.era) (W.U v.era) v.top

abbrev K (j : ℕ) : ℝ := (W.D j).K
abbrev T (j : ℕ) : ℝ := (W.D j).t
lemma K_one (j : ℕ) : 1 ≤ K W j := by exact_mod_cast (W.D j).hK
lemma T_one (j : ℕ) : 1 ≤ T W j := by exact_mod_cast (W.D j).ht

def spend (N i : ℕ) := 4 * (∏ r ∈ W.activeSlots i, K W r)^2 * Real.log (2*N : ℕ)
lemma spend_nonneg {N : ℕ} (hN : 0<N) (i : ℕ) : 0 ≤ spend W N i := by
  unfold spend; exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega)))

theorem spend_eq (A : Aligned W G) (N i : ℕ) : spend W N i =
    4 * (FarBudget.windowProd G (K W) i)^2 * Real.log (2*N : ℕ) := by rw [spend,FarBudget.windowProd,A.slots]

private lemma ctx_fixed' {x i : ℕ} (hx : (W.ctx x).era = i) :
    W.ctx x = embed i (x%FarWindow.per W.radix.base (W.lo i),x/FarWindow.per W.radix.base (W.hi i)) := by
  rw [per_W W,per_W W]; exact ctx_fixed W hx

/-- Numerical overhead certificate for two entire active windows. -/
def Budget (N : ℕ) := ∀ i k, J G N / 2 ≤ G.lo i → i ≤ J G N → J G N / 2 ≤ G.lo k → k ≤ J G N →
    512 * (FarBudget.F G (T W) i)^2 * (FarBudget.F G (T W) k)^2 *
      ((spend W N i+1)*(spend W N k+1)) ≤ Real.exp (Z G N)

lemma eventually_budget (A : Aligned W G) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    (hslot : FarBudget.SlotBudget G (K W) (T W)) : ∀ᶠ N in atTop, Budget W G N := by
  filter_upwards [FarBudget.eventually_budget G hB (K_one W) (T_one W) hslot] with N h
  unfold Budget; simpa only [spend_eq W G A] using h

set_option maxHeartbeats 800000 in
private theorem piece_small (A : Aligned W G) {b q} (hm : Marginal W b q) {err rare : ℕ→ℝ}
    {N n : ℕ} (hN : 0<N) (hNn : N ≤ n) (hnN : n ≤ 2*N) (hc : Certificate G N) (hb : Budget W G N)
    (hg : ∀r, J G N / 2 ≤ r → (W.D r).Good (err r) (rare r))
    {i k d : ℕ} (ht : (i,k,d) ∈ keys W n (inputs W G N n)) :
    Small ((piece W n (inputs W G N n) (i,k,d)).image (pair W n)) q q (Real.exp (-2*Z G N)) := by
  obtain ⟨s,hs,hId⟩ := mem_image.mp ht
  let I := inputs W G N n
  let P := piece W n I (i,k,d)
  have hsP : s∈P := mem_filter.mpr ⟨hs,hId⟩
  have ds := mem_piece W hsP
  obtain ⟨hsc,hst,hse⟩ := (mem_inputs W G).mp hs
  have ms := hc.medium hNn hnN hst hse
  have isite : G.site s = i := (A.ctx_era ms.pos).symm.trans ds.2.1
  have ksite : G.site (n-s) = k := (A.ctx_era (ms.pos.trans_le ms.le_sub)).symm.trans ds.2.2.1
  have hli := ms.left.ancient; rw [isite] at hli
  have hlk := ms.right.ancient; rw [ksite] at hlk
  have hiJ := ms.left.site_le; rw [isite] at hiJ
  have hkJ := ms.right.site_le; rw [ksite] at hkJ
  have hcuts : W.lo i ≤ W.lo k ∧ W.hi i ≤ W.hi k := by simpa only [A.lo,A.hi,isite,ksite] using ms.cuts
  let u := cuts W i k hcuts.1 hcuts.2
  let X := 2^(d+1)
  have Xp : 0<X := by dsimp only [X]; positivity
  have hLim : s < X ∧ X ≤ 2*s := binBounds ms.pos ds.2.2.2
  have hUx : FarWindow.per W.radix.base u.A ≤ X := by
    change FarWindow.per W.radix.base (W.hi i) ≤ X
    rw [per_W W]; exact (upper_le_point W ms.pos ds.2.1).trans hLim.1.le
  let D := fun r ↦ allRaw (W.D r)
  let B := fun r ↦ slotC (W.D r) (err r) (rare r)
  have hB : ∀r, 1 ≤ B r ∧ Digit.RootBound (D r) (B r) := fun r ↦ slotC_spec ..
  have hP : ∀ x ∈ P, x < X ∧ x ≤ n ∧ (∀r, u.a ≤ r → r < u.lowEnd → FarWindow.dig W.radix.base x r∈D r) ∧
      (∀r, u.highStart ≤ r → r < u.D → FarWindow.dig W.radix.base (n-x) r∈D r) := by
    intro x hx
    obtain ⟨hxI,hxi,hxk,hxd⟩ := mem_piece W hx
    obtain ⟨hxc,_,_⟩ := (mem_inputs W G).mp hxI
    have hdigit := candidate_digits hxc
    have hy := mem_candidates.mp hxc
    refine ⟨(binBounds hy.1 hxd).1,hy.2.1.le,?_,?_⟩
    · intro r hr hr'; rw [dig_W W]; apply hdigit.1
      change r ∈ Ico (W.lo _) (W.hi _); rw [hxi]; exact mem_Ico.mpr ⟨hr,hr'.trans_le (min_le_left ..)⟩
    · intro r hr hr'; rw [dig_W W]; apply hdigit.2
      change r ∈ Ico (W.lo _) (W.hi _); rw [hxk]; exact mem_Ico.mpr ⟨(le_max_right ..).trans hr,hr'⟩
  have H := FarWindow.costs W.radix.base u W.radix.pos D (fun r ↦ allRaw_lt _) B hB n X hUx P hP
  let E := FarWindow.edgeSet W.radix.base u n P
  let L := FarWindow.overhead B u.a u.lowEnd
  let R := FarWindow.overhead B u.highStart u.D
  have h1 : 1≤L := FarWindow.overhead_one _ (fun r _ _ ↦ (hB r).1)
  have h2 : 1≤R := FarWindow.overhead_one _ (fun r _ _ ↦ (hB r).1)
  have hO (a b' : ℕ) (ha : J G N/2 ≤ a) : FarWindow.overhead B a b' = FarWindow.overhead (fun r ↦ 6*T W r) a b' :=
    prod_slotC_of_good (Ico a b') (fun r hr ↦ hg r (ha.trans (mem_Ico.mp hr).1))
  have hLs : L ≤ FarBudget.F G (T W) i := by
    dsimp only [L,FarWindow.Cuts.lowEnd,u,cuts]
    rw [hO _ _ (by simpa only [A.lo] using hli.le),A.lo,A.lo,A.hi]
    exact (FarBudget.seam_overheads_le G (T_one W) i k).1
  have hRs : R ≤ FarBudget.F G (T W) k := by
    dsimp only [R,FarWindow.Cuts.highStart,u,cuts]
    rw [hO _ _ ((show J G N / 2 ≤ W.lo k by simpa only [A.lo] using hlk.le).trans (le_max_right ..)), A.lo,A.hi,A.hi]
    exact (FarBudget.seam_overheads_le G (T_one W) i k).2
  have hbudget : 512*L^2*R^2*((spend W N i+1)*(spend W N k+1)) ≤ Real.exp (2*Z G N) := by
    have Hs := hb i k hli.le hiJ hlk.le hkJ
    calc
      _ ≤ 512*(FarBudget.F G (T W) i)^2*(FarBudget.F G (T W) k)^2 * ((spend W N i+1)*(spend W N k+1)) := by
        have hl0 := spend_nonneg W hN i; have hr0 := spend_nonneg W hN k
        gcongr
      _ ≤ _ := Hs.trans (Real.exp_le_exp.mpr (by linarith [hc.pos]))
  have hscale : max (X:ℝ) (FarWindow.per W.radix.base u.D) ≤ (N:ℝ) * Real.exp (-3*(2*Z G N)) := by
    change max (X:ℝ) (FarWindow.per W.radix.base (W.hi k)) ≤ _
    rw [per_W W]; change max (X:ℝ) (W.U k) ≤ _
    rw [A.upper,←ksite,show -3*(2*Z G N) = -6*Z G N by ring]
    exact (max_le_max_right _ (by exact_mod_cast hLim.2)).trans ms.scale
  have hprefix : Real.exp (3*(2*Z G N)) ≤ FarWindow.per W.radix.base u.a := by
    change Real.exp _ ≤ FarWindow.per W.radix.base (W.lo i); rw [per_W W]
    change Real.exp _ ≤ W.L i
    rw [A.low,←isite,show 3*(2*Z G N) = 6*Z G N by ring]; exact ms.left.low_period
  have hpa : ∀ e ∈ E, (q (embed i e.1))^2*(X:ℝ) ≤ spend W N i * FarWindow.width W.radix.base u.a u.A := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hxI,hxi,_hxk,hxd⟩ := mem_piece W hx
    have hxc := (mem_inputs W G).mp hxI
    have hxo := mem_candidates.mp hxc.1
    have hh := FarMarginal.cost W q b hm.profile hm.nonneg hm.rate hxo.1 (hxo.2.1.le.trans hnN) (binBounds hxo.1 hxd).2
    rw [hxi] at hh
    exact (by simpa only [X,u,cuts,spend,K,ctx_fixed' W hxi] using hh)
  have hqa : ∀ e ∈ E, (q (embed k e.2))^2*(N:ℝ) ≤ spend W N k * FarWindow.width W.radix.base u.d u.D := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hxI,_hxi,hxk,_hxd⟩ := mem_piece W hx
    have hxc := (mem_inputs W G).mp hxI
    have m := hc.medium hNn hnN hxc.2.1 hxc.2.2
    have hh := FarMarginal.cost W q b hm.profile hm.nonneg hm.rate (m.pos.trans_le m.le_sub) m.sub_le m.le_twice_sub
    rw [hxk] at hh
    exact (by simpa only [u,cuts,spend,K,ctx_fixed' W hxk] using hh)
  rw [piece_map W n I i k d hcuts.1 hcuts.2]
  apply Small.map _ _ (Real.exp_pos _).le
  rw [show -2*Z G N = -(2*Z G N) by ring]
  exact small_of_exp E (q ∘ embed i) (q ∘ embed k) (fun v ↦ hm.nonneg _) (fun v ↦ hm.nonneg _)
    (by exact_mod_cast Xp) (by exact_mod_cast hN) h1 h2 (Nat.cast_nonneg _) H.1 H.2.1 H.2.2
    (spend_nonneg W hN i) (spend_nonneg W hN k) (by linarith [hc.pos]) hpa hqa hbudget hscale hprefix

lemma keys_cost (A : Aligned W G) {N n : ℕ} (hN : 0<N) (hn : n ≤ 2*N) (hS : Slab G N) :
    (#(keys W n (inputs W G N n)) : ℝ) ≤ Real.exp (Z G N) := by
  let j := J G N
  let d := (2*N).log2
  let radius := 4 + 4*S N
  have hJ : (j:ℝ) ≤ Real.log (2*N : ℕ) :=
    (G.le_L j).trans (Real.log_le_log (by exact_mod_cast Schedule.period_pos (fun k ↦ (G.prime k).two_le) j)
      (by exact_mod_cast G.site_spec (show 1 ≤ 2*N by omega)))
  have hL : Real.log (2*N : ℕ) = S N + Real.log 2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat, Real.log_mul (by norm_num) (by exact_mod_cast hN.ne')]; ring
  have hS0 : 0 ≤ S N := Real.log_nonneg (by exact_mod_cast hN)
  have hRj : (j+1 : ℕ) ≤ radius := by
    push_cast; dsimp only [radius]; rw [hL] at hJ; linarith [Real.log_two_lt_d9]
  have hD : 2^d ≤ 2*N := Nat.log2_self_le (by omega)
  have hdlog : (d:ℝ)*Real.log 2 ≤ Real.log (2*N : ℕ) := by
    have ht := Real.log_le_log (by positivity :0 < ((2:ℝ)^d)) (by exact_mod_cast hD : (2:ℝ)^d ≤ (2*N : ℕ))
    simpa only [Real.log_pow] using ht
  have hRd : (d+1:ℕ) ≤ radius := by
    push_cast; dsimp only [radius]; rw [hL] at hdlog
    linarith [mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α:=ℝ) d),Real.log_two_lt_d9]
  have hkey : keys W n (inputs W G N n) ⊆ range (j+1) ×ˢ (range (j+1) ×ˢ range (d+1)) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hh := mem_candidates.mp ((mem_inputs W G).mp hx).1
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩
    · change (W.ctx x).era < _; rw [A.ctx_era hh.1]; exact Nat.lt_succ_of_le (G.site_mono (hh.2.1.le.trans hn))
    · change (W.ctx (n-x)).era < _; rw [A.ctx_era (Nat.sub_pos_of_lt hh.2.1)]
      exact Nat.lt_succ_of_le (G.site_mono ((Nat.sub_le ..).trans hn))
    · change x.log2 < _; apply Nat.lt_succ_of_le
      exact (Nat.le_log2 (by omega : 2*N ≠ 0)).mpr ((Nat.log2_self_le hh.1.ne').trans (hh.2.1.le.trans hn))
  have hk := card_le_card hkey
  simp only [card_product,card_range] at hk
  have hr : 0 < radius := by dsimp [radius]; linarith
  calc
    _ ≤ (j+1:ℝ)*((j+1:ℝ)*(d+1:ℝ)) := by exact_mod_cast hk
    _ ≤ radius*(radius*radius) := by push_cast at hRj hRd ⊢; gcongr
    _ = Real.exp (3*Real.log radius) := by rw [show (3:ℝ)=(3:ℕ) by norm_num, Real.exp_nat_mul,Real.exp_log hr]; ring
    _ ≤ _ := Real.exp_le_exp.mpr hS.grouping

/-- Genuine disjointness of the left and right pools, *including across different edges*. -/
theorem separated (A : Aligned W G) {N n : ℕ} (hNn : N ≤ n) (hnN : n ≤ 2*N) (hc : Certificate G N)
    {e e' : Raw × Raw} (he : e ∈ edges W G N n) (he' : e' ∈ edges W G N n) : e.1.era < e'.2.era := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he'
  have hx' := (mem_inputs W G).mp hx
  have hy' := (mem_inputs W G).mp hy
  have m := hc.medium hNn hnN hy'.2.1 hy'.2.2
  change (W.ctx x).era < (W.ctx (n-y)).era
  rw [A.ctx_era (mem_candidates.mp hx'.1).1, A.ctx_era (m.pos.trans_le m.le_sub)]
  exact m.right.cross x hx'.2.2

theorem edges_card_le (N n : ℕ) : #(edges W G N n) ≤ n+1 := by
  calc #(edges W G N n) ≤ #(inputs W G N n) := card_image_le
    _ ≤ #(range (n+1)) := card_le_card (fun x hx ↦ mem_range.mpr <| (mem_candidates.mp ((mem_inputs W G).mp hx).1).2.1.trans n.lt_succ_self)
    _ = _ := card_range _

/-- Shared-slot hypotheses only need to be checked far above the origin, even if an early
field failed the local design. The cutoff is uniform throughout the slab. -/
theorem endpoints (A : Aligned W G) {N n : ℕ} (hNn : N ≤ n) (hnN : n ≤ 2*N) (hc : Certificate G N)
    {e : Raw × Raw} (he : e ∈ edges W G N n) :
    J G N/2 < W.lo e.1.era ∧ e.1.era ≤ J G N ∧ J G N/2 < W.lo e.2.era ∧ e.2.era ≤ J G N := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  have h := (mem_inputs W G).mp hx
  have m := hc.medium hNn hnN h.2.1 h.2.2
  simpa only [pair,A.lo,A.ctx_era m.pos,A.ctx_era (m.pos.trans_le m.le_sub)] using
    And.intro m.left.ancient (And.intro m.left.site_le (And.intro m.right.ancient m.right.site_le))

/-- Deterministic graph properties used by the matching-or-star upper tail. -/
structure Summary (N n : ℕ) (q : Raw → ℝ) : Prop where
  small : Small (edges W G N n) q q (Real.exp (-Z G N))
  separate : ∀e∈edges W G N n, ∀e'∈edges W G N n, e.1.era < e'.2.era
  ends : ∀e∈edges W G N n, J G N/2 < W.lo e.1.era ∧ e.1.era ≤ J G N ∧ J G N/2 < W.lo e.2.era ∧ e.2.era ≤ J G N

theorem eventually_summary (A : Aligned W G) (hC : 0 ≤ C) (hB : ∀ᶠ j in atTop, G.growthBudget j ≤ j)
    {err rare b : ℕ → ℝ} {q : Raw → ℝ} (hg : ∀ᶠ r in atTop, (W.D r).Good (err r) (rare r))
    (hslot : FarBudget.SlotBudget G (K W) (T W)) (hm : Marginal W b q) :
    ∀ᶠ N in atTop, ∀n, N ≤ n → n ≤ 2*N → Summary W G N n q := by
  obtain ⟨r0,h0⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_budget W G A hB hslot,eventually_medium G hC hB,eventually_ge_atTop 1,
    (tendsto_J G).eventually_ge_atTop (2*r0)] with N hbud hc hN hJ
  intro n hNn hnN
  refine ⟨?_,fun e he e' he' ↦ separated W G A hNn hnN hc he he',fun e he ↦ endpoints W G A hNn hnN hc he⟩
  exact small_cover (keys W n (inputs W G N n)) (fun t ↦ (piece W n (inputs W G N n) t).image (pair W n))
    hm.nonneg hm.nonneg (keys_cost W G A hN hnN hc.toSlab)
    (fun ⟨i,k,d⟩ ht ↦ piece_small W G A hm hN hNn hnN hc hbud (fun r hr ↦ h0 r (by omega)) ht)
    (cover W n _)

end Erdos66.FarMedium
