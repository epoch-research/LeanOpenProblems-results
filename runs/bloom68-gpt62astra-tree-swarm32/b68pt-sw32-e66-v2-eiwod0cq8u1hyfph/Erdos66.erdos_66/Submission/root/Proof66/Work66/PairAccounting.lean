import Submission.Proof66.Work66.Pair
import Submission.Proof66.Work66.Base
import Submission.Proof66.Work66.HalfCells
import Submission.Proof66.Work66.CanonicalRep

/-! Exact near/far/center bookkeeping for canonical representations in one realized sample. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Layout.Account
open Finset
variable (L : Layout)

/-- Actual selected pairs in a finite candidate family, as a finset rather than a cardinal. -/
def selected (ω : L.Sample) (i j : ℕ) (T : Finset (ℕ×ℕ)) : Finset (ℕ×ℕ) := by
  classical exact T.filter fun q ↦ ω (i,L.cell i q.1)=some (L.want i q.1) ∧ ω (j,L.cell j q.2)=some (L.want j q.2)

@[simp] theorem mem_selected {ω : L.Sample} {i j a b : ℕ} {T : Finset (ℕ×ℕ)} :
    (a,b) ∈ selected L ω i j T ↔ (a,b)∈T ∧ ω (i,L.cell i a)=some (L.want i a) ∧ ω (j,L.cell j b)=some (L.want j b) := by
  classical simp [selected]

@[simp] theorem card_selected (ω : L.Sample) (i j : ℕ) (T : Finset (ℕ×ℕ)) :
    (selected L ω i j T).card = L.chosen i j T ω := rfl

/-- Distinct-stage non-near candidate pairs. -/
def farPairs (i j n : ℕ) := (L.truePairs i j n).filter (fun q ↦ i < j ∧ q.1 < L.M j)

/-- Canonical, but its equal-stage cell keys are not on the two required sides. -/
def centerPairs (i j n : ℕ) := by
  classical exact (L.truePairs i j n).filter fun q ↦ q.1 < q.2 ∧ i=j ∧ ¬L.sides i j n (L.cell i q.1) (L.cell j q.2)

def lateIDs (n : ℕ) : Finset ℕ := {L.stage n,L.stage n - 1}

def stagePairs (n : ℕ) := ((range (L.stage n + 1)) ×ˢ lateIDs L n).filter fun ij ↦ ij.1 ≤ ij.2

def canonAt (i j n : ℕ) := (L.truePairs i j n).filter (fun q ↦ q.1 < q.2)

def canonAll (ω : L.Sample) (n : ℕ) := by
  classical exact (Finset.HasAntidiagonal.antidiagonal n).filter (fun q : ℕ×ℕ ↦ q.1<q.2 ∧ q.1∈L.realization ω ∧ q.2∈L.realization ω)

@[simp] lemma mem_canonAll {ω : L.Sample} {a b n : ℕ} :
    (a,b) ∈ canonAll L ω n ↔ a+b=n ∧ a<b ∧ a∈L.realization ω ∧ b∈L.realization ω := by
  classical simp [canonAll]

theorem canonAll_card (ω : L.Sample) (n : ℕ) :
    (canonAll L ω n).card = (canonical (L.realization ω) n).card := by
  refine card_bij' (fun q _ ↦ q.1) (fun a _ ↦ (a,n-a)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨a,b⟩ h
    obtain ⟨hn,hab,ha,hb⟩ := (mem_canonAll L).mp h
    have : n-a = b := by omega
    simpa only [mem_canonical,this] using And.intro hab (And.intro ha hb)
  · intro a h
    obtain ⟨h,ha,hb⟩ := mem_canonical.mp h
    exact (mem_canonAll L).mpr ⟨by omega,h,ha,hb⟩
  · rintro ⟨a,b⟩ h
    have hn := ((mem_canonAll L).mp h).1
    dsimp; congr 1; omega

theorem near_lt {i j n a b : ℕ} (h : (a,b)∈L.nearPairs i j n) : a < b := by
  classical
  obtain ⟨hp,_,hs⟩ := mem_filter.mp h
  obtain ⟨_,hi,hj,_⟩ := (L.mem_truePairs).mp hp
  rcases hs with hij | ⟨rfl,hh,hg⟩
  · exact hi.2.trans_le ((L.N_strictMono.monotone hij).trans hj.1)
  · by_contra! hab
    dsimp only at hh hg
    have hb : L.cell i b ≤ L.cell i a := Nat.div_le_div_right hab
    omega

theorem far_lt {i j n a b : ℕ} (h : (a,b)∈farPairs L i j n) : a < b := by
  obtain ⟨hp,hij,_⟩ := mem_filter.mp h
  obtain ⟨_,hi,hj,_⟩ := (L.mem_truePairs).mp hp
  exact hi.2.trans_le ((L.N_strictMono.monotone hij).trans hj.1)

lemma cell_low_sufficient {i a : ℕ} (h : L.InStage i a) : L.M i ≤ a :=
  (L.M_strictMono.monotone (Nat.le_add_right i 4)).trans h.1

/-- Splitting each canonical stage fiber introduces no loss: it consists exactly of the
two counted intervals plus a central equal-stage exception. -/
theorem canonAt_union (i j n : ℕ) (hij : i≤j) :
    canonAt L i j n = (L.nearPairs i j n ∪ farPairs L i j n) ∪ centerPairs L i j n := by
  classical
  ext ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨hp,hab⟩ := mem_filter.mp h
    rcases hij.lt_or_eq with h | rfl
    · by_cases hm : L.M j ≤ a
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hm,Or.inl h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h,Nat.lt_of_not_ge hm⟩))
    · by_cases hs : L.sides i i n (L.cell i a) (L.cell i b)
      · have hm := cell_low_sufficient L ((L.mem_truePairs).mp hp).2.1
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hm,hs⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,hab,rfl,hs⟩)
  · rintro h
    obtain (h | h) | h := mem_union.mp h |>.imp_left mem_union.mp
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,near_lt L h⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,far_lt L h⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem chosen_union (ω : L.Sample) (i j : ℕ) (S T : Finset (ℕ×ℕ)) (hd : Disjoint S T) :
    L.chosen i j (S ∪ T) ω = L.chosen i j S ω + L.chosen i j T ω := by
  classical
  unfold chosen
  rw [filter_union, card_union_of_disjoint]
  exact hd.mono (filter_subset _ _) (filter_subset _ _)

/-- The three counts are disjoint even if a chosen state admits multiple pairs. -/
theorem chosen_canonAt (ω : L.Sample) (i j n : ℕ) (hij : i≤j) :
    L.chosen i j (canonAt L i j n) ω = L.chosen i j (L.nearPairs i j n) ω +
      L.chosen i j (farPairs L i j n) ω + L.chosen i j (centerPairs L i j n) ω := by
  classical
  have h₁ : Disjoint (L.nearPairs i j n) (farPairs L i j n) := by
    apply disjoint_left.mpr
    intro ⟨a,b⟩ hn hf
    exact (Nat.not_lt.mpr (mem_filter.mp hn).2.1) (mem_filter.mp hf).2.2
  have h₂ : Disjoint (L.nearPairs i j n ∪ farPairs L i j n) (centerPairs L i j n) := by
    apply disjoint_left.mpr
    intro ⟨a,b⟩ hn hc
    obtain ⟨_,_,he,hs⟩ := mem_filter.mp hc
    rcases mem_union.mp hn with hn | hf
    · exact hs (mem_filter.mp hn).2.2
    · exact (mem_filter.mp hf).2.1.ne he
  rw [canonAt_union L i j n hij, chosen_union L ω i j _ _ h₂, chosen_union L ω i j _ _ h₁]

/-- The stage fiber of realized canonical terms agrees with the selected canonical candidate fiber. -/
theorem selected_canonAt (ω : L.Sample) (i j n : ℕ) :
    selected L ω i j (canonAt L i j n) = (canonAll L ω n).filter
      (fun q ↦ (L.stage q.1,L.stage q.2)=(i,j)) := by
  classical
  ext ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨hp,hw,hw'⟩ := (mem_selected L).mp h
    obtain ⟨hp,hab⟩ := mem_filter.mp hp
    obtain ⟨hn,hi,hj,he,he'⟩ := L.mem_truePairs.mp hp
    have hs := L.stage_eq_of_inStage hi
    have hs' := L.stage_eq_of_inStage hj
    subst i; subst j
    exact mem_filter.mpr ⟨(mem_canonAll L).mpr ⟨hn,hab,⟨hi,he,hw⟩,⟨hj,he',hw'⟩⟩, rfl⟩
  · intro h
    obtain ⟨hp,hs⟩ := mem_filter.mp h
    obtain ⟨hn,hab,hm,hm'⟩ := (mem_canonAll L).mp hp
    have hs₁ : L.stage a = i := congrArg Prod.fst hs
    have hs₂ : L.stage b = j := congrArg Prod.snd hs
    subst i; subst j
    exact (mem_selected L).mpr ⟨mem_filter.mpr ⟨L.mem_truePairs.mpr ⟨hn,hm.1,hm'.1,hm.2.1,hm'.2.1⟩, hab⟩, hm.2.2, hm'.2.2⟩

/-- Stage order is forced by summand order. -/
theorem stage_le_of_sum {i j a b : ℕ} (hi : L.InStage i a) (hj : L.InStage j b) (hab : a ≤ b) : i ≤ j := by
  by_contra! h
  exact (hi.1.trans hab).not_gt (hj.2.trans_le (L.N_strictMono.monotone h))

theorem all_mem_stagePairs {n a b : ℕ} {ω : L.Sample} (hp : (a,b)∈canonAll L ω n) :
    (L.stage a,L.stage b)∈stagePairs L n := by
  obtain ⟨hn,hab,ha,hb⟩ := (mem_canonAll L).mp hp
  have hij := stage_le_of_sum L ha.1 hb.1 hab.le
  have hl := Geometry.late_stage L hn hab.le hb.1
  have H : L.stage b ≤ L.stage n := by
    simp only [mem_insert,mem_singleton] at hl
    omega
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),hl⟩, hij⟩

theorem canonical_by_cells (ω : L.Sample) (n : ℕ) :
    (canonical (L.realization ω) n).card =
      ∑ ij ∈ stagePairs L n, L.chosen ij.1 ij.2 (canonAt L ij.1 ij.2 n) ω := by
  classical
  let g := fun q : ℕ×ℕ ↦ (L.stage q.1, L.stage q.2)
  have hfix : (canonAll L ω n).filter (fun q ↦ g q ∈ stagePairs L n) = canonAll L ω n := by
    apply filter_true_of_mem
    rintro ⟨a,b⟩ hp; exact all_mem_stagePairs L hp
  rw [←canonAll_card]
  calc (canonAll L ω n).card = ((canonAll L ω n).filter fun q ↦ g q ∈ stagePairs L n).card := by rw [hfix]
    _ = ∑ ij ∈ stagePairs L n, ((canonAll L ω n).filter fun q ↦ g q = ij).card := (sum_card_fiberwise_eq_card_filter _ _ g).symm
    _ = _ := by
      apply sum_congr rfl; intro ⟨i,j⟩ _
      rw [←card_selected, selected_canonAt]

/-- The contributions represented in the near and strict-far probability estimates. -/
def nearCount (ω : L.Sample) (n : ℕ) := ∑ ij ∈ stagePairs L n,
  L.chosen ij.1 ij.2 (L.nearPairs ij.1 ij.2 n) ω

def farCount (ω : L.Sample) (n : ℕ) := ∑ ij ∈ stagePairs L n,
  L.chosen ij.1 ij.2 (farPairs L ij.1 ij.2 n) ω

def centerCount (ω : L.Sample) (n : ℕ) := ∑ ij ∈ stagePairs L n,
  L.chosen ij.1 ij.2 (centerPairs L ij.1 ij.2 n) ω

theorem canonical_partition (ω : L.Sample) (n : ℕ) :
    (canonical (L.realization ω) n).card = nearCount L ω n + farCount L ω n + centerCount L ω n := by
  rw [canonical_by_cells]
  unfold nearCount farCount centerCount
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro ⟨i,j⟩ h
  exact chosen_canonAt L ω i j n (mem_filter.mp h).2

/-- Filtering to fixed cells and active states is bounded by `pairKernel` in these cells;
this handles `None`, and uses the sampled states rather than marginal densities. -/
theorem kernel_bound (ω : L.Sample) (i j : ℕ) (T : Finset (ℕ×ℕ)) (h g B : ℕ)
    (hk : ∀ u v, L.pairKernel i j T h g u v ≤ B) :
    ((selected L ω i j T).filter (fun q ↦ L.cell i q.1=h ∧ L.cell j q.2=g)).card ≤ B := by
  classical
  cases hl : ω (i,h) with
  | none =>
    apply le_trans (le_of_eq (card_filter_eq_zero_iff.mpr ?_)) (Nat.zero_le B)
    rintro ⟨a,b⟩ hp ⟨ha,hb⟩
    have := ((mem_selected L).mp hp).2.1
    rw [ha,hl] at this; contradiction
  | some u =>
    cases hr : ω (j,g) with
    | none =>
      apply le_trans (le_of_eq (card_filter_eq_zero_iff.mpr ?_)) (Nat.zero_le B)
      rintro ⟨a,b⟩ hp ⟨ha,hb⟩
      have := ((mem_selected L).mp hp).2.2
      rw [hb,hr] at this; contradiction
    | some v =>
      refine le_trans (card_le_card ?_) (hk u v)
      intro ⟨a,b⟩ hp
      obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
      obtain ⟨hT,hU,hV⟩ := (mem_selected L).mp hp
      rw [ha, hl] at hU
      rw [hb, hr] at hV
      exact mem_filter.mpr ⟨hT,ha,hb,(Option.some.inj hU).symm,(Option.some.inj hV).symm⟩

theorem cell_center_eq (i n : ℕ) : n / L.M i / 2 = L.cell i (n/2) := by
  simp only [cell, Nat.div_div_eq_div_mul, Nat.mul_comm (L.M i) 2]

theorem center_loc {a b i n : ℕ} (hp : (a,b) ∈ centerPairs L i i n) :
    L.cell i a = L.cell i (n/2) ∧ L.cell i b ∈ ({L.cell i (n-L.cell i (n/2)*L.M i),
      L.cell i (n-L.cell i (n/2)*L.M i)-1} : Finset ℕ) := by
  classical
  obtain ⟨ht,hab,_,hs⟩ := mem_filter.mp hp
  have hn := (L.mem_truePairs.mp ht).1
  rcases Geometry.split_at_center L i hn hab.le with h | h
  · exfalso
    exact hs (Or.inr ⟨rfl,by simpa only [cell_center_eq] using h.1,by simpa only [cell_center_eq] using h.2⟩)
  · exact h

theorem center_chosen_le (ω : L.Sample) (i n B : ℕ)
    (hk : ∀ h g u v, L.pairKernel i i (L.truePairs i i n) h g u v ≤ B) :
    L.chosen i i (centerPairs L i i n) ω ≤ 2*B := by
  classical
  let k := L.cell i (n/2)
  let z := L.cell i (n - k*L.M i)
  let S : Finset ℕ := {z,z-1}
  let C := selected L ω i i (centerPairs L i i n)
  let f := fun q : ℕ×ℕ ↦ L.cell i q.2
  have hc {a b : ℕ} (h : (a,b) ∈ C) : L.cell i a=k ∧ f (a,b) ∈ S :=
    center_loc L ((mem_selected L).mp h).1
  have hfix : C.filter (fun q ↦ f q ∈ S) = C :=
    filter_true_of_mem (fun ⟨a,b⟩ h ↦ (hc h).2)
  have hf (g : ℕ) : (C.filter fun q ↦ f q = g).card ≤ B := by
    refine le_trans (card_le_card ?_) (kernel_bound L ω i i (L.truePairs i i n) k g B (hk k g))
    rintro ⟨a,b⟩ h
    obtain ⟨hp,hg⟩ := mem_filter.mp h
    obtain ⟨hcT,hw,hw'⟩ := (mem_selected L).mp hp
    exact mem_filter.mpr ⟨(mem_selected L).mpr ⟨(mem_filter.mp hcT).1,hw,hw'⟩,(hc hp).1,hg⟩
  change C.card ≤ _
  calc C.card = (C.filter (fun q ↦ f q ∈ S)).card := by rw [hfix]
    _ = ∑ g ∈ S, (C.filter fun q ↦ f q = g).card := (sum_card_fiberwise_eq_card_filter _ _ _).symm
    _ ≤ ∑ _ ∈ S, B := sum_le_sum fun g _ ↦ hf g
    _ ≤ 2*B := by
      simp only [sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa [S] using card_insert_le z ({z-1} : Finset ℕ))

theorem mem_late_le {n j : ℕ} (h : j ∈ lateIDs L n) : j ≤ L.stage n := by
  simp only [lateIDs, mem_insert, mem_singleton] at h
  omega

theorem centerCount_eq (ω : L.Sample) (n : ℕ) :
    centerCount L ω n = ∑ j ∈ lateIDs L n, L.chosen j j (centerPairs L j j n) ω := by
  classical
  let D := (stagePairs L n).filter (fun ij ↦ ij.1 = ij.2)
  have hd : D = (lateIDs L n).image (fun i ↦ (i,i)) := by
    ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨h,he⟩ := mem_filter.mp h
      change i = j at he; subst i
      exact mem_image.mpr ⟨j,(mem_product.mp (mem_filter.mp h).1).2,rfl⟩
    · intro h
      obtain ⟨k,hk,he⟩ := mem_image.mp h
      have he₁ : k=i := congrArg Prod.fst he
      have he₂ : k=j := congrArg Prod.snd he
      subst i; subst j
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by have := mem_late_le L hk; omega),hk⟩,le_rfl⟩,rfl⟩
  let f (ij : ℕ×ℕ) := L.chosen ij.1 ij.2 (centerPairs L ij.1 ij.2 n) ω
  have h₁ : centerCount L ω n = ∑ ij ∈ D, f ij := by
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro ij hij hD
    have hne : ij.1 ≠ ij.2 := fun h ↦ hD (mem_filter.mpr ⟨hij,h⟩)
    simp [chosen,centerPairs,hne]
  rw [h₁, hd, sum_image]
  intro a _ b _ h
  exact congrArg Prod.fst h

theorem centerCount_le (ω : L.Sample) (n : ℕ) (B : ℕ → ℕ)
    (hk : ∀ i ∈ lateIDs L n, ∀ h g u v, L.pairKernel i i (L.truePairs i i n) h g u v ≤ B i) :
    centerCount L ω n ≤ ∑ i ∈ lateIDs L n, 2*B i := by
  rw [centerCount_eq]
  exact sum_le_sum fun i hi ↦ center_chosen_le L ω i n _ (hk i hi)

theorem centerCount_le_uniform (ω : L.Sample) (n K : ℕ)
    (hk : ∀ i ∈ lateIDs L n, ∀ h g u v, L.pairKernel i i (L.truePairs i i n) h g u v ≤ K) :
    centerCount L ω n ≤ 4*K := by
  refine (centerCount_le L ω n (fun _ ↦ K) hk).trans ?_
  have hc : (lateIDs L n).card ≤ 2 := by
    simpa [lateIDs] using card_insert_le (L.stage n) ({L.stage n-1} : Finset ℕ)
  calc ∑ _ ∈ lateIDs L n, 2*K = (lateIDs L n).card * (2*K) := by simp
    _ ≤ 2 * (2*K) := Nat.mul_le_mul_right _ hc
    _ = 4*K := by omega

/-- Every nonempty near fiber uses overlapping or nearby stage indices (offset at most four). -/
theorem near_stage_gap {i j n a b : ℕ} (hx : (a,b)∈L.nearPairs i j n) : j ≤ i+4 := by
  classical
  obtain ⟨ht,hm,_⟩ := mem_filter.mp hx
  obtain ⟨_,hi,_⟩ := L.mem_truePairs.mp ht
  by_contra! hd
  have h : L.N (i+1) ≤ a := (L.M_strictMono.monotone (show (i+1)+4 ≤ j by omega)).trans hm
  exact h.not_gt hi.2

def nearStagePairs (n : ℕ) := (stagePairs L n).filter fun ij ↦ ij.2 ≤ ij.1+4

theorem nearCount_eq (ω : L.Sample) (n : ℕ) :
    nearCount L ω n = ∑ ij ∈ nearStagePairs L n, L.chosen ij.1 ij.2 (L.nearPairs ij.1 ij.2 n) ω := by
  classical
  apply (sum_subset (filter_subset _ _) ?_).symm
  intro ij hij hn
  have hne : ¬ ij.2 ≤ ij.1+4 := fun h ↦ hn (mem_filter.mpr ⟨hij,h⟩)
  apply card_filter_eq_zero_iff.mpr
  rintro ⟨a,b⟩ hax
  exact False.elim (hne (near_stage_gap L hax))

/-- In fact only ONE of the two late stages can contribute an equal-stage center, because
both summands then bracket `n/2` inside the very same stage. -/
theorem centerCount_le_sharp (ω : L.Sample) (n K : ℕ)
    (hk : ∀ i ∈ lateIDs L n, ∀ h g u v, L.pairKernel i i (L.truePairs i i n) h g u v ≤ K) :
    centerCount L ω n ≤ 2*K := by
  classical
  let k := L.stage (n/2)
  have hz (i : ℕ) (hne : i ≠ k) : L.chosen i i (centerPairs L i i n) ω = 0 := by
    apply card_filter_eq_zero_iff.mpr
    intro ⟨a,b⟩ h
    obtain ⟨hp,hab,_,_⟩ := mem_filter.mp h
    obtain ⟨hn,ha,hb,_⟩ := L.mem_truePairs.mp hp
    dsimp only at hab
    have hstage : L.InStage i (n/2) := ⟨ha.1.trans (by omega),lt_of_le_of_lt (by omega) hb.2⟩
    exact False.elim (hne (L.stage_eq_of_inStage hstage).symm)
  rw [centerCount_eq]
  calc ∑ j ∈ lateIDs L n, L.chosen j j (centerPairs L j j n) ω
      ≤ ∑ j ∈ lateIDs L n, (if k=j then 2*K else 0) := by
        apply sum_le_sum; intro j hj
        split_ifs with h
        · exact center_chosen_le L ω j n K (hk j hj)
        · rw [hz j (Ne.symm h)]
    _ ≤ _ := by simp; split <;> omega

/-- Local far split at the pin modulus. -/
def tinyPairs (i j n : ℕ) := (farPairs L i j n).filter fun p ↦ p.1 < L.D j

def middlePairs (i j n : ℕ) := (farPairs L i j n).filter fun p ↦ L.D j ≤ p.1

theorem chosen_far_split (ω : L.Sample) (i j n : ℕ) :
    L.chosen i j (farPairs L i j n) ω = L.chosen i j (tinyPairs L i j n) ω + L.chosen i j (middlePairs L i j n) ω := by
  classical
  have hT : farPairs L i j n = tinyPairs L i j n ∪ middlePairs L i j n := by
    ext ⟨a,b⟩
    by_cases h : a < L.D j
    · simp [tinyPairs,middlePairs,h,h.not_ge]
    · simp [tinyPairs,middlePairs,h,Nat.le_of_not_gt h]
  have hdis : Disjoint (tinyPairs L i j n) (middlePairs L i j n) := by
    apply disjoint_left.mpr; intro q h h'
    exact ((mem_filter.mp h').2).not_gt (mem_filter.mp h).2
  calc _ = L.chosen i j (tinyPairs L i j n ∪ middlePairs L i j n) ω := congrArg (fun T ↦ L.chosen i j T ω) hT
    _ = _ := chosen_union L ω i j _ _ hdis

theorem tiny_le_four (ω : L.Sample) (n : ℕ) :
    (∑ ij ∈ stagePairs L n, L.chosen ij.1 ij.2 (tinyPairs L ij.1 ij.2 n) ω) ≤ 4 := by
  classical
  let A := (canonAll L ω n).filter (fun q ↦ q.1 < L.D (L.stage q.2))
  let g := fun q : ℕ×ℕ ↦ (L.stage q.1,L.stage q.2)
  have hsub {i j : ℕ} : selected L ω i j (tinyPairs L i j n) ⊆ A.filter (fun q ↦ g q = (i,j)) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨ht,hw,hw'⟩ := (mem_selected L).mp hp
    obtain ⟨hf,ha⟩ := mem_filter.mp ht
    have hs := (mem_selected L (i:=i) (j:=j) (T:=canonAt L i j n)).mpr
      ⟨mem_filter.mpr ⟨(mem_filter.mp hf).1,far_lt L hf⟩,hw,hw'⟩
    rw [selected_canonAt] at hs
    obtain ⟨hs,he⟩ := mem_filter.mp hs
    have hb : L.stage b = j := congrArg Prod.snd he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by simpa [hb] using ha⟩,he⟩
  have hinj : Set.InjOn Prod.fst (A : Set (ℕ×ℕ)) := by
    rintro ⟨a,b⟩ h ⟨a',b'⟩ h' he
    have hn := ((mem_canonAll L).mp (mem_filter.mp h).1).1
    have hn' := ((mem_canonAll L).mp (mem_filter.mp h').1).1
    dsimp only at he; congr 1; omega
  calc ∑ ij ∈ stagePairs L n, L.chosen ij.1 ij.2 (tinyPairs L ij.1 ij.2 n) ω
      ≤ ∑ ij ∈ stagePairs L n, (A.filter fun q ↦ g q = ij).card := by
        apply sum_le_sum; rintro ⟨i,j⟩ _; exact card_le_card hsub
    _ ≤ A.card := by rw [sum_card_fiberwise_eq_card_filter]; exact card_le_card (filter_subset _ _)
    _ = (A.image Prod.fst).card := (card_image_of_injOn hinj).symm
    _ ≤ 4 := by
      apply Geometry.all_pin_small L ω n
      intro a h
      obtain ⟨⟨x,y⟩,hx,he⟩ := mem_image.mp h
      change x=a at he; subst a
      obtain ⟨hc,hD⟩ := mem_filter.mp hx
      obtain ⟨hn,hxy,_,hy⟩ := (mem_canonAll L).mp hc
      rw [show n-x=y by omega]
      exact ⟨by omega,hxy.le,hD,hy⟩

/-- Turn the finite rectangular stage-pair indexing into the nested sums used by the
`nearby` and `distant` statistics. -/
theorem sum_stagePairs (n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ ij ∈ stagePairs L n, f ij.1 ij.2) = ∑ j ∈ lateIDs L n, ∑ i ∈ range (j+1), f i j := by
  classical
  simp only [stagePairs, sum_filter, sum_product]
  rw [sum_comm]
  apply sum_congr rfl; intro j hj
  have hjn := mem_late_le L hj
  have he : (range (L.stage n+1)).filter (fun i ↦ i≤j) = range (j+1) := by ext i; simp; omega
  rw [←he,sum_filter]

end E66.Layout.Account
