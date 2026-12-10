import Mathlib

/-!
# The uniform-prefix rooted bound and Erdős–Sós

For each ordered host edge `(x,p)`, take a uniform permutation of the host
vertices other than `x,p`, cut it at a uniform position, and use the prefix
as the set of available labels. The root must map to `x`. Define the loss
of a rooted tree to be the sum, over ordered host edges, of the probability
that no such embedding exists. We use integer counts (`mass`) rather than
probabilities: for an `n`-vertex host the common denominator is `(n-1)!`.

The key is `fork`: when two branches share a root, their joint loss is at
most the sum of the separate losses, although their embeddings must be
disjoint off the root. If they cannot fit together on the entire ground
set, they cannot succeed on complementary sets, which have identical laws.
Otherwise, there is no joint failure at the full cut, and we can condition
on the last permutation element and induct on a smaller ground set.

Adding a new root edge costs at most `n` in normalized loss (`grow_bound`):
the changes of a monotone success predicate as vertices enter a prefix
telescope to at most one per host vertex. Cutting an acyclic target into
branches (`ESBal.cut`) now gives loss at most `(r-1)n` for `r` roles
(`rooted`). Finally, on the two sides of a target edge, use complementary
prefix sets on the two ends of a host edge. If both sides succeed, the
embeddings join injectively. Thus noncontainment costs at least `2e(G)`
in loss, while the sum of the two loss bounds is `(k-1)n` (`seam`, `strict`).
-/

/-! # Root cuts in an acyclic target

For any nontrivial finite set of roles, make a cut into smaller parts with
at most one crossing edge, joining their specified roots. If the original
root is isolated in the set, the cut may have no crossing edge.
-/

namespace ESBal
open SimpleGraph Finset

variable {V W : Type*}

open scoped Classical in
theorem cut {T : SimpleGraph V} (ht : T.IsAcyclic) (S : Finset V) {a : V}
    (ha : a ∈ S) (hs : 1 < S.card) :
    ∃ (A B : Finset V) (b : V), a ∈ A ∧ b ∈ B ∧ Disjoint A B ∧ A ∪ B = S ∧
      ∀ u ∈ A, ∀ v ∈ B, T.Adj u v → u = a ∧ v = b := by
  classical
  by_cases hn : ∃ b ∈ S, T.Adj a b
  · obtain ⟨b, hb, hab⟩ := hn
    let D := T.deleteEdges {s(a,b)}
    let A := S.filter (D.Reachable a)
    have hna : ¬ D.Reachable a b := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht hab)
    have hb' : b ∉ A := fun h ↦ hna (mem_filter.mp h).2
    refine ⟨A, S \ A, b, mem_filter.mpr ⟨ha, .refl _⟩, mem_sdiff.mpr ⟨hb, hb'⟩,
      disjoint_sdiff, union_sdiff_of_subset (filter_subset ..), ?_⟩
    intro u hu v hv huv
    have he : s(u,v) = s(a,b) := by
      by_contra ne
      have hd : D.Adj u v := deleteEdges_adj.mpr ⟨huv, ne⟩
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,
        (mem_filter.mp hu).2.trans hd.reachable⟩)
    rcases Sym2.eq_iff.mp he with ok | ⟨rfl, rfl⟩
    · exact ok
    · exact (hb' hu).elim
  · obtain ⟨b, hb, hba⟩ := S.exists_mem_ne hs a
    refine ⟨{a}, S \ {a}, b, by simp, by simp [hb, hba], disjoint_sdiff,
      union_sdiff_of_subset (singleton_subset_iff.mpr ha), ?_⟩
    intro u hu v hv huv
    obtain rfl := mem_singleton.mp hu
    exact (hn ⟨v, (mem_sdiff.mp hv).1, huv⟩).elim

/-- An injective, adjacency-preserving assignment on a set of roles. -/
structure Valid (T : SimpleGraph V) (G : SimpleGraph W) (S : Finset V) (f : V → W) : Prop where
  inj : Set.InjOn f (↑S : Set V)
  hom : ∀ u ∈ S, ∀ v ∈ S, T.Adj u v → G.Adj (f u) (f v)

open scoped Classical in
/-- Join two partial assignments whose images are disjoint. -/
theorem combine {T : SimpleGraph V} {G : SimpleGraph W} {A B : Finset V} {a b : V}
    {f g : V → W} (hAB : Disjoint A B)
    (cross : ∀ u ∈ A, ∀ v ∈ B, T.Adj u v → u = a ∧ v = b)
    (hf : Valid T G A f) (hg : Valid T G B g) (edge : G.Adj (f a) (g b))
    (sep : ∀ u ∈ A, ∀ v ∈ B, f u ≠ g v) :
    ∃ F : V → W, Valid T G (A ∪ B) F ∧ (∀ u ∈ A, F u = f u) ∧ (∀ v ∈ B, F v = g v) := by
  classical
  let F (v : V) := if v ∈ A then f v else g v
  have left (u) (hu : u ∈ A) : F u = f u := if_pos hu
  have right (v) (hv : v ∈ B) : F v = g v := if_neg (fun hh ↦ Finset.disjoint_left.mp hAB hh hv)
  refine ⟨F, ⟨?_, ?_⟩, left, right⟩
  · intro u hu v hv heq
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · rw [left _ hu, left _ hv] at heq; exact hf.inj hu hv heq
    · exact (sep _ hu _ hv (by rwa [left _ hu, right _ hv] at heq)).elim
    · exact (sep _ hv _ hu (by rw [right _ hu, left _ hv] at heq; exact heq.symm)).elim
    · rw [right _ hu, right _ hv] at heq; exact hg.inj hu hv heq
  · intro u hu v hv huv
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · rw [left _ hu, left _ hv]; exact hf.hom _ hu _ hv huv
    · rw [left _ hu, right _ hv]; obtain ⟨rfl, rfl⟩ := cross _ hu _ hv huv; exact edge
    · rw [right _ hu, left _ hv]; obtain ⟨rfl, rfl⟩ := cross _ hv _ hu huv.symm; exact edge.symm
    · rw [right _ hu, right _ hv]; exact hg.hom _ hu _ hv huv

end ESBal

/-! Uniform-prefix splitting, using unnormalized counts of permutation/cut states. -/
namespace ESArc
open Finset
open scoped BigOperators
variable {W : Type*}

open scoped Classical in
noncomputable def mass (U : Finset W) (h : Finset W → ℤ) : ℤ :=
  ∑ s ∈ U.powerset, (s.card.factorial : ℤ) * (U \ s).card.factorial * h s

theorem mass_congr (U : Finset W) {f g : Finset W → ℤ} (h : ∀ s ⊆ U, f s = g s) :
    mass U f = mass U g := by
  apply sum_congr rfl; intro s hs; rw [h s (mem_powerset.mp hs)]

theorem mass_mono (U : Finset W) {f g : Finset W → ℤ} (h : ∀ s ⊆ U, f s ≤ g s) :
    mass U f ≤ mass U g := by
  apply sum_le_sum; intro s hs; exact mul_le_mul_of_nonneg_left (h s (mem_powerset.mp hs)) (by positivity)

theorem mass_add (U : Finset W) (f g : Finset W → ℤ) :
    mass U (fun s ↦ f s + g s) = mass U f + mass U g := by simp [mass, mul_add, sum_add_distrib]

open scoped Classical in
theorem mass_compl (U : Finset W) (h : Finset W → ℤ) :
    mass U (fun s ↦ h (U \ s)) = mass U h := by
  apply sum_bij' (fun s _ ↦ U \ s) (fun s _ ↦ U \ s)
  · intro s _; exact mem_powerset.mpr sdiff_subset
  · intro s _; exact mem_powerset.mpr sdiff_subset
  · intro s hs; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)
  · intro s hs; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)
  · intro s hs; dsimp only; rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs), mul_comm (s.card.factorial : ℤ)]

open scoped Classical in
/-- Remove the last element, except for cuts at the full set. -/
theorem mass_last (U : Finset W) (h : Finset W → ℤ) :
    mass U h = U.card.factorial * h U + ∑ v ∈ U, mass (U.erase v) h := by
  classical
  let g (s : Finset W) := (s.card.factorial : ℤ) * ((U \ s).card - 1).factorial * h s
  have he (v) (hv : v ∈ U) : mass (U.erase v) h =
      ∑ s ∈ U.powerset, if v ∉ s then g s else 0 := by
    rw [← sum_filter]
    apply sum_congr
    · ext s; simp [subset_erase]
    · intro s hs
      have hm : v ∈ U \ s := mem_sdiff.mpr ⟨hv,(mem_filter.mp hs).2⟩
      simp only [g, erase_sdiff_comm, card_erase_of_mem hm]
  rw [sum_congr rfl he, sum_comm]
  have he' (s : Finset W) : (∑ v ∈ U, if v ∉ s then g s else 0) = (U \ s).card * g s := by
    rw [← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul]
  simp_rw [he']
  unfold mass
  rw [← sum_erase_add _ _ (mem_powerset_self U), ← sum_erase_add U.powerset (fun s ↦ ((U \ s).card : ℤ) * g s) (mem_powerset_self U)]
  simp only [sdiff_self, bot_eq_empty, card_empty, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.cast_zero, zero_mul, add_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro s hs
  obtain ⟨hne, hsub⟩ := mem_erase.mp hs
  have hp : 0 < (U \ s).card := card_pos.mpr (sdiff_nonempty.mpr (fun hn ↦ hne (Subset.antisymm (mem_powerset.mp hsub) hn)))
  have hrec : (U \ s).card.factorial = (U \ s).card * ((U \ s).card-1).factorial := by
    generalize (U \ s).card = c at hp ⊢; cases c <;> simp_all [Nat.factorial_succ]
  dsimp only [g]; rw [hrec, Nat.cast_mul]; ring

open scoped Classical in
/-- The same recurrence from the other end of the order. -/
theorem mass_first (U : Finset W) (h : Finset W → ℤ) :
    mass U h = U.card.factorial * h ∅ + ∑ v ∈ U, mass (U.erase v) (fun s ↦ h (insert v s)) := by
  calc
    _ = mass U (fun s ↦ h (U \ s)) := (mass_compl ..).symm
    _ = _ := by
      rw [mass_last]; simp only [sdiff_self]; congr 1
      apply sum_congr rfl; intro v hv
      rw [← mass_compl (U.erase v) (fun s ↦ h (insert v s))]
      apply mass_congr; intro s hs
      have hnv := (subset_erase.mp hs).2
      congr 1; ext w; by_cases h' : w = v <;> simp_all [mem_sdiff, mem_erase]

theorem mass_one (U : Finset W) : mass U (fun _ ↦ 1) = (U.card+1).factorial := by
  classical
  rw [mass_last, mul_one]
  calc
    _ = U.card.factorial + ∑ _v ∈ U, (U.card.factorial : ℤ) := by
      congr 1; apply sum_congr rfl; intro v hv; rw [mass_one, card_erase_of_mem hv]
      congr 2; have hp := card_pos.mpr ⟨v,hv⟩; omega
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring
termination_by U.card
decreasing_by
  classical
  exact card_erase_lt_of_mem hv

open scoped Classical in
noncomputable def miss (P : Prop) : ℤ := if P then 0 else 1

theorem miss_antitone {P Q : Prop} (h : P → Q) : miss Q ≤ miss P := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all [miss]

theorem no_pair {P Q : Prop} (h : ¬(P ∧ Q)) : 1 ≤ miss P + miss Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all [miss]

open scoped Classical in
/-- If separated witnesses imply success, the failure counts are subadditive. -/
theorem fork (U : Finset W) (P Q R : Finset W → Prop)
    (join : ∀ u ⊆ U, ∀ s ⊆ u, P s → Q (u \ s) → R u) :
    mass U (fun s ↦ miss (R s)) ≤ mass U (fun s ↦ miss (P s)) + mass U (fun s ↦ miss (Q s)) := by
  classical
  by_cases h : R U
  · rw [mass_last U (fun s ↦ miss (R s)), mass_last U (fun s ↦ miss (P s)), mass_last U (fun s ↦ miss (Q s))]
    simp only [miss, if_pos h, mul_zero, zero_add]
    have hi := sum_le_sum (s := U) (fun v (hv : v ∈ U) ↦
      fork (U.erase v) P Q R (fun u hu ↦ join u (hu.trans (erase_subset ..))))
    rw [sum_add_distrib] at hi
    have hp : 0 ≤ (U.card.factorial : ℤ) * miss (P U) := by unfold miss; split <;> positivity
    have hq : 0 ≤ (U.card.factorial : ℤ) * miss (Q U) := by unfold miss; split <;> positivity
    unfold miss at hi hp hq; linarith only [hi,hp,hq]
  · rw [← mass_compl U (fun s ↦ miss (Q s)), ← mass_add]
    apply mass_mono; intro s hs
    apply le_trans (b:=1) (by unfold miss; split <;> norm_num)
    exact no_pair (fun hh ↦ h (join U Subset.rfl s hs hh.1 hh.2))
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hv

end ESArc

/-! The one-child operation. Pivotal births telescope on the full host minus the root. -/
namespace ESArc
open Finset SimpleGraph
open scoped BigOperators
variable {W : Type*} [Fintype W]

open scoped Classical in
noncomputable def ground (x p : W) : Finset W := (univ.erase x).erase p

theorem ground_symm (x p : W) : ground x p = ground p x := by ext z; simp [ground, and_comm]

theorem ground_card {x p : W} (hn : x ≠ p) : (ground x p).card+1 = Fintype.card W-1 := by
  classical
  have hp : p ∈ (univ.erase x : Finset W) := by simp [hn.symm]
  simp only [ground,card_erase_of_mem hp,card_erase_of_mem (mem_univ x),card_univ]
  have hpos := card_pos.mpr ⟨p,hp⟩; rw [card_erase_of_mem (mem_univ x),card_univ] at hpos; omega

open scoped Classical in
noncomputable def darts (G : SimpleGraph W) (f : W → W → ℤ) : ℤ := ∑ x, ∑ p ∈ G.neighborFinset x, f x p

theorem darts_flip (G : SimpleGraph W) (f : W → W → ℤ) : darts G (fun x p ↦ f p x) = darts G f := by
  classical
  simp only [darts, neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro p _; rw [G.adj_comm p x]

noncomputable def loss (U : Finset W) (P : Finset W → Prop) := mass U (fun s ↦ miss (P s))
noncomputable def budget (G : SimpleGraph W) (P : W → Finset W → Prop) := darts G (fun x p ↦ loss (ground x p) (P x))
noncomputable def unitCost (W : Type*) [Fintype W] : ℤ := Fintype.card W * (Fintype.card W-1).factorial

open scoped Classical in
def Grow (G : SimpleGraph W) (P : W → Finset W → Prop) (x : W) (s : Finset W) : Prop :=
  ∃ y ∈ s, G.Adj x y ∧ P y (s.erase y)

theorem grow_bound (G : SimpleGraph W) (P : W → Finset W → Prop) (mon : ∀ x, ∀ {s t : Finset W}, s ⊆ t → P x s → P x t) :
    budget G (Grow G P) ≤ unitCost W + budget G P := by
  classical
  have row (x : W) : (∑ p ∈ G.neighborFinset x, loss (ground x p) (Grow G P x)) ≤
      (Fintype.card W-1).factorial + ∑ p ∈ G.neighborFinset x, loss (ground p x) (P p) := by
    let U := (univ : Finset W).erase x
    let h (s : Finset W) := miss (Grow G P x s)
    let q (p : W) := mass (U.erase p) h
    let z (p : W) := mass (U.erase p) (fun s ↦ h (insert p s))
    have nu : G.neighborFinset x ⊆ U := fun p hp ↦ mem_erase.mpr ⟨((G.mem_neighborFinset x p).mp hp).ne', mem_univ _⟩
    have hz (p) : z p ≤ q p := by
      apply mass_mono; intro s _; apply miss_antitone; rintro ⟨y,hy,hed,hcopy⟩
      exact ⟨y, mem_insert_of_mem hy, hed, mon y (erase_subset_erase y (subset_insert p s)) hcopy⟩
    have hj (p) (hp : p ∈ G.neighborFinset x) : z p ≤ loss (ground p x) (P p) := by
      rw [ground_symm p x]; apply mass_mono; intro s hs
      have hn : p ∉ s := (subset_erase.mp hs).2
      apply miss_antitone; intro hchild
      exact ⟨p, mem_insert_self .., (G.mem_neighborFinset x p).mp hp, by simpa only [erase_insert hn] using hchild⟩
    have hb : (∑ p ∈ G.neighborFinset x, (q p-z p)) ≤ U.card.factorial := by
      apply le_trans (sum_le_sum_of_subset_of_nonneg nu (fun p _ _ ↦ sub_nonneg.mpr (hz p)))
      rw [sum_sub_distrib]
      have hL := mass_last U h; have hF := mass_first U h
      change mass U h = _ + ∑ p ∈ U, q p at hL
      change mass U h = _ + ∑ p ∈ U, z p at hF
      have ha : h ∅ ≤ 1 := by dsimp [h,miss]; split <;> norm_num
      have hc : 0 ≤ h U := by dsimp [h,miss]; split <;> norm_num
      have hpos : 0 ≤ (U.card.factorial : ℤ) := by positivity
      linarith only [hL, hF, mul_nonneg hpos hc, mul_le_mul_of_nonneg_left ha hpos]
    rw [sum_sub_distrib] at hb
    have hh := sum_le_sum hj
    have hcard : U.card = Fintype.card W-1 := by simp [U]
    rw [hcard] at hb
    change ∑ p ∈ G.neighborFinset x, q p ≤ _
    linarith only [hh,hb]
  change (∑ x, ∑ p ∈ G.neighborFinset x, _) ≤ _
  apply le_trans (sum_le_sum (fun x _ ↦ row x))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  change unitCost W + darts G (fun x p ↦ loss (ground p x) (P p)) ≤ unitCost W + budget G P
  exact le_of_eq (congrArg (unitCost W + ·) (darts_flip G (fun p x ↦ loss (ground p x) (P p))))

end ESArc

/-! The rooted loss budget for arbitrary acyclic targets, and the final seam. -/
namespace ESArc
open Finset SimpleGraph ESBal
open scoped BigOperators
variable {V W : Type*}

/-- On the specified set of roles the map is an injective hom, with all off-root labels in `s`. -/
def Fits (T : SimpleGraph V) (G : SimpleGraph W) (S : Finset V) (a : V) (x : W) (s : Finset W) :=
  ∃ f : V → W, Valid T G S f ∧ f a = x ∧ ∀ i ∈ S, i ≠ a → f i ∈ s

theorem fits_mono {T : SimpleGraph V} {G : SimpleGraph W} {S : Finset V} {a : V} (x : W)
    {s t : Finset W} (h : s ⊆ t) : Fits T G S a x s → Fits T G S a x t := by
  rintro ⟨f,hv,hx,hm⟩; exact ⟨f,hv,hx,fun i hi hn ↦ h (hm i hi hn)⟩

theorem fits_single (T : SimpleGraph V) (G : SimpleGraph W) (a : V) (x : W) (s : Finset W) :
    Fits T G {a} a x s := by
  refine ⟨fun _ ↦ x, ⟨?_,?_⟩,rfl,?_⟩
  · intro u hu v hv _; exact (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm
  · intro u hu v hv hadj; exact (hadj.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
  · intro i hi hn; exact (hn (mem_singleton.mp hi)).elim

open scoped Classical in
theorem fits_join {T : SimpleGraph V} {G : SimpleGraph W} {A B : Finset V} {a b : V}
    {x y : W} {s t : Finset W} (ha : a ∈ A) (hAB : Disjoint A B)
    (cross : ∀ u ∈ A, ∀ v ∈ B, T.Adj u v → u = a ∧ v = b)
    (hed : G.Adj x y) (hnx : x ∉ insert y t) (hsep : Disjoint s (insert y t))
    (hA : Fits T G A a x s) (hB : Fits T G B b y t) : Fits T G (A ∪ B) a x (s ∪ insert y t) := by
  obtain ⟨f,hf,hx,hm⟩ := hA; obtain ⟨g,hg,hy,hn⟩ := hB
  have rightmem (v) (hv : v ∈ B) : g v ∈ insert y t := by
    rcases eq_or_ne v b with rfl|h; · simp [hy]
    exact mem_insert_of_mem (hn v hv h)
  have sep (u) (hu : u ∈ A) (v) (hv : v ∈ B) : f u ≠ g v := by
    intro he; have hh : f u ∈ insert y t := he ▸ rightmem v hv
    rcases eq_or_ne u a with rfl|h; · exact hnx (hx ▸ hh)
    exact disjoint_left.mp hsep (hm u hu h) hh
  obtain ⟨F,hF,hl,hr⟩ := combine hAB cross hf hg (by rwa [hx,hy]) sep
  refine ⟨F,hF,(hl a ha).trans hx,?_⟩; intro i hi hne
  rcases mem_union.mp hi with h|h
  · rw [hl i h]; exact mem_union_left _ (hm i h hne)
  · rw [hr i h]; exact mem_union_right _ (rightmem i h)

variable [Fintype W]

/-- `budget` uses factorial weights; its divisor per dart is `(n-1)!`. -/
theorem rooted {T : SimpleGraph V} (acyc : T.IsAcyclic) (G : SimpleGraph W)
    (S : Finset V) (a : V) (ha : a ∈ S) :
    budget G (Fits T G S a) ≤ ((S.card : ℤ)-1) * unitCost W := by
  classical
  have hp := card_pos.mpr ⟨a,ha⟩
  by_cases hbig : 1 < S.card
  · obtain ⟨A,B,b,haA,hbB,hAB,hU,cross⟩ := cut acyc S ha hbig
    have hc : S.card = A.card+B.card := hU ▸ card_union_of_disjoint hAB
    have hca := card_pos.mpr ⟨a,haA⟩; have hcb := card_pos.mpr ⟨b,hbB⟩
    have left := rooted acyc G A a haA
    have right := rooted acyc G B b hbB
    let Q := Grow G (Fits T G B b)
    have lift : budget G Q ≤ unitCost W + budget G (Fits T G B b) := grow_bound G _ (fits_mono ·)
    have add : budget G (Fits T G S a) ≤ budget G (Fits T G A a) + budget G Q := by
      unfold budget darts; rw [← sum_add_distrib]; apply sum_le_sum; intro x _
      rw [← sum_add_distrib]; apply sum_le_sum; intro p _
      apply fork; intro u hu s hs hl hr
      obtain ⟨y,hy,hxy,hb⟩ := hr
      have hnx : x ∉ u := fun hh ↦ notMem_erase x univ (mem_erase.mp (hu hh)).2
      have hnx' : x ∉ u \ s := fun hh ↦ hnx (mem_sdiff.mp hh).1
      have hj := fits_join (s := s) (t := (u \ s).erase y) haA hAB cross hxy (by rwa [insert_erase hy]) (by simpa only [insert_erase hy] using (disjoint_sdiff : Disjoint s (u \ s))) hl hb
      rwa [insert_erase hy, union_sdiff_of_subset hs, hU] at hj
    rw [hc,Nat.cast_add]; linarith only [left,right,lift,add]
  · obtain ⟨c,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    obtain rfl := mem_singleton.mp ha
    simp [budget,darts,loss,mass,miss,fits_single]
termination_by S.card
decreasing_by all_goals omega

open scoped Classical in
/-- With complementary prefixes at an adjacent pair, noncontainment incurs at least one whole failure. -/
theorem seam {T : SimpleGraph V} [Fintype V] (G : SimpleGraph W) {A B : Finset V} {a b : V}
    (ha : a ∈ A) (hAB : Disjoint A B) (hU : A ∪ B = univ)
    (cross : ∀ u ∈ A, ∀ v ∈ B, T.Adj u v → u = a ∧ v = b) (hno : ¬T.IsContained G) :
    darts G (fun _ _ ↦ (Fintype.card W-1).factorial) ≤ budget G (Fits T G A a) + budget G (Fits T G B b) := by
  classical
  rw [budget, budget, ← darts_flip G (fun p x ↦ loss (ground p x) (Fits T G B b p))]
  unfold darts; rw [← sum_add_distrib]; apply sum_le_sum; intro x _
  rw [← sum_add_distrib]; apply sum_le_sum; intro p hp
  have hed := (G.mem_neighborFinset x p).mp hp
  dsimp only
  rw [ground_symm p x, ← ground_card hed.ne, ← mass_one, loss, loss,
    ← mass_compl (ground x p) (fun s ↦ miss (Fits T G B b p s)), ← mass_add]
  apply mass_mono; intro s hs; apply no_pair; rintro ⟨hA,hB⟩
  have hnx : x ∉ ground x p \ s := fun hh ↦ notMem_erase x univ (mem_erase.mp (mem_sdiff.mp hh).1).2
  have hnx' : x ∉ insert p (ground x p \ s) := by simpa only [mem_insert, not_or] using And.intro hed.ne hnx
  have hps : p ∉ s := fun hh ↦ notMem_erase p _ (hs hh)
  obtain ⟨f,hv,_,_⟩ := fits_join ha hAB cross hed hnx' (disjoint_insert_right.mpr ⟨hps,disjoint_sdiff⟩) hA hB
  rw [hU] at hv
  exact hno ⟨⟨⟨f, fun h ↦ hv.hom _ (mem_univ _) _ (mem_univ _) h⟩,
    fun _ _ h ↦ hv.inj (mem_univ _) (mem_univ _) h⟩⟩

/-- Exact strict doubled edge bound for any nontrivial finite tree. -/
theorem strict (k n : ℕ) (hk : 1 ≤ k) (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin (k+1)))
    (ht : T.IsTree) (den : ((k : ℤ)-1)*n < 2*(G.edgeSet.ncard : ℤ)) : T.IsContained G := by
  classical
  have hbig : 1 < (univ : Finset (Fin (k+1))).card := by simpa using (show 1 < k+1 by omega)
  obtain ⟨A,B,b,ha,hb,hAB,hu,cross⟩ := cut ht.isAcyclic univ (mem_univ (0 : Fin (k+1))) hbig
  have hc := congrArg Finset.card hu
  simp only [card_univ, Fintype.card_fin] at hc
  by_contra hno
  have ha' := rooted ht.isAcyclic G A 0 ha; have hb' := rooted ht.isAcyclic G B b hb
  have hseam := seam G ha hAB hu cross hno
  let c : ℤ := (n-1).factorial
  have hcpos : 0 < c := by dsimp [c]; exact_mod_cast Nat.factorial_pos _
  have ed : darts G (fun _ _ ↦ (Fintype.card (Fin n)-1).factorial) = 2*(G.edgeSet.ncard : ℤ)*c := by
    have hh := G.sum_degrees_eq_twice_card_edges
    rw [edgeFinset, ← Set.ncard_eq_toFinset_card'] at hh
    simp only [darts,Fintype.card_fin,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,← sum_mul,← Nat.cast_sum,hh,Nat.cast_mul,Nat.cast_ofNat,c]
  rw [ed] at hseam
  have he : unitCost (Fin n) = n*c := by simp [unitCost,c]
  rw [he] at ha' hb'
  have hsum : (A.card : ℤ) + B.card = k+1 := by exact_mod_cast ((@Finset.card_union_of_disjoint _ A B (Classical.decEq _) hAB).symm.trans hc)
  have hprice : ((A.card : ℤ)-1)*(n*c)+((B.card : ℤ)-1)*(n*c) = (((k : ℤ)-1)*n)*c := by
    rw [← add_mul]; rw [show (A.card : ℤ)-1+(B.card-1) = k-1 by linarith only [hsum]]; ring
  have hh := hseam.trans (add_le_add ha' hb'); rw [hprice] at hh
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right den hcpos)

/-- The rational plus-one version, also for a singleton target. -/
theorem plusOne (n k : ℕ) (hk : k+1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ)-1)/2*n+1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) : T.IsContained G := by
  cases k with
  | zero =>
    let _ : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
    let x : Fin n := ⟨0, by omega⟩
    let f : T →g G := ⟨fun _ ↦ x, fun {i j} hij ↦ (hij.ne (Subsingleton.elim i j)).elim⟩
    exact ⟨f.toCopy (Function.injective_of_subsingleton _)⟩
  | succ k =>
    apply strict _ _ (by omega) G T hT
    have hq : (((k+1:ℕ) : ℚ)-1)*n < 2*(G.edgeSet.ncard : ℚ) := by linarith only [H]
    exact_mod_cast hq

end ESArc
