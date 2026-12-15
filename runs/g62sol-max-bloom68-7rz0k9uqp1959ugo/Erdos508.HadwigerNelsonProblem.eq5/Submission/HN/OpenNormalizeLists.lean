import Submission.HN.Core
import Submission.HN.CompactCore

/-!
# Closed lists and exact finite occurrences

This is the topological part of open normalization. Closed-list measurability and the
measure-theoretic opening argument are not used here.
-/

namespace HN.OpenNormalize

open Set Filter Metric Topology

/-- The exact unit-distance relation on the complex plane. -/
def unitEdge (x y : ℂ) : Prop := dist x y = 1

abbrev Palettes := HNOpenAudit.Palettes (K := Label) unitEdge

/-- Componentwise minimality amongst feasible closed lists, below the given tuple. -/
def Minimal (F : Label → Set ℂ) : Prop :=
  ∀ R : Label → Set ℂ, R ≤ F → (∀ i, IsClosed (R i)) → (Palettes R).Nonempty → F ≤ R

theorem exists_minimal {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    (h : (Palettes F).Nonempty) :
    ∃ R : Label → Set ℂ, R ≤ F ∧ (∀ i, IsClosed (R i)) ∧ (Palettes R).Nonempty ∧ Minimal R :=
  HNOpenAudit.minimal_closed_lists unitEdge F hF h

/-- A robust finite occurrence chart with every counted role in `W`, not just the
role that eventually receives `b`. The finite feasibility test may also use sites
outside `W`; those sites need not be counted. -/
theorem robust_chart {M : Type*} [TopologicalSpace M] {F : Label → Set ℂ}
    (hF : ∀ i, IsClosed (F i)) (hmin : Minimal F) (b : Label) {W : Set ℂ} (hW : IsOpen W)
    (hne : (F b ∩ W).Nonempty) (act : M → ℂ → ℂ) (e : M)
    (hact : ∀ x, Continuous (fun g => act g x)) (he : ∀ x, act e x = x)
    (hE : ∀ g x y, unitEdge x y → unitEdge (act g x) (act g y)) :
    ∃ A : Finset ℂ, (∀ a ∈ A, a ∈ W) ∧ ∀ᶠ g in 𝓝 e,
      (∀ a ∈ A, act g a ∈ W) ∧ ∀ c ∈ Palettes F, ∃ a ∈ A, c (act g a) = b := by
  classical
  let R : Label → Set ℂ := fun i => F i \ {x | x ∈ W ∧ i = b}
  have hR (i : Label) : IsClosed (R i) := (hF i).sdiff (hW.and (isOpen_const (p := i = b)))
  have hnot : ¬ (Palettes R).Nonempty := by
    intro hr
    obtain ⟨x, hxF, hxW⟩ := hne
    exact (hmin R (fun _ => sdiff_subset) hR hr b hxF).2 ⟨hxW, rfl⟩
  obtain ⟨S, hS⟩ := HNOpenAudit.finite_omission_witness unitEdge F W b hnot
  let A := S.filter (· ∈ W)
  have hAW : ∀ a ∈ A, a ∈ W := fun _ ha => (Finset.mem_filter.mp ha).2
  refine ⟨A, hAW, ?_⟩
  have hstay : ∀ᶠ g in 𝓝 e, ∀ a ∈ A, act g a ∈ W :=
    (eventually_all_finset A).2 fun x hx =>
      (hact x).continuousAt.eventually_mem (hW.mem_nhds (by simpa [he] using hAW x hx))
  have havoid : ∀ᶠ g in 𝓝 e, ∀ x ∈ S, ∀ i, x ∉ F i → act g x ∉ F i := by
    refine (eventually_all_finset S).2 fun x _ => eventually_all.2 fun i => ?_
    by_cases hx : x ∈ F i
    · exact Eventually.of_forall fun _ h => (h hx).elim
    · have h : ∀ᶠ g in 𝓝 e, act g x ∈ (F i)ᶜ :=
        (hact x).continuousAt.eventually_mem ((hF i).isOpen_compl.mem_nhds (by simpa [he] using hx))
      exact h.mono fun _ hg _ => hg
  filter_upwards [hstay, havoid] with g hg ha
  refine ⟨hg, fun c hc => ?_⟩
  obtain ⟨x, hxS, hxW, hxb⟩ := hS (fun y => c (act g y))
    (fun y hy => by_contra fun h => ha y hy _ h (hc.1 (act g y)))
    (fun y _ z _ hyz => hc.2 _ _ (hE g y z hyz))
  exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxW⟩, hxb⟩

/-- Even before using measurability, each minimal closed list is the closure of its interior. -/
theorem closure_interior_of_minimal {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    (hmin : Minimal F) (h : (Palettes F).Nonempty) (b : Label) : closure (interior (F b)) = F b := by
  obtain ⟨c, hc⟩ := h
  classical
  apply Subset.antisymm (closure_minimal interior_subset (hF b))
  intro x hx
  apply _root_.mem_closure_iff.mpr
  intro W hW hxW
  obtain ⟨A, hA, hrob⟩ := robust_chart hF hmin b hW ⟨x, hx, hxW⟩ (fun t a => t + a) (0 : ℂ)
    (fun a => continuous_id.add continuous_const) (zero_add)
    (fun t a d hd => by simpa [unitEdge, dist_add_left] using hd)
  by_contra! hempty
  have hnow : IsNowhereDense (F b ∩ W) := by
    apply isNowhereDense_iff_disjoint.2
    refine disjoint_left.2 fun y hy hy' => ?_
    have hy'' := interior_mono (closure_minimal inter_subset_left (hF b)) hy'
    exact (Set.eq_empty_iff_forall_notMem.mp hempty y) ⟨hy.2, hy''⟩
  let C (a : ℂ) := (fun u => u - a) '' (F b ∩ W)
  have hC (a : ℂ) : IsNowhereDense (C a) :=
    (Homeomorph.addRight (-a : ℂ)).isInducing.isNowhereDense_image hnow |>.mono (by simp [C, sub_eq_add_neg])
  have hm : IsMeagre (⋃ a ∈ (A : Set ℂ), C a) :=
    isMeagre_biUnion A.finite_toSet.countable fun a _ => (hC a).isMeagre
  have hsub : {t | (∀ a ∈ A, t + a ∈ W) ∧ ∀ c ∈ Palettes F, ∃ a ∈ A, c (t + a) = b} ⊆
      ⋃ a ∈ (A : Set ℂ), C a := by
    intro t ht
    obtain ⟨a, ha, hab⟩ := ht.2 c hc
    have hFt := hc.1 (t + a)
    rw [hab] at hFt
    exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨ha, t + a, ⟨hFt, ht.1 a ha⟩, add_sub_cancel_right ..⟩⟩
  obtain ⟨V, hVsub, hVo, hV0⟩ := _root_.mem_nhds_iff.mp hrob
  exact (not_isMeagre_of_isOpen hVo ⟨0, hV0⟩) (hm.mono (hVsub.trans hsub))

/-- Points at which a closed list permits only the specified label, provided the lists cover. -/
def exclusive (F : Label → Set ℂ) (b : Label) : Set ℂ := (⋃ j : {j // j ≠ b}, F j.1)ᶜ

theorem mem_exclusive {F : Label → Set ℂ} {b : Label} {x : ℂ} :
    x ∈ exclusive F b ↔ ∀ i, i ≠ b → x ∉ F i := by
  simp [exclusive]

theorem isOpen_exclusive {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i)) (b : Label) :
    IsOpen (exclusive F b) :=
  (isClosed_iUnion_of_finite fun j : {j // j ≠ b} => hF j.1).isOpen_compl

theorem exclusive_forces {F : Label → Set ℂ} {c : ℂ → Label} (hc : c ∈ Palettes F)
    {b : Label} {x : ℂ} (hx : x ∈ exclusive F b) : c x = b := by
  by_contra h
  exact mem_exclusive.mp hx (c x) h (hc.1 x)

theorem exclusive_subset {F : Label → Set ℂ} {c : ℂ → Label} (hc : c ∈ Palettes F) (b : Label) :
    exclusive F b ⊆ F b := by
  intro x hx
  simpa [exclusive_forces hc hx] using hc.1 x

theorem exclusive_eq_interior {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    {c : ℂ → Label} (hc : c ∈ Palettes F) (hcl : ∀ i, closure (exclusive F i) = F i) (b : Label) :
    exclusive F b = interior (F b) := by
  refine Subset.antisymm ((isOpen_exclusive hF b).subset_interior_iff.mpr (exclusive_subset hc b)) ?_
  intro x hx
  apply mem_exclusive.mpr
  intro i hi hxi
  obtain ⟨y, hy, hyi⟩ := _root_.mem_closure_iff.mp (show x ∈ closure (exclusive F i) by rwa [hcl i])
    _ isOpen_interior hx
  exact mem_exclusive.mp hyi b (Ne.symm hi) (interior_subset hy)

/-- Closed-list opening is sufficient for a regular-open `HN.Paint` with those supports. -/
def paintOfExclusive {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    {c : ℂ → Label} (hc : c ∈ Palettes F) (hcl : ∀ i, closure (exclusive F i) = F i) : Paint where
  openColor := exclusive F
  isOpen_color := isOpen_exclusive hF
  independent i x y hx hy hxy := hc.2 x y hxy ((exclusive_forces hc hx).trans (exclusive_forces hc hy).symm)
  disjoint := fun _ _ hij => disjoint_left.mpr fun _ hx hy =>
    hij ((exclusive_forces hc hx).symm.trans (exclusive_forces hc hy))
  dense := fun x => closure_mono (subset_iUnion _ (c x)) (by rw [hcl]; exact hc.1 x)

/-- The reverse bridge is just the exact finite common-shift compactness argument. -/
theorem ordinary_of_paint (P : Paint) {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    (hsub : ∀ i, P.openColor i ⊆ F i) :
    ∃ c ∈ Palettes F, ∀ i x, x ∈ P.openColor i → c x = i :=
  HNOpenAudit.extend_dense_open unitEdge (fun x y t h => by simpa [unitEdge, dist_add_right] using h)
    P.openColor F P.isOpen_color (fun _ _ h => P.disjoint h) P.dense
    (fun i _ _ hx hy => P.independent i hx hy) hF hsub

end HN.OpenNormalize
