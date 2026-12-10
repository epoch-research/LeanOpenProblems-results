import Mathlib

/-!
# Extracting one visited curve without finite-template curve coefficients

Outside coefficients may not exist at the original finite-index level. Work
with internal finite sets of visited centers themselves as "colors". Curves
with different such sets must have bounded overlaps (a finite-witness test).
-/
noncomputable section
namespace Erdos101.MotionCommon24
open Finset Filter
open scoped Classical
variable {α β γ ε : Type*}

/-- First-order Bonferroni with coarse constants. In particular there are
only boundedly many positive-fraction subsets with small pairwise overlaps. -/
lemma bonferroni {D : ℕ} (s : Finset (Finset α))
    (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (a ∩ b).card ≤ D) :
    ∑ a ∈ s, a.card ≤ (s.biUnion id).card + D*s.card^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hi := ih fun b hb c hc => hs _ (mem_insert_of_mem hb) _ (mem_insert_of_mem hc)
    have ho : (a ∩ s.biUnion id).card ≤ D*s.card := calc
      _ = (s.biUnion fun b => a ∩ b).card := by rw [inter_biUnion]; rfl
      _ ≤ ∑ b ∈ s, (a ∩ b).card := card_biUnion_le
      _ ≤ ∑ _ ∈ s, D := sum_le_sum fun b hb => hs a (mem_insert_self ..) b (mem_insert_of_mem hb) <|
        fun e => ha (e ▸ hb)
      _ = _ := by simp [Nat.mul_comm]
    have hu := card_union_add_card_inter a (s.biUnion id)
    rw [sum_insert ha,biUnion_insert,card_insert_of_notMem ha, id_eq]
    nlinarith [Nat.zero_le (D*s.card)]

theorem few_large (s : Finset (Finset α)) (n t D : ℕ) (ht : 0 < t)
    (hn : D * (2*t)^2 < n) (hα : (s.biUnion id).card ≤ n)
    (hs : ∀ a ∈ s, n ≤ t*a.card) (hi : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (a∩b).card ≤ D) :
    s.card < 2*t := by
  classical
  by_contra! h
  obtain ⟨u,hus,hcard⟩ := exists_subset_card_eq h
  have hu := bonferroni u fun a ha b hb => hi _ (hus ha) _ (hus hb)
  have hw : (u.biUnion id).card ≤ (s.biUnion id).card := card_le_card (by intro x hx; obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx; exact mem_biUnion.mpr ⟨a,hus ha,hx⟩)
  have hl : u.card*n ≤ t * ∑ a ∈ u, a.card := calc
    _ = ∑ _ ∈ u, n := by simp
    _ ≤ ∑ a ∈ u, t*a.card := sum_le_sum fun a ha => hs _ (hus ha)
    _ = _ := (Finset.mul_sum ..).symm
  rw [hcard] at hu hl
  have HH := Nat.mul_le_mul_left t (hu.trans <| Nat.add_le_add_right (hw.trans hα) _)
  nlinarith [Nat.mul_lt_mul_of_pos_left hn ht]

/-- Within one mover row, each static label occurs at most once. -/
lemma fiber_bound (F : Finset ε) (a : ε → α) (b : ε → β) (q : β) (allowed : Finset α)
    (inj : Set.InjOn (fun e => (a e,b e)) (F : Set ε))
    (h : ∀ e ∈ F, b e = q → a e ∈ allowed) :
    (F.filter (fun e => b e = q)).card ≤ allowed.card := by
  classical
  apply card_le_card_of_injOn a
  · intro e he; exact h e (mem_filter.mp he).1 (mem_filter.mp he).2
  · intro e he f hf hfE
    obtain ⟨he,heb⟩ := mem_filter.mp he
    obtain ⟨hf,hfb⟩ := mem_filter.mp hf
    exact inj he hf (Prod.ext hfE (heb.trans hfb.symm))

/-- Find one static visited set shared by both mover slots on many actual
events. Does NOT require finite-index assignments of algebraic curves or
Veronese features; overlap of the indicated visited sets is enough. -/
theorem finite_common (F : Finset ε) (A : Finset α) (a : ε → α) (b : ε → β) (c : ε → γ)
    (v : β → Finset α) (w : γ → Finset α) {n K D : ℕ} (hK : 0 < K)
    (hd : n^2 ≤ K*F.card) (hsize : D*(4*K)^2 < n)
    (hA : A.card ≤ n) (hB : (F.image b).card ≤ n) (hC : (F.image c).card ≤ n)
    (hv : ∀ q ∈ F.image b, v q ⊆ A)
    (hab : (F : Set ε).InjOn fun e => (a e,b e)) (hac : (F : Set ε).InjOn fun e => (a e,c e))
    (hb : ∀ e ∈ F, a e ∈ v (b e)) (hc : ∀ e ∈ F, a e ∈ w (c e))
    (hh : ∀ q ∈ F.image b, ∀ r ∈ F.image b, v q ≠ v r → (v q∩v r).card ≤ D)
    (hw : ∀ q ∈ F.image b, ∀ r ∈ F.image c, v q ≠ w r → (v q∩w r).card ≤ D) :
    ∃ q ∈ F.image b, n ≤ 2*K*(v q).card ∧
      n^2 ≤ (16*K^2)*(F.filter (fun e => v (b e) = v q ∧ w (c e) = v q)).card := by
  classical
  let t := 2*K
  let B := F.image b
  let big := (B.image v).filter (fun u => n ≤ t*u.card)
  let hot := F.filter (fun e => v (b e) ∈ big)
  let cold := F.filter (fun e => v (b e) ∉ big)
  have hbig : big.card < 2*t := by
    apply few_large big n t D (by dsimp [t]; omega)
    · convert hsize using 1; dsimp [t]; ring
    · apply le_trans (card_le_card ?_) hA
      intro i hi
      obtain ⟨u,hu,hiu⟩ := mem_biUnion.mp hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
      exact hv q hq hiu
    · intro u hu; exact (mem_filter.mp hu).2
    · intro u hu z hz hne
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
      obtain ⟨r,hr,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
      exact hh q hq r hr hne
  have noThin (q : β) (hq : q ∈ B) : t*(cold.filter (fun e => b e=q)).card ≤ n := by
    by_cases he : n ≤ t*(v q).card
    · have hmem : v q ∈ big := mem_filter.mpr ⟨mem_image_of_mem v hq,he⟩
      have : cold.filter (fun e => b e=q) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        have := mem_filter.mp he
        exact (mem_filter.mp this.1).2 (this.2 ▸ hmem)
      simp [this]
    · apply le_trans (Nat.mul_le_mul_left t ?_) (Nat.le_of_lt (lt_of_not_ge he))
      refine fiber_bound _ a b q (v q) (hab.mono (filter_subset _ _)) fun e he hbe => hbe ▸ hb e (mem_filter.mp he).1
  have hpart : cold.card + hot.card = F.card := by
    rw [add_comm]; exact card_filter_add_card_filter_not (s := F) (fun e => v (b e) ∈ big)
  have hdense : t*cold.card ≤ n*n := calc
    _ = ∑ q ∈ B, t*(cold.filter fun e => b e=q).card := by
      rw [← Finset.mul_sum, card_eq_sum_card_fiberwise (s := cold) (t := B) (f := b) ?_]
      exact fun e he => mem_image_of_mem _ (mem_filter.mp he).1
    _ ≤ ∑ _ ∈ B, n := sum_le_sum noThin
    _ = B.card*n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hB
  have hfb : hot.Nonempty := by
    by_contra! hh
    have hn : 0 < n := Nat.zero_lt_of_lt hsize
    simp [hh] at hpart
    rw [hpart] at hdense
    dsimp [t] at hdense
    nlinarith [sq_pos_of_pos hn]
  obtain ⟨q0,hq0⟩ := hfb
  have hbign : big.Nonempty := ⟨_,(mem_filter.mp hq0).2⟩
  let group (u : Finset α) := hot.filter fun e => v (b e) = u
  obtain ⟨u,hu,hum⟩ := big.exists_max_image (fun s => (group s).card) hbign
  have hcov : hot.card ≤ big.card*(group u).card := calc
    _ = ∑ s ∈ big, (group s).card := card_eq_sum_card_fiberwise fun e he => (mem_filter.mp he).2
    _ ≤ ∑ _ ∈ big, (group u).card := sum_le_sum (fun s hs => hum s hs)
    _ = _ := by simp
  obtain ⟨q,hq,heq⟩ := mem_image.mp (mem_filter.mp hu).1
  refine ⟨q,hq,by simpa only [heq] using (mem_filter.mp hu).2,?_⟩
  let good := F.filter (fun e => v (b e) = u ∧ w (c e) = u)
  let bad := (group u).filter fun e => w (c e) ≠ u
  have badF : bad ⊆ F := (filter_subset _ _).trans <| (filter_subset _ _).trans (filter_subset _ _)
  have hbad : bad.card ≤ n*D := calc
    _ = ∑ r ∈ F.image c, (bad.filter fun e => c e = r).card :=
      card_eq_sum_card_fiberwise fun e he => mem_image_of_mem _ (badF he)
    _ ≤ ∑ _ ∈ F.image c, D := by
      apply sum_le_sum
      intro r hr
      by_cases hwr : w r = u
      · have : bad.filter (fun e => c e=r) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro e he
          have H := mem_filter.mp he
          exact (mem_filter.mp H.1).2 (H.2 ▸ hwr)
        simp [this]
      · apply le_trans (fiber_bound _ a c r (v q ∩ w r) (hac.mono badF) ?_) (hw q hq r hr (heq ▸ Ne.symm hwr))
        intro e he hre
        refine mem_inter.mpr ⟨?_,hre ▸ hc e (badF he)⟩
        rw [heq,← (mem_filter.mp (mem_filter.mp he).1).2]
        exact hb e (badF he)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right D hC
  have hg : (group u).card ≤ good.card+bad.card := by
    apply le_trans (b := ((group u).filter fun e => w (c e) = u).card+bad.card)
    · exact (card_filter_add_card_filter_not (s := group u) (p := fun e => w (c e)=u)).ge
    · apply Nat.add_le_add_right (card_le_card ?_)
      intro e he
      have H := mem_filter.mp he
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp H.1).1).1,(mem_filter.mp H.1).2,H.2⟩
  rw [heq]
  change n^2 ≤ 16*K^2*good.card
  have hbound := Nat.mul_le_mul_left K (hcov.trans <| Nat.mul_le_mul (Nat.le_of_lt hbig) (hg.trans (Nat.add_le_add_left hbad _)))
  have h0 := Nat.mul_le_mul_left (2*K) hpart.le
  have h1 := Nat.mul_le_mul_left 2 hd
  have h2 : 16*K^2*n*D < n*n := by nlinarith [Nat.mul_lt_mul_of_pos_left hsize (by omega : 0<n)]
  dsimp [t] at hbound hdense
  nlinarith [Nat.mul_le_mul_left 2 hbound, Nat.mul_le_mul_left (2*K) hpart.ge]

section Transfer
variable {I : Type*} {U : Ultrafilter I} {J : I → Type*}

/-- Choice at each finite stage, compatible with an arbitrary limit filter. -/
theorem choose_along [∀ i, Nonempty (J i)] {f : Filter I} {P : ∀ i, J i → Prop} :
    (∀ᶠ i in f, ∃ a, P i a) ↔ ∃ g : ∀ i, J i, ∀ᶠ i in f, P i (g i) := by
  classical
  constructor
  · intro h
    let g (i : I) := if e : ∃ a, P i a then e.choose else Classical.choice inferInstance
    refine ⟨g, h.mono fun i hi => ?_⟩
    simp only [g,dif_pos hi]; exact hi.choose_spec
  · rintro ⟨g,hg⟩
    exact hg.mono fun i hi => ⟨g i,hi⟩

theorem forall_along [∀ i, Nonempty (J i)] {P : ∀ i, J i → Prop} :
    (∀ᶠ i in U, ∀ a, P i a) ↔ ∀ g : ∀ i, J i, ∀ᶠ i in U, P i (g i) := by
  constructor
  · intro h g; exact h.mono fun i hi => hi (g i)
  · intro h
    by_contra hz
    have hbad := Ultrafilter.eventually_not.mpr hz
    simp only [Classical.not_forall] at hbad
    obtain ⟨g,hg⟩ := choose_along.mp hbad
    exact (Ultrafilter.eventually_not.mp hg) (h g)

variable {A B C : I → Type*} {X Name : Type*}

/-- Static points, faithful even after quotienting out eventual equality of
their original finite labels. -/
structure Pts (U : Ultrafilter I) (A : I → Type*) (X : Type*) where
  p : (∀ i, A i) → X
  sep : ∀ a b, p a = p b → ∀ᶠ i in U, a i = b i

/-- Internal visit masks representing the *exact* limiting incidence with
an externally named locus. -/
structure Mask (H : Pts U A X) (Z : Name → Set X) (B : I → Type*) where
  c : (∀ i, B i) → Name
  visit : ∀ i, B i → Finset (A i)
  test : ∀ a b, H.p a ∈ Z (c b) ↔ ∀ᶠ i in U, a i ∈ visit i (b i)

def Overlap (Z : Name → Set X) (D : ℕ) : Prop :=
  ∀ u v, u ≠ v → ∀ s : Finset X, (∀ x ∈ s, x ∈ Z u ∩ Z v) → s.card ≤ D

variable {H : Pts U A X} {Z : Name → Set X} (V : Mask H Z B) (W : Mask H Z C)

/-- Different represented loci usually have ≤D simultaneous static visitors,
uniform for any two choices of spatial row sequences. -/
theorem small_intersection [∀ i, Nonempty (A i)] {D : ℕ} (hd : Overlap Z D)
    (b : ∀ i, B i) (c : ∀ i, C i) (hc : V.c b ≠ W.c c) :
    ∀ᶠ i in U, ((V.visit i (b i)) ∩ W.visit i (c i)).card ≤ D := by
  classical
  by_contra hn
  have hbad := Ultrafilter.eventually_not.mpr hn
  let s (i : I) := (V.visit i (b i)) ∩ W.visit i (c i)
  have ht : ∀ᶠ i in U, ∃ g : Fin (D+1) → A i, Function.Injective g ∧ ∀ j, g j ∈ s i := by
    filter_upwards [hbad] with i hi
    obtain ⟨f⟩ := Function.Embedding.nonempty_iff_card_le.mpr
      (show Fintype.card (Fin (D+1)) ≤ Fintype.card (s i) by simpa [s] using Nat.succ_le_of_lt (lt_of_not_ge hi))
    exact ⟨fun j => (f j).1, Subtype.val_injective.comp f.injective, fun j => (f j).2⟩
  obtain ⟨g,hg⟩ := choose_along.mp ht
  let z (j : Fin (D+1)) := H.p (fun i => g i j)
  have inj : Function.Injective z := by
    intro j k hj
    have he := H.sep (fun i => g i j) (fun i => g i k) hj
    exact (hg.and he).mono (fun i ⟨hi,e⟩ => hi.1 e) |> eventually_const.mp
  have hz (j) : z j ∈ Z (V.c b) ∩ Z (W.c c) :=
    ⟨(V.test _ _).mpr <| hg.mono fun i hi => (mem_inter.mp (hi.2 j)).1,
     (W.test _ _).mpr <| hg.mono fun i hi => (mem_inter.mp (hi.2 j)).2⟩
  have hcard := hd _ _ hc (univ.image z) fun x hx => by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact hz j
  simp [card_image_of_injective _ inj] at hcard

theorem same_visits [∀ i, Nonempty (A i)] (b : ∀ i, B i) (c : ∀ i, C i) (hc : V.c b = W.c c) :
    ∀ᶠ i in U, V.visit i (b i) = W.visit i (c i) := by
  classical
  have h : ∀ y : ∀ i, A i, (∀ᶠ i in U, y i ∈ V.visit i (b i)) ↔ ∀ᶠ i in U, y i ∈ W.visit i (c i) := by
    intro y; rw [← V.test,← W.test,hc]
  refine ((forall_along.mpr fun y => ?_) : ∀ᶠ i in U, ∀ t : A i, t ∈ V.visit i (b i) ↔ t ∈ W.visit i (c i)).mono
    fun i hi => Finset.ext hi
  by_cases hL : ∀ᶠ i in U, y i ∈ V.visit i (b i)
  · exact (hL.and ((h y).mp hL)).mono fun i ⟨h₁,h₂⟩ => iff_of_true h₁ h₂
  · exact ((Ultrafilter.eventually_not.mpr hL).and (Ultrafilter.eventually_not.mpr <| (h y).not.mp hL)).mono
      fun i ⟨h₁,h₂⟩ => iff_of_false h₁ h₂

/-- Eventual finite-template overlap for ALL pairs at once, not only pointwise
over named loci; there is no assumption on the template-level equation field. -/
theorem finite_overlap [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] [∀ i, Nonempty (C i)]
    {D : ℕ} (hd : Overlap Z D) :
    ∀ᶠ i in U, ∀ b c, V.visit i b ≠ W.visit i c → (V.visit i b ∩ W.visit i c).card ≤ D := by
  apply forall_along.mpr
  intro b
  apply forall_along.mpr
  intro c
  by_cases h : V.c b = W.c c
  · exact (same_visits V W b c h).mono fun i hi hn => (hn hi).elim
  · exact (small_intersection V W hd b c h).mono fun _ hi _ => hi

theorem recover_name [∀ i, Nonempty (A i)] {D : ℕ} (hd : Overlap Z D)
    (b : ∀ i, B i) (c : ∀ i, C i) (hlarge : ∀ᶠ i in U, D < (V.visit i (b i)).card)
    (he : ∀ᶠ i in U, V.visit i (b i) = W.visit i (c i)) : V.c b = W.c c := by
  by_contra h
  have hsmall := small_intersection V W hd b c h
  obtain ⟨i,⟨he,hl⟩,hs⟩ := ((he.and hlarge).and hsmall).exists
  rw [← he, inter_self] at hs
  exact hl.not_ge hs

/-- ONE shared external curve name (not just large visits frequency). Input
templates may have their own sizes and row spaces. Through `Mask.test`, the
recovered locus can be the implicitized trajectory in any extension field.
All retained finite events remain in their genuine template geometries. -/
theorem limit_common [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] [∀ i, Nonempty (C i)]
    [∀ i, Fintype (A i)] {D K : ℕ} (hK : 0 < K) (hd : Overlap Z D) (n : I → ℕ)
    {E : I → Type*} (F : ∀ i, Finset (E i)) (a : ∀ i, E i → A i) (b : ∀ i, E i → B i) (c : ∀ i, E i → C i)
    (hn : ∀ᶠ i in U, D*(4*K)^2 < n i) (hsize : ∀ᶠ i in U, n i^2 ≤ K*(F i).card)
    (hN : ∀ᶠ i in U, Fintype.card (A i) ≤ n i ∧ ((F i).image (b i)).card ≤ n i ∧ ((F i).image (c i)).card ≤ n i)
    (hI : ∀ᶠ i in U, ((F i):Set (E i)).InjOn (fun e => (a i e,b i e)) ∧
      ((F i):Set (E i)).InjOn (fun e => (a i e,c i e)))
    (hv : ∀ᶠ i in U, ∀ e ∈ F i, a i e ∈ V.visit i (b i e) ∧ a i e ∈ W.visit i (c i e)) :
    ∃ q : ∀ i, B i, ∃ G : ∀ i, Finset (E i),
      (∀ᶠ i in U, G i ⊆ F i ∧ n i^2 ≤ (16*K^2)*(G i).card) ∧
      ∀ e : ∀ i, E i, (∀ᶠ i in U, e i ∈ G i) →
        H.p (fun i => a i (e i)) ∈ Z (V.c q) ∧
        V.c (fun i => b i (e i)) = V.c q ∧ W.c (fun i => c i (e i)) = V.c q := by
  classical
  let G (q : ∀ i, B i) (i : I) := (F i).filter fun e =>
    V.visit i (b i e) = V.visit i (q i) ∧ W.visit i (c i e) = V.visit i (q i)
  have hh := finite_overlap V V hd
  have hx := finite_overlap V W hd
  have hq : ∀ᶠ i in U, ∃ y : B i, n i ≤ 2*K*(V.visit i y).card ∧
      n i^2 ≤ (16*K^2)*((F i).filter fun e => V.visit i (b i e) = V.visit i y ∧ W.visit i (c i e) = V.visit i y).card := by
    filter_upwards [hn,hsize,hN,hI,hv,hh,hx] with i hi hs hN hI hv hh hx
    obtain ⟨q,_,hq,hq'⟩ := finite_common (F i) univ (a i) (b i) (c i) (V.visit i) (W.visit i) hK hs hi
      (by simpa using hN.1) hN.2.1 hN.2.2 (fun q _ => subset_univ _) hI.1 hI.2
      (fun e he => (hv e he).1) (fun e he => (hv e he).2)
      (fun q _ r _ => hh q r) (fun q _ r _ => hx q r)
    exact ⟨q,hq,hq'⟩
  obtain ⟨q,hq⟩ := choose_along.mp hq
  refine ⟨q,G q,hq.mono (fun i hi => ⟨filter_subset ..,hi.2⟩),?_⟩
  intro e he
  have hc0 : ∀ᶠ i in U, e i ∈ F i ∧ V.visit i (b i (e i)) = V.visit i (q i) ∧
      W.visit i (c i (e i)) = V.visit i (q i) := he.mono fun i hi => mem_filter.mp hi
  have hL : ∀ᶠ i in U, D < (V.visit i (q i)).card := by
    filter_upwards [hn,hq] with i hi hl
    by_contra! small
    have h := Nat.mul_le_mul_left (2*K) small
    have hK' : 2*K ≤ (4*K)^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left D hK']
  refine ⟨(V.test _ _).mpr ?_,(recover_name V V hd q _ hL (hc0.mono fun i hi => hi.2.1.symm)).symm,
    (recover_name V W hd q _ hL (hc0.mono fun i hi => hi.2.2.symm)).symm⟩
  exact (hc0.and hv).mono fun i ⟨hi,hu⟩ => hi.2.1 ▸ (hu (e i) hi.1).1
end Transfer
end Erdos101.MotionCommon24
