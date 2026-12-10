import Submission.F96Cleanup

/-! # Charging exceptional hidden labels to actual paired stars

A mark is always an element of `D.es`. A rival is a single physical point `x(c) ≠ c`,
not a point of an enlarged split incidence envelope. `Paired` records both full genuine
stars on the same marks, the matching on their used labels, and the opposite-center
identity. The only sparsity input is a cardinal bound on such *actual subfamilies*.
-/

namespace Erdos104.F96BadLabels

open F96Cleanup F96Cleanup.Stars PinTable Finset Function
open scoped ComplexConjugate
noncomputable section
open Classical in
attribute [local instance] propDecidable

variable {E : Type*} {D : Stars E}

structure Actual (D : Stars E) : Prop where
  genuine : ∀ e ∈ D.es, Genuine (split (D.a e)) (split (D.b e)) (split (D.c e)) (split (D.q e))
  opposite : ∀ e ∈ D.es, D.q' e = D.a e + D.b e - D.q e
  true_inj : Set.InjOn D.q D.es

def AltCap (D : Stars E) (M : ℕ) : Prop := ∀ p, (fiber D.es D.q' p).card ≤ M

structure Paired (D : Stars E) (H : Finset E) (x : ℂ → ℂ) : Prop where
  sub : H ⊆ D.es
  matched : Set.InjOn x (H.image D.c)
  moved : ∀ e ∈ H, x (D.c e) ≠ D.c e
  true_inj : Set.InjOn D.q H
  genuine : ∀ e ∈ H, Genuine (split (D.a e)) (split (D.b e)) (split (D.c e)) (split (D.q e))
  twin : ∀ e ∈ H, Genuine (split (D.a e)) (split (D.b e)) (split (x (D.c e))) (split (D.q' e))
  opposite : ∀ e ∈ H, D.q' e = D.a e + D.b e - D.q e
  distinct : ∀ e ∈ H, D.q e ≠ D.q' e

def TwinCap (D : Stars E) (T : ℕ) : Prop := ∀ H x, Paired D H x → H.card ≤ T

def InjTwinCap (D : Stars E) (T : ℕ) : Prop :=
  ∀ H x, Paired D H x → Set.InjOn D.q' H → H.card ≤ T

theorem Paired.mono {H K : Finset E} {x : ℂ → ℂ} (P : Paired D H x) (h : K ⊆ H) : Paired D K x :=
  ⟨h.trans P.sub, P.matched.mono (image_subset_image h), fun e he => P.moved e (h he),
    P.true_inj.mono h, fun e he => P.genuine e (h he), fun e he => P.twin e (h he),
    fun e he => P.opposite e (h he), fun e he => P.distinct e (h he)⟩

theorem genuine_of_units {a b c q : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Center (split a) (split b) (split q)) (hc : OnUnit (split q) (split c)) :
    Genuine (split a) (split b) (split c) (split q) := by
  refine ⟨h,hc,?_⟩
  have heq (v : ℂ) (hu : OnUnit (split q) (split v)) : (v-q)*(conj v-conj q) = 1 := hu.symm
  have iden : area (split a) (split b) (split c) * ((a-q)*(b-q)*(c-q)) =
      (b-a)*(c-a)*(c-b) := by
    dsimp [area,split]
    linear_combination ((c-b)*(b-q)*(c-q))*heq a h.1 + ((a-c)*(a-q)*(c-q))*heq b h.2 +
      ((b-a)*(a-q)*(b-q))*heq c hc
  intro hz
  rw [hz, zero_mul] at iden
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm) iden.symm

theorem Actual.of_dist
    (hne : ∀ e ∈ D.es, D.a e ≠ D.b e ∧ D.a e ≠ D.c e ∧ D.b e ≠ D.c e)
    (hd : ∀ e ∈ D.es, dist (D.q e) (D.a e) = 1 ∧ dist (D.q e) (D.b e) = 1 ∧
      dist (D.q e) (D.c e) = 1)
    (hop : ∀ e ∈ D.es, D.q' e = D.a e + D.b e - D.q e) (hi : Set.InjOn D.q D.es) : Actual D := by
  refine ⟨?_,hop,hi⟩
  intro e he
  obtain ⟨hab,hac,hbc⟩ := hne e he
  obtain ⟨ha,hb,hc⟩ := hd e he
  exact genuine_of_units hab hac hbc ⟨(onUnit_split_iff_dist ..).2 ha,(onUnit_split_iff_dist ..).2 hb⟩
    ((onUnit_split_iff_dist ..).2 hc)

theorem Actual.other (A : Actual D) {e : E} (he : e ∈ D.es) :
    Center (split (D.a e)) (split (D.b e)) (split (D.q' e)) := by
  obtain ⟨ha,hb⟩ := (A.genuine e he).1
  rw [A.opposite e he]
  constructor <;> simp only [OnUnit,split,map_sub,map_add] at *
  · linear_combination hb
  · linear_combination ha

theorem distinct_sites {a b c q : ℂ} (h : Genuine (split a) (split b) (split c) (split q)) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun he => h.2.2 ?_,fun he => h.2.2 ?_,fun he => h.2.2 ?_⟩
  all_goals rw [he]; simp [area, mul_comm]

theorem opposite_of_centers {a b q r : ℂ} (hab : a ≠ b) (hd : q ≠ r)
    (hq : Center (split a) (split b) (split q)) (hr : Center (split a) (split b) (split r)) :
    r = a+b-q := by
  have poly (v : ℂ) (h : Center (split a) (split b) (split v)) :
      (v-a)*(v-b)*(conj b-conj a)+(b-a) = 0 := by
    obtain ⟨ha,hb⟩ := h
    dsimp [OnUnit,split] at ha hb
    linear_combination (v-b)*ha-(v-a)*hb
  have hz : ((q-r)*(conj b-conj a))*(q+r-a-b) = 0 := by linear_combination poly q hq - poly r hr
  have hconj : conj b ≠ conj a := fun hh => hab (by simpa using congrArg conj hh.symm)
  have hsum := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (sub_ne_zero.mpr hd) (sub_ne_zero.mpr hconj))
  linear_combination hsum

theorem Actual.of_certified (G : D.Certified) : Actual D := by
  refine ⟨G.genuine,?_,G.actual_inj⟩
  intro e he
  exact opposite_of_centers (distinct_sites (G.genuine e he)).1 (G.distinct e he) (G.genuine e he).1
    ((G.centers e he _).2 (Or.inr rfl))

theorem Paired.six_bars {H : Finset E} {x : ℂ → ℂ} (P : Paired D H x) {e : E} (he : e ∈ H) :
    (dist (D.q e) (D.a e) = 1 ∧ dist (D.q e) (D.b e) = 1 ∧ dist (D.q e) (D.c e) = 1) ∧
    (dist (D.q' e) (D.a e) = 1 ∧ dist (D.q' e) (D.b e) = 1 ∧ dist (D.q' e) (x (D.c e)) = 1) := by
  simp only [← onUnit_split_iff_dist]
  have g := P.genuine e he; have t := P.twin e he
  exact ⟨⟨g.1.1,g.1.2,g.2.1⟩,⟨t.1.1,t.1.2,t.2.1⟩⟩

private theorem common_le_two {H : Finset E} {q : E → ℂ} {p r : ℂ} (hne : p ≠ r)
    (hi : Set.InjOn q H) (h : ∀ e ∈ H, OnUnit (split (q e)) (split p) ∧ OnUnit (split (q e)) (split r)) :
    H.card ≤ 2 := by
  apply (card_le_card_of_injOn (fun e => split (q e)) (t := meet (split p) (split r)) ?_ ?_).trans
    (card_meet_le ..)
  · intro e he
    exact mem_meet_of_onUnit (fun h => hne (congrArg Prod.fst h)) (h e he).1.symm (h e he).2.symm
  · intro i hi' j hj hh
    exact hi hi' hj (congrArg Prod.fst hh)

private theorem pair_load {s : Finset E} {f g q : E → ℂ} (hi : Set.InjOn q s)
    (h : ∀ e ∈ s, f e ≠ g e ∧ OnUnit (split (q e)) (split (f e)) ∧ OnUnit (split (q e)) (split (g e)))
    (u v : ℂ) : (s.filter fun e => f e = u ∧ g e = v).card ≤ 2 := by
  classical
  let H := s.filter fun e => f e = u ∧ g e = v
  change H.card ≤ 2
  rcases H.eq_empty_or_nonempty with hem | ⟨j,hj⟩
  · simp [hem]
  have row {e} (he : e ∈ H) := mem_filter.mp he
  apply common_le_two (p := u) (r := v) (q := q)
  · exact (row hj).2.1 ▸ (row hj).2.2 ▸ (h j (row hj).1).1
  · exact hi.mono (filter_subset ..)
  · intro e he
    rw [← (row he).2.1, ← (row he).2.2]
    exact (h e (row he).1).2

theorem Actual.pair_caps (A : Actual D) (u v : ℂ) :
    (D.es.filter fun e => D.a e = u ∧ D.b e = v).card ≤ 2 ∧
    (D.es.filter fun e => D.a e = u ∧ D.c e = v).card ≤ 2 ∧
    (D.es.filter fun e => D.b e = u ∧ D.c e = v).card ≤ 2 := by
  have g := A.genuine
  exact ⟨pair_load A.true_inj (fun e he => ⟨(distinct_sites (g e he)).1,(g e he).1⟩) u v,
    pair_load A.true_inj (fun e he => ⟨(distinct_sites (g e he)).2.1,(g e he).1.1,(g e he).2.1⟩) u v,
    pair_load A.true_inj (fun e he => ⟨(distinct_sites (g e he)).2.2,(g e he).1.2,(g e he).2.1⟩) u v⟩

theorem Actual.loads {M : ℕ} (A : Actual D) (hM : AltCap D M) : D.Loads M :=
  Loads.of_global (fun u v => (A.pair_caps u v).2.1) (fun u v => (A.pair_caps u v).2.2) hM

private theorem count_by {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (L : Finset β)
    (hm : Set.MapsTo f s L) {d : ℕ} (hf : ∀ v ∈ L, (fiber s f v).card ≤ d) : s.card ≤ L.card*d := by
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_le_card_nsmul L _ d
  intro v hv; convert! hf v hv using 2; ext e; simp

private theorem reps {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    ∃ r ⊆ s, Set.InjOn f r ∧ r.image f = s.image f :=
  exists_subset_injOn_image_eq_of_surjOn (f := f) (s : Set α) (s.image f) (by
    intro y hy; exact mem_image.mp hy)

private theorem fiber_mono {α β : Type*} {s r : Finset α} (h : r ⊆ s) (f : α → β) (v : β) :
    fiber r f v ⊆ fiber s f v := fun _ he => mem_fiber.mpr ⟨h (mem_fiber.mp he).1,(mem_fiber.mp he).2⟩

theorem Actual.on_subset (A : Actual D) {S : Finset E} (hS : S ⊆ D.es) : Actual {D with es := S} :=
  ⟨fun e he => A.genuine e (hS he),fun e he => A.opposite e (hS he),A.true_inj.mono hS⟩

theorem AltCap.on_subset {M : ℕ} (hM : AltCap D M) {S : Finset E} (hS : S ⊆ D.es) : AltCap {D with es := S} M :=
  fun r => (card_le_card (fiber_mono hS D.q' r)).trans (hM r)

theorem TwinCap.of_injective {M T : ℕ} (hM : AltCap D M) (cap : InjTwinCap D T) : TwinCap D (M*T) := by
  classical
  intro H x P
  obtain ⟨K,hs,hi,himg⟩ := reps H D.q'
  have heq := (card_image_of_injOn hi).symm.trans (congrArg card himg)
  calc
    H.card ≤ (H.image D.q').card*M := count_by H D.q' _ (fun _ he => mem_image_of_mem _ he)
      (fun v _ => (card_le_card (fiber_mono P.sub _ _)).trans (hM v))
    _ = M*K.card := by rw [← heq,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (cap K x (P.mono hs) hi)

def hits (D : Stars E) (z p : ℂ) := (D.row z).filter (fun e => OnUnit (split (D.q' e)) (split p))

@[simp] theorem mem_hits {z p : ℂ} {e : E} : e ∈ hits D z p ↔
    e ∈ D.es ∧ D.c e = z ∧ OnUnit (split (D.q' e)) (split p) := by simp [hits, and_assoc]

def badLabels (D : Stars E) (t : ℕ) := D.labels.filter fun z => ∃ p : ℂ, p ≠ z ∧ t ≤ (hits D z p).card

@[simp] theorem mem_badLabels {z : ℂ} {t : ℕ} : z ∈ badLabels D t ↔ z ∈ D.labels ∧
    ∃ p : ℂ, p ≠ z ∧ t ≤ (hits D z p).card := mem_filter

theorem badLabels_succ (D : Stars E) (t : ℕ) : badLabels D (t+1) = D.exceptional t := by
  ext z; simp only [mem_badLabels, mem_exceptional, Nat.succ_le_iff]; rfl

theorem fixed_hits_le {M : ℕ} (A : Actual D) (hM : AltCap D M) (p : ℂ) :
    (D.es.filter fun e => OnUnit (split (D.q' e)) (split p)).card ≤
      (D.es.image D.a).card*(2*M) + D.labels.card*2 := by
  classical
  let S := D.es.filter fun e => OnUnit (split (D.q' e)) (split p)
  have hit {e} (he : e ∈ S) := mem_filter.mp he
  let N := S.filter fun e => D.a e ≠ p
  let Y := S.filter fun e => D.a e = p
  have narrow {e} (he : e ∈ N) := mem_filter.mp he
  have wide {e} (he : e ∈ Y) := mem_filter.mp he
  have hN : N.card ≤ (D.es.image D.a).card*(2*M) := by
    apply count_by N D.a _ (fun _ he => mem_image_of_mem _ (hit (narrow he).1).1)
    intro v _
    let L := (meet (split p) (split v)).image Prod.fst
    have bound : L.card ≤ 2 := card_image_le.trans (card_meet_le ..)
    apply (count_by (fiber N D.a v) D.q' L ?_ ?_).trans (Nat.mul_le_mul_right M bound)
    · intro e he
      obtain ⟨hn,hv⟩ := mem_fiber.mp he
      obtain ⟨hs,hne⟩ := narrow hn
      obtain ⟨he,hp⟩ := hit hs
      subst v
      exact mem_image_of_mem Prod.fst (mem_meet_of_onUnit
        (fun hh => hne (congrArg Prod.fst hh).symm) hp.symm (A.other (hit hs).1).1.symm)
    · intro r _
      apply (card_le_card (fiber_mono (s := D.es) ?_ D.q' r)).trans (hM r)
      intro e he
      exact (hit (narrow (mem_fiber.mp he).1).1).1
  have hY : Y.card ≤ D.labels.card*2 := by
    apply count_by Y D.c _ (fun _ he => mem_image_of_mem _ (hit (wide he).1).1)
    intro z _
    apply (card_le_card ?_).trans (A.pair_caps p z).2.1
    intro e he
    obtain ⟨hy,hz⟩ := mem_fiber.mp he
    exact mem_filter.mpr ⟨(hit (wide hy).1).1,(wide hy).2,hz⟩
  have hs : Y.card + N.card = S.card := card_filter_add_card_filter_not _
  change S.card ≤ _
  omega

def rivalBudget (D : Stars E) (M : ℕ) := (D.es.image D.a).card*(2*M) + D.labels.card*2

theorem rivalBudget_le {M n : ℕ} (ha : (D.es.image D.a).card ≤ n) (hc : D.labels.card ≤ n) :
    rivalBudget D M ≤ 2*(M+1)*n := calc
  _ ≤ n*(2*M) + n*2 := Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hc)
  _ = _ := by ring

private theorem disjoint_row_sum {α : Type*} [DecidableEq E] (R : Finset α) (f : α → Finset E)
    (c : E → α) (hc : ∀ z ∈ R, ∀ e ∈ f z, c e = z) : (R.biUnion f).card = ∑ z ∈ R, (f z).card := by
  apply card_biUnion
  intro z hz w hw hzw
  exact disjoint_left.mpr fun e he he' => hzw ((hc z hz e he).symm.trans (hc w hw e he'))

theorem same_rival_sum {M : ℕ} (A : Actual D) (hM : AltCap D M) (B : Finset ℂ) (x : ℂ → ℂ) (p : ℂ) :
    (∑ z ∈ fiber B x p, (hits D z (x z)).card) ≤ rivalBudget D M := by
  classical
  rw [← disjoint_row_sum (fiber B x p) _ D.c (fun _ _ _ he => (mem_hits.mp he).2.1)]
  apply (card_le_card ?_).trans (fixed_hits_le A hM p)
  intro e he
  obtain ⟨z,hz,he⟩ := mem_biUnion.mp he
  obtain ⟨hin,_,hunit⟩ := mem_hits.mp he
  rw [(mem_fiber.mp hz).2] at hunit
  exact mem_filter.mpr ⟨hin,hunit⟩

theorem same_rival_count {M t : ℕ} (A : Actual D) (hM : AltCap D M) {B : Finset ℂ} {x : ℂ → ℂ}
    (rich : ∀ z ∈ B, t ≤ (hits D z (x z)).card) (p : ℂ) :
    (fiber B x p).card*t ≤ rivalBudget D M :=
  (card_nsmul_le_sum (fiber B x p) _ t (fun z hz => rich z (mem_fiber.mp hz).1)).trans
    (same_rival_sum A hM B x p)

theorem exists_matching {M t : ℕ} (A : Actual D) (hM : AltCap D M) {B : Finset ℂ} {x : ℂ → ℂ}
    (rich : ∀ z ∈ B, t ≤ (hits D z (x z)).card) :
    ∃ R ⊆ B, Set.InjOn x R ∧ R.image x = B.image x ∧ B.card*t ≤ R.card*rivalBudget D M := by
  classical
  obtain ⟨R,hR,hi,himg⟩ := reps B x
  refine ⟨R,hR,hi,himg,?_⟩
  have eqcard := (card_image_of_injOn hi).symm.trans (congrArg card himg)
  rw [eqcard]
  calc
    _ = ∑ p ∈ B.image x, (fiber B x p).card*t := by
      rw [← sum_mul]; congr 1; exact card_eq_sum_card_image x B
    _ ≤ _ := sum_le_card_nsmul _ _ _ (fun p _ => same_rival_count A hM rich p)

def clean (D : Stars E) (z p : ℂ) := (hits D z p).filter fun e =>
  D.a e ≠ p ∧ D.b e ≠ p ∧ D.q e ≠ D.q' e

theorem hits_le_clean_add {z p : ℂ} (A : Actual D) (hp : p ≠ z) :
    (hits D z p).card ≤ (clean D z p).card + 6 := by
  classical
  let U := D.es.filter fun e => D.a e = p ∧ D.c e = z
  let V := D.es.filter fun e => D.b e = p ∧ D.c e = z
  let J := (hits D z p).filter (fun e => D.q e = D.q' e)
  have jmem {e} (he : e ∈ J) := mem_filter.mp he
  have hJ : J.card ≤ 2 := by
    apply common_le_two (q := D.q) hp (A.true_inj.mono (fun _ he => (mem_hits.mp (jmem he).1).1))
    intro e he
    obtain ⟨hh,hd⟩ := jmem he
    obtain ⟨he,hz,hp'⟩ := mem_hits.mp hh
    exact ⟨hd ▸ hp', hz ▸ (A.genuine e he).2.1⟩
  have hUV := (A.pair_caps p z).2
  have hU : U.card ≤ 2 := hUV.1
  have hV : V.card ≤ 2 := hUV.2
  have sub : hits D z p ⊆ clean D z p ∪ (U ∪ (V ∪ J)) := by
    intro e he
    obtain ⟨hs,hz,_⟩ := mem_hits.mp he
    by_cases ha : D.a e = p
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hs,ha,hz⟩))
    by_cases hb : D.b e = p
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hs,hb,hz⟩)))
    by_cases hq : D.q e = D.q' e
    · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨he,hq⟩)))
    exact mem_union_left _ (mem_filter.mpr ⟨he,ha,hb,hq⟩)
  have := (card_le_card sub).trans (card_union_le ..)
  have := card_union_le U (V ∪ J); have := card_union_le V J
  omega

def pairedHits (D : Stars E) (R : Finset ℂ) (x : ℂ → ℂ) : Finset E := by
  classical exact R.biUnion (fun z => clean D z (x z))

theorem mem_pairedHits {R : Finset ℂ} {x : ℂ → ℂ} {e : E} : e ∈ pairedHits D R x ↔
    D.c e ∈ R ∧ e ∈ clean D (D.c e) (x (D.c e)) := by
  classical
  constructor
  · intro he
    obtain ⟨z,hz,he⟩ := mem_biUnion.mp he
    have eq := (mem_hits.mp (mem_filter.mp he).1).2.1
    exact eq.symm ▸ ⟨hz,he⟩
  · rintro ⟨hr,he⟩; exact mem_biUnion.mpr ⟨_,hr,he⟩

theorem paired_on (A : Actual D) {R : Finset ℂ} {x : ℂ → ℂ} (hi : Set.InjOn x R)
    (hd : ∀ z ∈ R, x z ≠ z) : Paired D (pairedHits D R x) x := by
  have vs {e} (he : e ∈ pairedHits D R x) := (mem_pairedHits.mp he).1
  have cl {e} (he : e ∈ pairedHits D R x) := mem_filter.mp (mem_pairedHits.mp he).2
  have hs : pairedHits D R x ⊆ D.es := fun _ he => (mem_hits.mp (cl he).1).1
  refine ⟨hs,hi.mono ?_,fun e he => hd (D.c e) (vs he), A.true_inj.mono hs, fun e he => A.genuine e (hs he),
    ?_,fun e he => A.opposite e (hs he),fun _ he => (cl he).2.2.2⟩
  · intro z hz; obtain ⟨e,hm,heq⟩ := mem_image.mp hz; exact heq ▸ vs hm
  · intro e he
    exact genuine_of_units (distinct_sites (A.genuine e (hs he))).1 (cl he).2.1 (cl he).2.2.1
      (A.other (hs he)) (mem_hits.mp (cl he).1).2.2

theorem pairedHits_count {t : ℕ} (A : Actual D) {R : Finset ℂ} {x : ℂ → ℂ}
    (hd : ∀ z ∈ R, x z ≠ z) (rich : ∀ z ∈ R, t ≤ (hits D z (x z)).card) :
    R.card*t ≤ (pairedHits D R x).card + 6*R.card := by
  classical
  calc
    _ ≤ ∑ z ∈ R, ((clean D z (x z)).card + 6) := card_nsmul_le_sum R _ t fun z hz =>
      (rich z hz).trans (hits_le_clean_add A (hd z hz))
    _ = _ := by
      rw [sum_add_distrib, pairedHits, disjoint_row_sum R (fun z => clean D z (x z)) D.c
        (fun _ _ _ he => (mem_hits.mp (mem_filter.mp he).1).2.1)]
      simp [mul_comm]

theorem charge_chosen {M t T : ℕ} (A : Actual D) (hM : AltCap D M) (cap : TwinCap D T)
    {B : Finset ℂ} {x : ℂ → ℂ} (hd : ∀ z ∈ B, x z ≠ z) (rich : ∀ z ∈ B, t ≤ (hits D z (x z)).card) :
    B.card*t*(t-6) ≤ rivalBudget D M*T ∧ B.card*t^2 ≤ rivalBudget D M*(T+6*B.card) := by
  obtain ⟨R,hR,hi,_,hB⟩ := exists_matching A hM rich
  have hr := fun z (hz : z ∈ R) => hd z (hR hz)
  have hC := cap _ _ (paired_on A hi hr)
  have hRT := (pairedHits_count A hr (fun z hz => rich z (hR hz))).trans (Nat.add_le_add_right hC _)
  have ht : R.card*(t-6) ≤ T := by
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add, mul_comm _ 6]; exact hRT
  constructor
  · calc
      _ ≤ (R.card*rivalBudget D M)*(t-6) := Nat.mul_le_mul_right _ hB
      _ = rivalBudget D M*(R.card*(t-6)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  · calc
      _ = B.card*t*t := by ring
      _ ≤ R.card*rivalBudget D M*t := Nat.mul_le_mul_right _ hB
      _ = rivalBudget D M*(R.card*t) := by ac_rfl
      _ ≤ rivalBudget D M*(T+6*R.card) := Nat.mul_le_mul_left _ hRT
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (card_le_card hR)) _)

theorem badLabels_charge {M t T : ℕ} (A : Actual D) (hM : AltCap D M) (cap : TwinCap D T) :
    (badLabels D t).card*t*(t-6) ≤ rivalBudget D M*T ∧
    (badLabels D t).card*t^2 ≤ rivalBudget D M*(T+6*(badLabels D t).card) := by
  choose! x hd hr using (fun z (hz : z ∈ badLabels D t) => (mem_badLabels.mp hz).2)
  exact charge_chosen A hM cap hd hr

theorem badLabels_square {M t T n : ℕ} (A : Actual D) (hM : AltCap D M) (cap : TwinCap D T)
    (ha : (D.es.image D.a).card ≤ n) (hc : D.labels.card ≤ n) (ht : 12 ≤ t) :
    (badLabels D t).card*t^2 ≤ 4*(M+1)*n*T := calc
  _ = (badLabels D t).card*t*t := by ring
  _ ≤ (badLabels D t).card*t*(2*(t-6)) := Nat.mul_le_mul_left _ (by omega)
  _ = 2*((badLabels D t).card*t*(t-6)) := by ring
  _ ≤ 2*(2*(M+1)*n*T) := Nat.mul_le_mul_left 2 ((badLabels_charge A hM cap).1.trans
    (Nat.mul_le_mul_right _ (rivalBudget_le ha hc)))
  _ = _ := by ring

open Filter Asymptotics

end
end Erdos104.F96BadLabels
