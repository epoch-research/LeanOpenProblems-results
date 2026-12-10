import Submission.F96WallPower

/-!
# One more supported site: a finite peel and the two uses of a circle menu

`a` is free, `b` supported, `c` hidden. All subfamilies have the *original* mark
IDs. The imported growing-wall twin law and the global alternate trimming hypothesis
are not used. An additional support on `c`, if present, is never lost under restriction.
-/

noncomputable section
namespace Erdos104.F96SupportLift
open F96Cleanup F96Cleanup.Stars F96BadLabels F96KST F96Packet F96WallPower PinTable Finset
open Classical in
attribute [local instance] propDecidable

variable {E V ι : Type*} {D : Stars E} {K : ι → Set ℂ}

theorem peel_sites [DecidableEq V] (a : E → V) (K : ι → Set V) (u P : ℕ) (H : Finset E)
    (cap : ∀ i, (H.filter fun e => a e ∈ K i).card ≤ P) :
    ∃ R ⊆ H, ∃ m : ℕ,
      m*(u+1) + (R.image a).card ≤ (H.image a).card ∧
      H.card ≤ R.card + m*P ∧ ∀ i, ((R.image a).filter (· ∈ K i)).card ≤ u := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases clean : ∀ i, ((H.image a).filter (· ∈ K i)).card ≤ u
    · exact ⟨H,Subset.rfl,0,by simp,by simp,clean⟩
    obtain ⟨i,hi⟩ := not_forall.mp clean
    let S := H.filter fun e => a e ∉ K i
    have hstrict : S ⊂ H := by
      apply filter_ssubset.mpr
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((H.image a).filter (· ∈ K i)).card by omega)
      obtain ⟨hv,hK⟩ := mem_filter.mp hv
      obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      exact ⟨e,he,not_not.mpr hK⟩
    have ss : S ⊆ H := filter_subset ..
    obtain ⟨R,hR,m,sites,marks,thin⟩ := ih S hstrict (fun j =>
      (card_le_card (filter_subset_filter _ ss)).trans (cap j))
    have splitS := card_filter_add_card_filter_not (s := H.image a) (· ∈ K i)
    rw [filter_image (p := fun v => v ∉ K i)] at splitS
    change _ + (S.image a).card = _ at splitS
    have splitH := card_filter_add_card_filter_not (s := H) (fun e => a e ∈ K i)
    change _ + S.card = _ at splitH
    have pay := cap i
    refine ⟨R,hR.trans ss,m+1,?_,?_,thin⟩ <;> rw [Nat.add_mul,one_mul] <;> omega

theorem peel_cost [DecidableEq V] (a : E → V) (K : ι → Set V) (u P : ℕ) (H : Finset E)
    (cap : ∀ i, (H.filter fun e => a e ∈ K i).card ≤ P) :
    ∃ R ⊆ H, H.card ≤ R.card + (H.image a).card/(u+1)*P ∧
      ∀ i, ((R.image a).filter (· ∈ K i)).card ≤ u := by
  obtain ⟨R,sub,m,hs,hm,hthin⟩ := peel_sites a K u P H cap
  have bound : m*(u+1) ≤ (H.image a).card := (Nat.le_add_right ..).trans hs
  have div : m ≤ (H.image a).card/(u+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos u)).2 bound
  exact ⟨R,sub,hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ div) _),hthin⟩

abbrev At (D : Stars E) (e : E) (x q : ℂ) : Prop :=
  Genuine (split (D.a e)) (split (D.b e)) (split x) (split q)

def Cover (D : Stars E) (K : ι → Set ℂ) : Prop := ∀ z x : ℂ, x ≠ z → ∃ i, ∀ e ∈ D.es,
  D.c e = z → At D e z (D.q e) → At D e x (D.q' e) → D.a e ∈ K i

def Next (D : Stars E) (K : ι → Set ℂ) (C h : ℕ) : Prop := ∀ i (H : Finset E), H ⊆ D.es →
  ∀ N J : ℕ, 0 < J → C*(J+1)^h ≤ N → (H.image D.a).card ≤ N → (H.image D.b).card ≤ N →
  (H.image D.c).card ≤ N → (∀ e ∈ H, D.a e ∈ K i) → J*H.card ≤ N^2

def CircleMenu (D : Stars E) (d : ℕ) : Prop := ∃ B : ℂ → Finset ℂ, (∀ q, (B q).card ≤ d) ∧
  ∀ e ∈ D.es, ∀ q ∈ D.choices e, D.b e ∈ B q

theorem Next.peel {C h u N J : ℕ} (law : Next D K C h) {H : Finset E} (hH : H ⊆ D.es)
    (hJ : 0 < J) (scale : C*(J+1)^h ≤ N) (ha : (H.image D.a).card ≤ N)
    (hb : (H.image D.b).card ≤ N) (hc : (H.image D.c).card ≤ N) :
    ∃ R ⊆ H, H.card ≤ R.card + (H.image D.a).card/(u+1)*(N^2/J) ∧
      ∀ i, ((R.image D.a).filter (· ∈ K i)).card ≤ u := by
  apply peel_cost
  intro i
  let Y := H.filter fun e => D.a e ∈ K i
  have sub : Y ⊆ H := filter_subset ..
  have lim (f : E → ℂ) : (Y.image f).card ≤ (H.image f).card := card_le_card (image_subset_image sub)
  apply (Nat.le_div_iff_mul_le hJ).2
  rw [Nat.mul_comm]
  exact law i Y (sub.trans hH) N J hJ scale ((lim _).trans ha) ((lim _).trans hb) ((lim _).trans hc)
    (fun _ he => (mem_filter.mp he).2)

private theorem row_cap (A : Actual D) (z y : ℂ) :
    (fiber (D.row z) D.a y).card ≤ 2 ∧ (fiber (D.row z) D.b y).card ≤ 2 := by
  have cmp (f : E → ℂ) : fiber (D.row z) f y ⊆ D.es.filter (fun e => f e = y ∧ D.c e = z) := by
    intro e he
    obtain ⟨hr,hy⟩ := mem_fiber.mp he
    obtain ⟨he,hz⟩ := D.mem_row.mp hr
    exact mem_filter.mpr ⟨he,hy,hz⟩
  exact ⟨(card_le_card (cmp _)).trans (A.pair_caps y z).2.1,(card_le_card (cmp _)).trans (A.pair_caps y z).2.2⟩

private theorem union_card {I X : Type*} [DecidableEq X] (S : Finset I) (f : I → Finset X)
    (k : ℕ) (h : ∀ i ∈ S, (f i).card ≤ k) : (S.biUnion f).card ≤ S.card*k :=
  card_biUnion_le.trans (sum_le_card_nsmul S _ k h)

theorem CircleMenu.loads {d : ℕ} (menu : CircleMenu D d) (G : D.Certified) : D.Loads (2*d) := by
  classical
  obtain ⟨B,cap,hits⟩ := menu
  have A := Actual.of_certified G
  refine ⟨fun z y => (row_cap A z y).1,fun z y => (row_cap A z y).2,?_⟩
  intro z q
  let f (b : ℂ) := fiber (D.row z) D.b b
  have sub : fiber (D.row z) D.q' q ⊆ (B q).biUnion f := by
    intro e he
    obtain ⟨hr,hq⟩ := mem_fiber.mp he
    exact mem_biUnion.mpr ⟨D.b e,hits e (D.mem_row.mp hr).1 q (D.mem_choices.mpr (Or.inr hq.symm)),
      mem_fiber.mpr ⟨hr,rfl⟩⟩
  exact (card_le_card sub).trans ((union_card _ f 2 fun y _ => (row_cap A z y).2).trans
    ((Nat.mul_le_mul_right _ (cap q)).trans_eq (Nat.mul_comm ..)))

def arity (s T d : ℕ) : ℕ := s*((T+1)*(48*(2*d))+1)+1

theorem CircleMenu.commonCap {s T d : ℕ} (menu : CircleMenu D d) (G : D.Certified)
    (cert : Certificate s T) : CommonCap D (arity s T d) T := by
  obtain ⟨B,cap,hits⟩ := menu
  have A := Actual.of_certified G
  exact commonCap_of_circleMenu cert G (fun z a => (row_cap A z a).1)
    (fun a b => (A.pair_caps a b).1) (fun _ q => B q) (fun _ => cap) hits

theorem low_of_thin {R : Finset E} {u : ℕ} (G : D.Certified) (cover : Cover D K)
    (sub : R ⊆ D.es) (thin : ∀ i, ((R.image D.a).filter (· ∈ K i)).card ≤ u) (z : ℂ) :
    (D.restrict R).Low z (2*u+4) := by
  classical
  intro x hx
  obtain ⟨i,ci⟩ := cover z x hx
  let V := (R.image D.a).filter (· ∈ K i)
  let fa := fiber (D.row z) D.a
  let fb := fiber (D.row z) D.b
  have incl : hits (D.restrict R) z x ⊆ (fa x ∪ fb x) ∪ V.biUnion fa := by
    intro e he
    obtain ⟨hr,hz,hx'⟩ := mem_hits.mp he
    have hh := sub hr
    have hrow := D.mem_row.mpr ⟨hh,hz⟩
    by_cases ha : D.a e = x
    · exact mem_union_left _ (mem_union_left _ (mem_fiber.mpr ⟨hrow,ha⟩))
    by_cases hb : D.b e = x
    · exact mem_union_left _ (mem_union_right _ (mem_fiber.mpr ⟨hrow,hb⟩))
    have g := G.genuine e hh
    have alt := genuine_of_units (distinct_sites g).1 ha hb ((G.centers e hh _).2 (Or.inr rfl)) hx'
    have hc := ci e hh hz (hz ▸ g) alt
    exact mem_union_right _ (mem_biUnion.mpr ⟨D.a e,mem_filter.mpr ⟨mem_image_of_mem _ hr,hc⟩,
      mem_fiber.mpr ⟨hrow,rfl⟩⟩)
  have cap := row_cap (Actual.of_certified G) z
  have c1 : (fa x ∪ fb x).card ≤ 2+2 := (card_union_le ..).trans (Nat.add_le_add (cap x).1 (cap x).2)
  have c2 := (union_card V fa 2 (fun y _ => (cap y).1)).trans (Nat.mul_le_mul_right 2 (thin i))
  exact (card_le_card incl).trans ((card_union_le ..).trans ((Nat.add_le_add c1 c2).trans_eq (by ring)))

end Erdos104.F96SupportLift
end
