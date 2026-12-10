import Submission.CircleJacobian

/-! # Diametric deletion and ordinary proper core extraction

The initial stars may include marked diameters. An elementary bipartite
pair count bounds all their marks before taking the positive-degree core.
-/

noncomputable section
namespace Erdos104.SnapshotCore
open Finset CircleJacobian

/-- A finite `K₂,t` bound in a form admitting repeated records on each role. -/
theorem pair_mass {I J : Type*} [Fintype I] [Fintype J] (g : I → J → Prop)
    [∀ i j, Decidable (g i j)] (K : ℕ)
    (cap : ∀ j k, j≠k → (univ.filter (fun i => g i j ∧ g i k)).card ≤ K) :
    (∑ i, (univ.filter (g i)).card)^2 ≤ Fintype.card I *
      (Fintype.card J * (Fintype.card I + K*Fintype.card J)) := by
  classical
  let h (i:I) (j:J) : ℕ := if g i j then 1 else 0
  have hrow (i : I) : ∑ j, h i j = (univ.filter (g i)).card := by simp [h]
  have hinner (j k : J) : ∑ i,h i j*h i k ≤ (if j=k then Fintype.card I else 0) + K := by
    by_cases hj : j=k
    · have h1 : (∑ i,h i j*h i k) ≤ ∑ _i:I, 1 := sum_le_sum fun i _ => by
        simp only [h]; split_ifs <;> norm_num
      simp [hj] at h1 ⊢; omega
    · simp only [if_neg hj,zero_add]; refine le_trans ?_ (cap j k hj)
      calc
        _ ≤ ∑ i : I, if g i j ∧ g i k then 1 else 0 :=
          sum_le_sum fun i _ => by unfold h; split_ifs <;> simp_all
        _ = _ := by simp
  rw [← funext hrow]
  apply (sq_sum_le_card_mul_sum_sq (f:=fun i => ∑ j,h i j) (s:=univ)).trans
  rw [card_univ]; apply Nat.mul_le_mul_left
  calc
    ∑ i, (∑ j,h i j)^2 = ∑ j,∑ k,∑ i,h i j*h i k := by
      simp_rw [sq (∑ _,_),sum_mul,mul_sum]
      rw [sum_comm (f:=fun i j => ∑ k,h i j*h i k)]
      apply sum_congr rfl; intros; exact sum_comm
    _ ≤ ∑ j,∑ k,((if j=k then Fintype.card I else 0)+K) := sum_le_sum fun j _ => sum_le_sum fun k _ => hinner j k
    _ = _ := by simp [sum_add_distrib,mul_comm]


/-- A finite proper snapshot before excluding diameter rows. -/
structure Shot (E I : Type*) where
  p : I → Pt ℝ
  o : E → Pt ℝ
  idx : E → Fin 3 → I
  pi : Function.Injective p
  oi : Function.Injective o
  ii : ∀ e, Function.Injective (idx e)
  hit : ∀ e j, norm2 (p (idx e j) - o e) = 1

private def half (p : Pt ℝ) : Pt ℝ := (p.1/2,p.2/2)
private lemma half_inj : Function.Injective half := by
  rintro a b h; have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h
  apply Prod.ext <;> dsimp [half] at e1 e2 ⊢ <;> linarith

lemma hit_pair_cap {I J : Type*} [Fintype I] (p : I → Pt ℝ) (hp : Function.Injective p)
    (a : J → Pt ℝ) (ha : Function.Injective a) (j k : J) (hjk : j≠k) :
    (univ.filter (fun i => norm2 (a j - p i)=1 ∧ norm2 (a k - p i)=1)).card ≤ 2 := by
  classical
  let T := univ.filter (fun i => norm2 (a j - p i)=1 ∧ norm2 (a k - p i)=1)
  change T.card ≤ 2
  by_cases h : T.Nonempty
  · obtain ⟨e,he⟩ := h
    have hx := (mem_filter.mp he).2
    apply (card_le_card_of_injOn p (t := {p e,a j+a k-p e}) ?_ hp.injOn).trans
      (card_insert_le _ _ |>.trans (by simp))
    intro f hf; have hy := (mem_filter.mp hf).2
    simpa using (centers_eq_or_reflected (ha.ne hjk) hx.1 hx.2 hy.1 hy.2).imp_left Eq.symm
  · simp [not_nonempty_iff_eq_empty.mp h]

namespace Shot
variable {I E : Type*} [Fintype E] [Fintype I] (s : Shot E I)

def good (e : E) : Prop := ∀ j k, j≠k → s.p (s.idx e j)-s.o e ≠ -(s.p (s.idx e k)-s.o e)

instance (e : E) : Decidable (s.good e) := by classical exact Classical.propDecidable _

/-- There are `O(n^(3/2))` rows with at least one pair of opposite spokes,
including all multiplicities among the chosen marked pairs. -/
theorem bad_sq : (univ.filter (fun e => ¬s.good e)).card^2 ≤ 3*(Fintype.card I)^3 := by
  classical
  let H (j i : I) := norm2 (half (s.p i)-half (s.p j))=1
  let bad := univ.filter (fun e => ¬s.good e)
  have choosepair (x : bad) : ∃ a b : Fin 3, s.p (s.idx x.1 a)-s.o x.1 = -(s.p (s.idx x.1 b)-s.o x.1) := by
    have hx := (mem_filter.mp x.2).2; change ¬∀ j k, j≠k → _ ≠ _ at hx
    push Not at hx; obtain ⟨a,b,_,hb⟩ := hx; exact ⟨a,b,hb⟩
  choose a b hab using choosepair
  let A (e : bad) := s.idx e (a e); let B (e : bad) := s.idx e (b e)
  have hmid (e : bad) : half (s.p (A e)) + half (s.p (B e))=s.o e := by
    have h1 := congrArg Prod.fst (hab e); have h2 := congrArg Prod.snd (hab e)
    apply Prod.ext <;> dsimp [A,B,half] at * <;> linarith
  have hh (e : bad) : H (A e) (B e) := by
    have h := s.hit e (b e)
    rw [← hmid e] at h
    dsimp [H,half,norm2,A,B] at *; linear_combination h
  let pairs := univ.filter (fun t : I×I => H t.1 t.2)
  have hcount : bad.card ≤ pairs.card := by
    rw [← Fintype.card_coe,← card_univ]
    apply card_le_card_of_injOn (fun e : bad => (A e,B e)) (fun e _ => mem_filter.mpr ⟨mem_univ _,hh _⟩)
    intro e _ f _ ef
    apply Subtype.ext; apply s.oi
    rw [← hmid e,← hmid f,(Prod.mk.inj ef).1,(Prod.mk.inj ef).2]
  have hpairs : pairs.card = ∑ i, (univ.filter (H i)).card := by
    calc
      _ = ∑ t:I×I, if H t.1 t.2 then 1 else 0 := by simp [pairs]
      _ = _ := by rw [Fintype.sum_prod_type]; simp
  have hK := pair_mass H 2 (fun j k hj => hit_pair_cap (half ∘ s.p) (half_inj.comp s.pi)
    (half ∘ s.p) (half_inj.comp s.pi) j k hj)
  change bad.card^2 ≤ _; rw [hpairs] at hcount
  exact (Nat.pow_le_pow_left hcount 2).trans (hK.trans (by nlinarith))
end Shot

section Peeling
variable {E I : Type*} [DecidableEq I]

def induced (H : Finset E) (sites : E → Finset I) (U : Finset I) :=
  H.filter (fun e => sites e ⊆ U)

theorem dense_core (H : Finset E) (sites : E → Finset I) (U₀ : Finset I) (d : ℕ) :
    ∃ U ⊆ U₀, (induced H sites U₀).card + d*U.card ≤ (induced H sites U).card + d*U₀.card ∧
      ∀ i∈U, d ≤ ((induced H sites U).filter (fun e => i∈sites e)).card := by
  classical
  let w (U : Finset I) : ℤ := (induced H sites U).card - (d:ℤ)*U.card
  obtain ⟨U,hU,hw⟩ := exists_max_image U₀.powerset w ⟨U₀,mem_powerset.mpr (Subset.rfl)⟩
  have hs := mem_powerset.mp hU
  have h0 := hw U₀ (by simp)
  refine ⟨U,hs,?_,?_⟩
  · dsimp [w] at h0; zify; linarith
  · intro i hi
    have he := hw (U.erase i) (mem_powerset.mpr ((erase_subset _ _).trans hs))
    have heq : induced H sites (U.erase i) = (induced H sites U).filter (fun e => i∉sites e) := by
      ext e; simp only [induced,mem_filter,subset_erase]; tauto
    have hcard := card_filter_add_card_filter_not (s:=induced H sites U) (fun e => i∈sites e)
    have hu := card_erase_add_one hi
    dsimp [w] at he; rw [heq] at he
    zify at hu hcard ⊢; rw [← hu] at he; linarith
end Peeling

namespace Shot
variable {I E : Type*} [Fintype E] [Fintype I] (s : Shot E I)

def sites (e : E) : Finset I := by classical exact univ.image (s.idx e)
def fan (i : I) : Finset E := by classical exact univ.filter (fun e => i∈s.sites e)
def cleanRows := univ.filter s.good

omit [Fintype E] [Fintype I] in
lemma mem_sites {e : E} {i : I} : i∈s.sites e ↔ ∃ j, s.idx e j=i := by classical simp [sites]
omit [Fintype I] in
lemma mem_fan {e : E} {i : I} : e∈s.fan i ↔ i∈s.sites e := by classical simp [fan]

omit [Fintype E] [Fintype I] in
lemma unit_of_mem {e : E} {i : I} (h : i∈s.sites e) : norm2 (s.p i-s.o e)=1 := by
  obtain ⟨j,rfl⟩ := s.mem_sites.mp h; exact s.hit e j

omit [Fintype I] in
lemma codegree [DecidableEq E] {i j : I} (h : i≠j) : (s.fan i ∩ s.fan j).card ≤ 2 := by
  classical
  exact (card_le_card (t:=univ.filter (fun e => norm2 (s.p i-s.o e)=1 ∧ norm2 (s.p j-s.o e)=1))
    (fun e he => mem_filter.mpr ⟨mem_univ _,s.unit_of_mem (s.mem_fan.mp (mem_inter.mp he).1),
       s.unit_of_mem (s.mem_fan.mp (mem_inter.mp he).2)⟩)).trans (hit_pair_cap s.o s.oi s.p s.pi i j h)

lemma fan_bound (i : I) : (s.fan i).card ≤ 2*Fintype.card I := by
  classical
  let F (j : I) := if i=j then ∅ else s.fan i ∩ s.fan j
  have h (j : I) : (F j).card ≤ 2 := by
    by_cases hij : i=j
    · simp [F,hij]
    · simpa [F,hij] using s.codegree hij
  have cover : s.fan i ⊆ univ.biUnion F := by
    intro e he; obtain ⟨j,hj⟩ := s.mem_sites.mp (s.mem_fan.mp he)
    have hn : i ≠ s.idx e (j+1) := hj ▸ (s.ii e).ne (by fin_cases j <;> decide)
    refine mem_biUnion.mpr ⟨_,mem_univ (s.idx e (j+1)),?_⟩
    simp only [F,if_neg hn,mem_inter] at *
    exact ⟨he,s.mem_fan.mpr (s.mem_sites.mpr ⟨_,rfl⟩)⟩
  exact (card_le_card cover).trans (card_biUnion_le.trans ((sum_le_sum fun j _ => h j).trans (by simp [mul_comm])))

/-- Discard a listed set of exceptional sites *first*, together with all
rows containing a diameter. Low-degree peeling inside the remaining data
then costs at most `d` per site. -/
theorem peel (bright : Finset I) (d : ℕ) [DecidableEq I] :
    ∃ U : Finset I, Disjoint U bright ∧
      Fintype.card E ≤ (induced s.cleanRows s.sites U).card + d*Fintype.card I +
        2*Fintype.card I * bright.card + (univ.filter (fun e => ¬s.good e)).card ∧
      ∀ i∈U, d ≤ ((induced s.cleanRows s.sites U).filter (fun e => i∈s.sites e)).card := by
  classical
  let L := univ \ bright
  let H := s.cleanRows
  obtain ⟨U,hus,h0,h1⟩ := dense_core H s.sites L d
  refine ⟨U,disjoint_left.mpr (fun i hi => (mem_sdiff.mp (hus hi)).2),?_,h1⟩
  have miss : H \ induced H s.sites L ⊆ bright.biUnion s.fan := by
    intro e he; obtain ⟨hm,hn⟩ := mem_sdiff.mp he
    have hsub : ¬s.sites e ⊆ L := by intro hs; exact hn (mem_filter.mpr ⟨hm,hs⟩)
    obtain ⟨i,hi,hni⟩ := not_subset.mp hsub
    refine mem_biUnion.mpr ⟨i,?_,s.mem_fan.mpr hi⟩
    by_contra hnot; exact hni (mem_sdiff.mpr ⟨mem_univ i,hnot⟩)
  have hmiss : (H \ induced H s.sites L).card ≤ 2*Fintype.card I*bright.card :=
    (card_le_card miss).trans (card_biUnion_le.trans ((sum_le_sum (fun i _ => s.fan_bound i)).trans (by simp [mul_comm])))
  have hdiam : H.card+(univ.filter (fun e => ¬s.good e)).card=Fintype.card E := card_filter_add_card_filter_not _
  have subH : induced H s.sites L ⊆ H := filter_subset ..
  have hc := card_sdiff_add_card_eq_card subH
  have hd := Nat.mul_le_mul_left d (card_le_univ L)
  change _ ≤ (induced H s.sites U).card + _ + _ + _
  omega

/-- The two partners of the owner at slot `j` and their other common center. -/
def altAt (e : E) (j : Fin 3) := s.p (s.idx e (j+1)) + s.p (s.idx e (j+2)) - s.o e

def slot (i : I) (e : E) : Fin 3 := by
  classical exact if h : ∃ j, s.idx e j = i then h.choose else 0

omit [Fintype E] [Fintype I] in
lemma at_slot (e : E) (j : Fin 3) : s.slot (s.idx e j) e = j := by
  classical
  have h : ∃ v, s.idx e v = s.idx e j := ⟨j,rfl⟩
  simp only [slot,dif_pos h]; exact s.ii e h.choose_spec

omit [Fintype E] [Fintype I] in
lemma idx_slot {e : E} {i : I} (h : i∈s.sites e) : s.idx e (s.slot i e)=i := by
  obtain ⟨j,rfl⟩ := s.mem_sites.mp h; simp [s.at_slot]

def alt (i : I) (e : E) := s.altAt e (s.slot i e)

omit [Fintype E] [Fintype I] in
/-- Every marked row is a folded circle witness with its partner-center alternate. -/
lemma altHit (e : E) (j : Fin 3) : norm2 (s.p (s.idx e (j+1))-s.altAt e j)=1 ∧
    norm2 (s.p (s.idx e (j+2))-s.altAt e j)=1 := by
  unfold altAt; have h₁ := s.hit e (j+1); have h₂ := s.hit e (j+2)
  constructor <;> dsimp [norm2] at * <;> first | linear_combination h₁ | linear_combination h₂

omit [Fintype E] [Fintype I] in
lemma alt_ne {e : E} (h : s.good e) (j : Fin 3) : s.altAt e j ≠ s.o e := by
  intro he; apply h (j+1) (j+2) (by fin_cases j <;> decide)
  have h1 := congrArg Prod.fst he; have h2 := congrArg Prod.snd he
  apply Prod.ext <;> dsimp [altAt] at h1 h2 ⊢ <;> linarith

/-- Exceptional witnesses touching a unit circle about `g`, counted with their row labels. -/
def folded (i : I) (g : Pt ℝ) : Finset E := by
  classical exact (s.fan i).filter (fun e => s.good e ∧ norm2 (g-s.alt i e)=1)

def bright (B : ℕ) : Finset I := by
  classical exact univ.filter (fun i => ∃ g : Pt ℝ, g≠s.p i ∧ B<(s.folded i g).card)

lemma mem_bright {B : ℕ} {i : I} : i∈s.bright B ↔ ∃ g : Pt ℝ, g≠s.p i ∧ B<(s.folded i g).card := by
  classical simp [bright]

omit [Fintype I] in
/-- Excluding marked partners at the ghost costs at most two rows per owner. -/
lemma avoid_ghost {i : I} {g : Pt ℝ} (hg : g≠s.p i) :
    (s.folded i g).card ≤ ((s.folded i g).filter (fun e => ∀ v, g≠s.p (s.idx e v))).card + 2 := by
  classical
  let T := s.folded i g
  let bad := T.filter (fun e => ¬ ∀ v, g≠s.p (s.idx e v))
  have hbad : bad.card ≤ 2 := by
    by_cases h : ∃ k, g=s.p k
    · obtain ⟨k,rfl⟩ := h
      apply (card_le_card (t:=s.fan i ∩ s.fan k) ?_).trans (s.codegree (fun he => hg (he ▸ rfl)))
      intro e he; obtain ⟨he,hno⟩ := mem_filter.mp he
      push Not at hno
      obtain ⟨v,hv⟩ := hno
      exact mem_inter.mpr ⟨(mem_filter.mp he).1,s.mem_fan.mpr (s.mem_sites.mpr ⟨v,(s.pi hv).symm⟩)⟩
    · suffices bad=∅ by simp [this]
      apply eq_empty_iff_forall_notMem.mpr
      intro e he; exact (mem_filter.mp he).2 (fun v hv => h ⟨_,hv⟩)
  have h := T.card_filter_add_card_filter_not (fun e => ∀ v, g≠s.p (s.idx e v))
  change T.card ≤ (T.filter (fun e => ∀ v, g≠s.p (s.idx e v))).card + 2
  change (T.filter _).card + bad.card = _ at h
  omega

/-- One fixed owner slot, unary ghost map and genuine distinct center roster. -/
def foldedFlag (g : I → Pt ℝ) (j : Fin 3) (e : E) : Prop :=
  s.good e ∧ (∀ v, g (s.idx e j) ≠ s.p (s.idx e v)) ∧ norm2 (g (s.idx e j)-s.altAt e j)=1

theorem many_folded (B : ℕ) : ∃ (g : I → Pt ℝ) (v : Fin 3) (T : Finset E),
    (s.bright B).card*(B-1) ≤ 3*T.card ∧ ∀ e∈T, s.foldedFlag g v e := by
  classical
  have hex (i : s.bright B) := s.mem_bright.mp i.2
  choose f hf hc using hex
  let g (i : I) : Pt ℝ := if h : i∈s.bright B then f ⟨i,h⟩ else s.p i
  let M (i : I) := (s.folded i (g i)).filter (fun e => ∀ v, g i≠s.p (s.idx e v))
  have hcard (i : I) (hi : i∈s.bright B) : B-1 ≤ (M i).card := by
    have he : g i = f ⟨i,hi⟩ := dif_pos hi
    have h := s.avoid_ghost (hf ⟨i,hi⟩); have h' := hc ⟨i,hi⟩
    simp only [M,he]; dsimp only at h h'; omega
  let H (v : Fin 3) := univ.filter (s.foldedFlag g v)
  obtain ⟨v,_,hv⟩ := exists_max_image (univ : Finset (Fin 3)) (fun v => (H v).card) univ_nonempty
  refine ⟨g,v,H v,?_,fun e he => (mem_filter.mp he).2⟩
  let A := Σ i : s.bright B, M i
  let C := Σ v : Fin 3, H v
  have hmem (i : s.bright B) (e : M i) : i.1∈s.sites e.1 :=
    s.mem_fan.mp (mem_filter.mp (mem_filter.mp e.2).1).1
  let F : A → C := fun ⟨i,e⟩ => ⟨s.slot i e,⟨e,by
    have h1 := (mem_filter.mp (mem_filter.mp e.2).1).2
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    unfold foldedFlag; rw [s.idx_slot (hmem i e)]
    exact ⟨h1.1,(mem_filter.mp e.2).2,h1.2⟩⟩⟩
  have hinj : Function.Injective F := by
    rintro ⟨i,e⟩ ⟨j,r⟩ he
    have hslot := congrArg Sigma.fst he; have her := congrArg (fun x : C => x.2.1) he
    change (e:E)=(r:E) at her
    change s.slot (i:I) (e:E) = s.slot (j:I) (r:E) at hslot
    have hij : (i:I)=(j:I) := by rw [← s.idx_slot (hmem i e),hslot,her,s.idx_slot (hmem j r)]
    obtain rfl := Subtype.ext hij
    congr 1; exact Subtype.ext her
  have hle := Fintype.card_le_of_injective F hinj
  change Fintype.card (Σ i : s.bright B, M i) ≤ Fintype.card (Σ j : Fin 3, H j) at hle
  simp only [Fintype.card_sigma,Fintype.card_coe] at hle
  calc
    _ = ∑ _ : s.bright B, (B-1) := by simp [mul_comm]
    _ ≤ ∑ i : s.bright B, (M i).card := sum_le_sum fun i _ => hcard _ i.2
    _ ≤ _ := hle
    _ ≤ ∑ _ : Fin 3, (H v).card := sum_le_sum fun w _ => hv w (mem_univ _)
    _ = _ := by simp

section Restriction
variable [DecidableEq I] (U : Finset I) (H : Finset E)
  (hs : H ⊆ induced s.cleanRows s.sites U)

/-- Reindex any proper subroster of clean rows, e.g. a robust pocket inside the core.
The Bool convention is that of `CircleJacobian.pts` (`false=x`). -/
def restrict : CircleJacobian.Snapshot H U where
  x := fun c => if c.2 then (s.p c.1).2 else (s.p c.1).1
  o := fun e => s.o e
  idx := fun e j => ⟨s.idx e j,(mem_filter.mp (hs e.2)).2 (s.mem_sites.mpr ⟨j,rfl⟩)⟩
  sites_inj := fun _ _ h => Subtype.ext (s.pi h)
  centers_inj := fun _ _ h => Subtype.ext (s.oi h)
  idx_inj := fun e _ _ h => s.ii e (congrArg Subtype.val h)
  hit := fun e j => s.hit e j
  notOpp := fun e => (mem_filter.mp (mem_filter.mp (hs e.2)).1).2

omit [Fintype I] in
@[simp] lemma restrict_pt (i : U) : pts (s.restrict U H hs).x i = s.p i := rfl
omit [Fintype I] in
@[simp] lemma restrict_idx (e : H) (j : Fin 3) : ((s.restrict U H hs).idx e j:I)=s.idx e j := rfl
omit [Fintype I] in
@[simp] lemma restrict_o (e : H) : (s.restrict U H hs).o e = s.o e := rfl

omit [Fintype I] in
private lemma star_iff (i : U) (e : H) : e∈(s.restrict U H hs).star i ↔ i.1∈s.sites e := by
  rw [CircleJacobian.Snapshot.mem_star,s.mem_sites]; constructor
  · rintro ⟨j,hj⟩; exact ⟨j,congrArg Subtype.val hj⟩
  · rintro ⟨j,hj⟩; exact ⟨j,Subtype.ext hj⟩

omit [Fintype I] in
lemma star_card (i : U) : ((s.restrict U H hs).star i).card = (H.filter (fun e => i.1∈s.sites e)).card := by
  classical
  refine card_bij' (s:=(s.restrict U H hs).star i) (t:=H.filter (fun e => i.1∈s.sites e))
    (fun e _ => e.val) (fun e he => ⟨e,(mem_filter.mp he).1⟩)
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro e he; exact mem_filter.mpr ⟨e.2,(s.star_iff U H hs i e).mp he⟩
  · intro e he; exact (s.star_iff U H hs i _).mpr (mem_filter.mp he).2

lemma cap (i : U) {B : ℕ} (hi : i.val ∉ s.bright B) (g : Pt ℝ) (hg : g≠s.p i) :
    (((s.restrict U H hs).star i).filter (fun e => norm2 (g-s.alt i e.1)=1)).card ≤ B := by
  classical
  have hB : (s.folded i g).card ≤ B := le_of_not_gt fun h => hi (s.mem_bright.mpr ⟨g,hg,h⟩)
  apply (card_le_card_of_injOn Subtype.val (t:=s.folded i g) ?_ Subtype.val_injective.injOn).trans hB
  intro e he; obtain ⟨h1,h2⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨s.mem_fan.mpr ((s.star_iff U H hs i e).mp h1),
    (mem_filter.mp (mem_filter.mp (hs e.2)).1).2, h2⟩

end Restriction
end Shot

def z (p : Pt ℝ) : ℂ := ⟨p.1,p.2⟩

lemma unit_iff (p q : Pt ℝ) : ‖z p-z q‖ = 1 ↔ norm2 (p-q) = 1 := by
  have he : ‖z p-z q‖^2=norm2 (p-q) := by rw [Complex.sq_norm]; simp [Complex.normSq_apply,sq,norm2,z]
  constructor
  · intro h; rw [← he,h]; norm_num
  · intro h; rw [h] at he; nlinarith [norm_nonneg (z p-z q)]

namespace Shot
variable {I E : Type*} [Fintype E] [Fintype I] (s : Shot E I) [DecidableEq I]

/-- The exact three-pair-sampler hypotheses for any further subroster. -/
theorem sampler (U : Finset I) (H : Finset E) (hs : H ⊆ induced s.cleanRows s.sites U)
    (i : U) {B : ℕ} (hi : i.val∉s.bright B) (T : Finset (↥H)) (ht : T ⊆ (s.restrict U H hs).star i) :
    Set.InjOn (fun e : H => z (s.o e)) ↑T ∧
    (∀ e ∈ T, ‖z (s.o e)-z (s.p i)‖=1) ∧
    ∀ w : ℂ, w≠z (s.p i) → (T.filter (fun e => ‖w-z (s.alt i e.1)‖=1)).card ≤ B := by
  classical
  have hz : Function.Injective z := by rintro ⟨a,b⟩ ⟨c,d⟩ h; exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  refine ⟨(hz.comp (s.oi.comp Subtype.val_injective)).injOn,?_,?_⟩
  · intro e he; rw [norm_sub_rev,unit_iff]; exact s.unit_of_mem ((s.star_iff U H hs i e).mp (ht he))
  · rintro ⟨a,b⟩ h
    let w : Pt ℝ := (a,b)
    change z w ≠ z (s.p i) at h
    change (T.filter (fun e => ‖z w-z (s.alt i e.1)‖=1)).card ≤ B
    simp only [unit_iff]; exact (card_le_card (filter_subset_filter _ ht)).trans (s.cap U H hs i hi w (fun hh => h (congrArg z hh)))

/-- Uniform finite dichotomy at a single ordinary frame. The rare-exception branch
has bounded reflected-star activity *hereditarily*, including on robust pockets;
the frequent branch returns actual folded marks in a fixed ordering with no ghost
partner and with all original unit incidences & distinct centers preserved. -/
theorem schedule (d B t : ℕ) :
    (∃ U : Finset I, Disjoint U (s.bright B) ∧
      Fintype.card E ≤ (induced s.cleanRows s.sites U).card + d*Fintype.card I +
        2*Fintype.card I*t + (univ.filter (fun e => ¬s.good e)).card ∧
      ∀ i : U, d ≤ ((s.restrict U (induced s.cleanRows s.sites U) Subset.rfl).star i).card) ∨
    (∃ (g : I → Pt ℝ) (v : Fin 3) (T : Finset E),
      t*(B-1) ≤ 3*T.card ∧ ∀ e∈T, s.foldedFlag g v e) := by
  classical
  by_cases hb : (s.bright B).card≤t
  · left; obtain ⟨U,hu,hc,hmin⟩ := s.peel (s.bright B) d
    refine ⟨U,hu,?_,?_⟩
    · apply hc.trans; gcongr
    · intro i; rw [s.star_card]; exact hmin i i.2
  · right; obtain ⟨g,v,T,h1,h2⟩ := s.many_folded B
    exact ⟨g,v,T,(Nat.mul_le_mul_right _ (le_of_not_ge hb)).trans h1,h2⟩

omit [Fintype E] in
/-- Restrict to disjoint owner/partner role labels without losing more than a
factor 27; the output colors equal the three original slots (even when the
owner has a nonzero slot). -/
theorem separate (T : Finset E) : ∃ (a : I → Fin 3) (V : Finset E), V⊆T ∧ T.card ≤ 27*V.card ∧
    ∀ e∈V, ∀ j, a (s.idx e j)=j := by
  classical
  let ok (f : I → Fin 3) (e : E) := ∀ j, f (s.idx e j)=j
  let W (e : E) := univ.filter (fun f : I → Fin 3 => ok f e)
  let M (f : I → Fin 3) := T.filter (ok f)
  obtain ⟨a,_,ha⟩ := exists_max_image (univ : Finset (I→Fin 3)) (fun f => (M f).card) univ_nonempty
  refine ⟨a,M a,filter_subset ..,?_,fun e he => (mem_filter.mp he).2⟩
  have hcard (e : E) : Fintype.card (I→Fin 3) ≤ 27*(W e).card := by
    let g (f : I→Fin 3) (i : I) := if i∈s.sites e then s.slot i e else f i
    let h (f : I→Fin 3) : W e × (Fin 3 → Fin 3) := ⟨⟨g f,by
      apply mem_filter.mpr; refine ⟨mem_univ _,fun j => ?_⟩
      have hj : s.idx e j ∈ s.sites e := s.mem_sites.mpr ⟨j,rfl⟩
      simp [g,hj,s.at_slot]⟩, f ∘ s.idx e⟩
    apply (Fintype.card_le_of_injective h ?_).trans_eq
    · simp [mul_comm]
    · intro f k he
      have h1 := congrArg (fun c : W e × (Fin 3→Fin 3) => c.1.1) he
      have h2 := congrArg Prod.snd he
      funext i; by_cases hi : i∈s.sites e
      · obtain ⟨j,rfl⟩ := s.mem_sites.mp hi; exact congrFun h2 j
      · simpa [h,g,hi] using congrFun h1 i
  have hc : ∑ e∈T,(W e).card = ∑ f,(M f).card := by
    simp only [W,M,card_filter]; exact sum_comm
  apply Nat.le_of_mul_le_mul_right (c:=Fintype.card (I→Fin 3)) ?_ Fintype.card_pos
  calc
    _ = ∑ _∈T, Fintype.card (I→Fin 3) := by simp
    _ ≤ ∑ e∈T,27*(W e).card := sum_le_sum fun e _ => hcard e
    _ = 27*∑ f,(M f).card := by rw [← mul_sum,hc]
    _ ≤ 27*∑ _f:I→Fin 3, (M a).card := Nat.mul_le_mul_left _ (sum_le_sum fun f _ => ha f (mem_univ _))
    _ = _ := by simp; ring

/-- Calibrated clean-core dichotomy for a dense ordinary frame. The threshold on `n`
is independent of the arrays, and `k` controls the reflected-center cap in the
first branch. The second has a single owner slot, disjoint participant roles and
positive original-scale density. -/
theorem calibrated {n J k : ℕ} (hJ : 0<J) (hk : 0<k) (hsize : Fintype.card I ≤ n)
    (hE : n^2 ≤ J*Fintype.card E) (hn : max (3*(16*J)^2) (4*(16*J*k)) ≤ n) :
    (∃ U : Finset I, Disjoint U (s.bright (n/(16*J*k))) ∧
      n^2 ≤ 2*J*(induced s.cleanRows s.sites U).card ∧
      ∀ i : U, n ≤ 32*J*((s.restrict U (induced s.cleanRows s.sites U) Subset.rfl).star i).card) ∨
    (∃ (g : I → Pt ℝ) (a : I → Fin 3) (j : Fin 3) (V : Finset E),
      n^2 ≤ 324*(16*J)^2*k*V.card ∧
      ∀ e∈V, s.foldedFlag g j e ∧ ∀ w, a (s.idx e w)=w) := by
  classical
  let r := 16*J
  let d := n/r
  let B := n/(r*k)
  have hr : 0<r := by dsimp [r]; positivity
  have hrk : 0<r*k := Nat.mul_pos hr hk
  obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn
  change 3*r^2 ≤ n at hn1; change 4*(r*k) ≤ n at hn2
  have h1r : r≤r*k := Nat.le_mul_of_pos_right r hk
  have h1 : 1≤d := (Nat.le_div_iff_mul_le hr).mpr (by rw [one_mul]; omega)
  have h4 : 4≤B := (Nat.le_div_iff_mul_le hrk).mpr hn2
  have hdlo : n≤r*(2*d) := (Nat.lt_mul_div_succ n hr).le.trans (Nat.mul_le_mul_left r (show d+1≤_ by omega))
  have hBlo : n≤(r*k)*(2*(B-1)) := (Nat.lt_mul_div_succ n hrk).le.trans (Nat.mul_le_mul_left _ (show B+1≤_ by omega))
  rcases s.schedule d B d with ⟨U,hu,he,hm⟩|⟨g,v,T,ht,hf⟩
  · left; refine ⟨U,hu,?_,?_⟩
    · let m := (univ.filter (fun e => ¬s.good e)).card
      let u := (induced s.cleanRows s.sites U).card
      have hm2 : m^2 ≤ 3*n^3 := s.bad_sq.trans (by gcongr)
      have hmid : r*m≤n^2 := by
        apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).mp
        calc
          (r*m)^2 ≤ r^2*(3*n^3) := by rw [mul_pow]; gcongr
          _ = 3*r^2*n^3 := by ring
          _ ≤ n*n^3 := Nat.mul_le_mul_right _ hn1
          _ = (n^2)^2 := by ring
      have hdr : r*d ≤ n := Nat.mul_div_le n r
      have hlem : Fintype.card E ≤ u+d*n+2*n*d+m := he.trans (by dsimp [u,m]; gcongr)
      have hx := Nat.mul_le_mul_left r hlem
      have hd2 := Nat.mul_le_mul_right n hdr
      change n^2 ≤ 2*J*u
      dsimp [r] at hx hd2 hmid
      nlinarith
    · intro i; have hh := Nat.mul_le_mul_left (32*J) (hm i)
      exact hdlo.trans (le_trans (le_of_eq (by dsimp [r]; ring)) hh)
  · right; obtain ⟨a,V,hvt,hV,hf'⟩ := s.separate T
    refine ⟨g,a,v,V,?_,fun e he => ⟨hf e (hvt he),hf' e he⟩⟩
    calc
      n^2 ≤ (r*(2*d))*((r*k)*(2*(B-1))) := by rw [sq]; exact Nat.mul_le_mul hdlo hBlo
      _ = (4*r^2*k)*(d*(B-1)) := by ring
      _ ≤ (4*r^2*k)*(3*T.card) := Nat.mul_le_mul_left _ ht
      _ ≤ (4*r^2*k)*(3*(27*V.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hV)
      _ = _ := by dsimp [r]; ring

end Shot

/-- Cartesian plane representation used for the folded partitioning predicates. -/
def plane (p : Pt ℝ) : Fin 2 → ℝ := ![p.1,p.2]

lemma plane_injective : Function.Injective plane := by
  intro p q h; apply Prod.ext <;> first | exact congrFun h (0:Fin 2) | exact congrFun h (1:Fin 2)

private lemma plane_unit {p q : Pt ℝ} (h : norm2 (p-q)=1) :
    (plane q 0-plane p 0)^2 + (plane q 1-plane p 1)^2 = 1 := by
  dsimp [plane,norm2] at *; linear_combination h

/-- `Erdos104.FoldGeometry.Fold (plane a) (plane g) (plane b) (plane c)`
is literally the one-field structure obtained by wrapping this certificate. -/
theorem Shot.fold_data {I E : Type*} (s : Shot E I) (g : I → Pt ℝ) (v : Fin 3) (e : E)
    (h : s.foldedFlag g v e) :
    let a := plane (s.p (s.idx e v)); let b := plane (s.p (s.idx e (v+1)))
    let c := plane (s.p (s.idx e (v+2))); let w := plane (g (s.idx e v))
    let hit (x y : Fin 2→ℝ) := (y 0-x 0)^2+(y 1-x 1)^2=1
    ∃ q t : Fin 2→ℝ, hit a q ∧ hit b q ∧ hit w t ∧ hit b t ∧ c=q+t-b := by
  refine ⟨plane (s.o e),plane (s.altAt e v),plane_unit (s.hit e v),plane_unit (s.hit e (v+1)),
    plane_unit h.2.2,plane_unit (s.altHit e v).1,?_⟩
  funext j; fin_cases j <;> dsimp [plane,Shot.altAt] <;> ring

section FromRosters
variable {I E : Type*} (T : E → Finset I) (hc : ∀ e,(T e).card=3)

def rosterEquiv (e : E) : Fin 3 ≃ T e := (Fintype.equivFinOfCardEq (by simpa using hc e)).symm

def rosterIdx (e : E) (j : Fin 3) : I := (rosterEquiv T hc e j).1

lemma mem_roster {e : E} {i : I} : i∈T e ↔ ∃ v, rosterIdx T hc e v=i := by
  constructor
  · intro hi; exact ⟨(rosterEquiv T hc e).symm ⟨i,hi⟩,congrArg Subtype.val ((rosterEquiv T hc e).apply_symm_apply _)⟩
  · rintro ⟨j,rfl⟩; exact (rosterEquiv T hc e j).2

/-- From the input fixed-pattern roster and any ordinary realization. The same
`idx` is used at EVERY snapshot; it depends on neither real coordinate array. -/
def ofRosters (p : I → Pt ℝ) (o : E → Pt ℝ) (hp : Function.Injective p) (ho : Function.Injective o)
    (hit : ∀ e i, i∈T e → norm2 (p i-o e)=1) : Shot E I where
  p := p
  o := o
  idx := rosterIdx T hc
  pi := hp
  oi := ho
  ii := fun e => Subtype.val_injective.comp (rosterEquiv T hc e).injective
  hit := fun e j => hit e _ ((mem_roster T hc).mpr ⟨j,rfl⟩)
end FromRosters
end Erdos104.SnapshotCore
