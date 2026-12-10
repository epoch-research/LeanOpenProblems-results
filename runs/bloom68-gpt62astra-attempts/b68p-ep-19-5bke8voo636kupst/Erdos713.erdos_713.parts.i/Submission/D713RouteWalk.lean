import Submission.D713RouteExpand

/-! Rooted walk counts. A step introduces its other endpoint and its edge labels;
reversal preserves the unweighted count. Vertices and labels are in disjoint sorts. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V Z : Type*} {G : SimpleGraph V}
abbrev Labels (V Z : Type*) := Sym2 V → Finset Z
variable (l : Labels V Z)

def bundle (x y : V) : Finset (V ⊕ Z) := ({y} : Finset V).disjSum (l s(x,y))
def marks {x y : V} (p : G.Walk x y) := p.edges.toFinset.biUnion l
def foot {x y : V} (p : G.Walk x y) := p.support.tail.toFinset.disjSum (marks l p)
def names {x y : V} (p : G.Walk x y) := p.support.toFinset.disjSum (marks l p)
def Valid {x y : V} (p : G.Walk x y) := p.IsPath ∧ p.edges.Pairwise (fun e f ↦ Disjoint (l e) (l f))

@[simp] theorem names_rev {x y : V} (p : G.Walk x y) : names l p.reverse = names l p := by simp [names,marks]
@[simp] theorem valid_rev {x y : V} (p : G.Walk x y) : Valid l p.reverse ↔ Valid l p := by
  simp only [Valid,Walk.isPath_reverse_iff,Walk.edges_reverse,List.pairwise_reverse]; simp_rw [disjoint_comm]

theorem names_eq {x y : V} (p : G.Walk x y) : names l p = insert (.inl x) (foot l p) := by
  ext z; cases z with
  | inl v => simp only [names,foot,Finset.inl_mem_disjSum,List.mem_toFinset,mem_insert,Sum.inl.injEq]; rw [← p.cons_tail_support]; simp only [List.mem_cons,List.tail_cons]
  | inr z => simp [names,foot]

theorem foot_cons {x y z : V} (h : G.Adj x y) (p : G.Walk y z) :
    foot l (.cons h p) = bundle l x y ∪ foot l p := by
  ext a; cases a with
  | inl v => simp only [foot,bundle,Walk.support_cons,List.tail_cons,inl_mem_disjSum,List.mem_toFinset,mem_union,mem_singleton]; rw [← p.cons_tail_support]; simp only [List.mem_cons,List.tail_cons]
  | inr a => simp [foot,bundle,marks]

/-- Bounds need hold only on the live rows. -/
structure Local (Y : Finset V) (q : ℕ) : Prop where
  size : ∀ x ∈ Y, ∀ y ∈ row G Y x, (l s(x,y)).card ≤ q
  freq : ∀ x ∈ Y, ∀ z : Z, ((row G Y x).filter (fun y ↦ z ∈ l s(x,y))).card ≤ q

namespace Local
variable {l} {Y : Finset V} {q : ℕ} (H : Local (G := G) l Y q)
include H in
theorem hits {x : V} (hx : x ∈ Y) (S : Finset (V ⊕ Z)) :
    ((row G Y x).filter (fun y ↦ ¬ Disjoint (bundle l x y) S)).card ≤ S.card*(q+1) := by
  classical
  let f (z : V ⊕ Z) := (row G Y x).filter (fun y ↦ z ∈ bundle l x y)
  have h : (row G Y x).filter (fun y ↦ ¬ Disjoint (bundle l x y) S) ⊆ S.biUnion f := by
    intro y hy; obtain ⟨hr,nd⟩ := mem_filter.mp hy; obtain ⟨z,h₁,h₂⟩ := not_disjoint_iff.mp nd
    exact mem_biUnion.mpr ⟨z,h₂,mem_filter.mpr ⟨hr,h₁⟩⟩
  apply (card_le_card h).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro z _; cases z with
  | inr z => simpa [f,bundle] using (H.freq x hx z).trans (Nat.le_succ q)
  | inl v => have hs : f (.inl v) ⊆ {v} := by intro y hy; simpa [bundle,eq_comm] using (mem_filter.mp hy).2
             simpa using (card_le_card hs).trans (by simp : ({v}:Finset V).card ≤ q+1)
end Local

abbrev Leg (G : SimpleGraph V) (x : V) := (y : V) × G.Walk x y

def prepend {x y : V} (h : G.Adj x y) : Leg G y ↪ Leg G x where
  toFun p := ⟨p.1,.cons h p.2⟩
  inj' := by rintro ⟨a,p⟩ ⟨b,w⟩ he; cases he; rfl

def pool (G : SimpleGraph V) (Y : Finset V) : ℕ → (x : V) → Finset (Leg G x)
  | 0,x => {⟨x,.nil⟩}
  | k+1,x => (row G Y x).attach.biUnion fun y ↦ (pool G Y k y.val).map (prepend (mem_filter.mp y.prop).2)

theorem sum_pool (Y : Finset V) (k : ℕ) (x : V) (f : Leg G x → ℝ) :
    ∑ p ∈ pool G Y (k+1) x, f p = ∑ y ∈ (row G Y x).attach,
      ∑ p ∈ pool G Y k y.val, f (prepend (mem_filter.mp y.prop).2 p) := by
  rw [pool,sum_biUnion]; · simp
  intro y _ z _ hy; apply Finset.disjoint_left.mpr; intro p hp hq
  obtain ⟨a,_,rfl⟩ := mem_map.mp hp; obtain ⟨b,_,he⟩ := mem_map.mp hq
  apply hy; apply Subtype.ext; have e := (congrArg (fun p : Leg G x ↦ p.2.snd) he).symm
  change (Walk.cons _ a.2).snd = (Walk.cons _ b.2).snd at e; simpa only [Walk.snd_cons] using e

theorem mem_pool {Y : Finset V} {x y : V} (hx : x ∈ Y) {p : G.Walk x y} (k : ℕ) :
    (⟨y,p⟩ : Leg G x) ∈ pool G Y k x ↔ p.length = k ∧ ∀ z ∈ p.support, z ∈ Y := by
  induction k generalizing x y with
  | zero => cases p <;> simp [pool,hx]; rintro rfl; simp
  | succ k ih =>
    constructor
    · intro h; obtain ⟨v,_,a,ha,he⟩ := mem_biUnion.mp h |>.imp (fun v ↦ And.imp_right mem_map.mp)
      obtain ⟨y',w⟩ := a; cases he
      obtain ⟨hl,hs⟩ := (ih (mem_filter.mp v.prop).1).mp ha; simp [hl,hx]; exact hs
    · cases p with
      | nil => simp
      | cons h w =>
        rintro ⟨hl,hs⟩; have hs' : ∀ z ∈ w.support, z ∈ Y := fun z hz ↦ hs z (by simp [hz])
        have hy := hs' _ w.start_mem_support
        let v : row G Y x := ⟨_,mem_filter.mpr ⟨hy,h⟩⟩
        exact mem_biUnion.mpr ⟨v,mem_attach ..,mem_map.mpr ⟨⟨_,w⟩,(ih hy).mpr ⟨by simpa using hl,hs'⟩,rfl⟩⟩

namespace Core
variable {g A N D : ℝ} (C : Core G g A N D)
/-- Sum with the substochastic walk weights. -/
def avg (k : ℕ) (x : V) (f : Leg G x → ℝ) := (∑ p ∈ pool G C.live k x, f p)/D^k

theorem avg_step (k : ℕ) (x : V) (f : Leg G x → ℝ) : C.avg (k+1) x f =
    (∑ y ∈ (row G C.live x).attach, C.avg k y.val (fun p ↦ f (prepend (mem_filter.mp y.prop).2 p)))/D := by
  simp [avg,sum_pool,pow_succ,← sum_div,div_div]

theorem avg_end (U : Finset V) (k : ℕ) (x : V) :
    C.avg k x (fun p ↦ if p.1 ∈ U then 1 else 0) = C.mass U k x := by
  induction k generalizing x with
  | zero => simp only [avg,pool,sum_singleton,pow_zero,div_one,mass]
  | succ k ih => rw [avg_step,mass]; change (∑ y ∈ (row G C.live x).attach, C.avg k y.val (fun p ↦ if p.1 ∈ U then 1 else 0))/D = _; simp_rw [ih]; rw [sum_attach]

theorem avg_const_le (k : ℕ) {x} (hx : x ∈ C.live) : C.avg k x (fun _ ↦ 1) ≤ 1 := by
  have h : C.avg k x (fun _ ↦ 1) = C.mass C.live k x := by
    rw [← C.avg_end]; apply congrArg (· /D^k); apply sum_congr rfl
    rintro ⟨y,p⟩ hp; simp [(mem_pool hx k |>.mp hp).2 y p.end_mem_support]
  rw [h]; exact (C.mass_range _ k hx).2

theorem avg_event (k : ℕ) (x : V) (P : Leg G x → Prop) :
    C.avg k x (fun p ↦ if P p then 1 else 0) = ((pool G C.live k x).filter P).card/D^k := by simp only [avg,sum_boole]

theorem avg_mono (k : ℕ) (x : V) {f h : Leg G x → ℝ} (le : ∀ p ∈ pool G C.live k x, f p ≤ h p) :
    C.avg k x f ≤ C.avg k x h := div_le_div_of_nonneg_right (sum_le_sum le) (pow_nonneg C.Dpos.le _)

theorem avg_add (k : ℕ) (x : V) (f h : Leg G x → ℝ) : C.avg k x (fun p ↦ f p+h p) = C.avg k x f + C.avg k x h := by simp [avg,sum_add_distrib,add_div]

/-- Reverse-blocking estimate: a fixed taboo set costs only `r |S| (q+1)/D` total mass. -/
theorem hit_bound {q : ℕ} (H : Local (G := G) l C.live q) (S : Finset (V ⊕ Z)) (k : ℕ) {x} (hx : x ∈ C.live) :
    C.avg k x (fun p ↦ if ¬ Disjoint (foot l p.2) S then 1 else 0) ≤ k*(S.card*(q+1):ℕ)/D := by
  induction k generalizing x with
  | zero => simp [avg,pool,foot,marks]
  | succ k ih =>
    let R := row G C.live x
    let w (y : V) : ℝ := if ¬ Disjoint (bundle l x y) S then 1 else 0
    have hb (y : R) : C.avg k y.val (fun p ↦ if ¬ Disjoint (foot l (prepend (mem_filter.mp y.prop).2 p).2) S then 1 else 0) ≤
        w y + k*(S.card*(q+1):ℕ)/D := by
      change C.avg k y.val (fun p ↦ if ¬ Disjoint (foot l (.cons _ p.2)) S then 1 else 0) ≤ _
      simp_rw [foot_cons, Finset.disjoint_union_left]
      by_cases hh : Disjoint (bundle l x y) S
      · simpa only [hh,true_and,w,not_true_eq_false,if_false,zero_add] using ih (mem_filter.mp y.prop).1
      · have h₁ := C.avg_const_le k (mem_filter.mp y.prop).1
        have : (0:ℝ) ≤ k*(S.card*(q+1):ℕ)/D := by have := C.Dpos; positivity
        simpa only [hh,false_and,w,not_false_eq_true,if_true] using h₁.trans (le_add_of_nonneg_right this)
    have h := sum_le_sum (s := R.attach) (fun y _ ↦ hb y)
    have hw : (∑ y ∈ R.attach, w y) ≤ (S.card*(q+1):ℕ) := by
      rw [sum_attach]; simpa only [w,sum_boole] using (show (((row G C.live x).filter (fun y ↦ ¬ Disjoint (bundle l x y) S)).card:ℝ) ≤ _ by exact_mod_cast H.hits hx S)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_attach] at h
    rw [avg_step,div_le_iff₀ C.Dpos]
    have hd := C.Dpos
    have cap := mul_le_mul_of_nonneg_right (C.deg x hx).2 (by positivity : 0 ≤ (k:ℝ)*(S.card*(q+1):ℕ)/D)
    rw [show D*((k:ℝ)*(S.card*(q+1):ℕ)/D) = k*(S.card*(q+1):ℕ) by field_simp] at cap
    rw [div_mul_cancel₀ _ hd.ne']; change (R.card:ℝ)*_ ≤ _ at cap
    push_cast; push_cast at h hw cap; linarith only [h,hw,cap]

end Core
end
end D713.Route
