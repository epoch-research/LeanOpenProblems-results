import Submission.SmallChildren
import Submission.YoungChild
import Submission.ModalExtraction

/-! # Actual role profiles at three-slope additive prefix splits -/

noncomputable section
namespace Erdos104.AdditiveFrames
open Finset SmallChildren SmallChildren.Roster YoungOrder ModalExtraction

variable {A B C E X : Type*}

private def law [DecidableEq X] (S : Finset A) (h : S.Nonempty) (f : A→X) : Law X where
  S := S.image f
  w := fun x => (fib S f x).card / (S.card:ℝ)
  nonneg := fun _ _ => by positivity
  total := by
    rw [← sum_div,← Nat.cast_sum,fib_cover S f (S.image f) (fun i hi => mem_image_of_mem _ hi)]
    exact div_self (Nat.cast_ne_zero.mpr (card_ne_zero.mpr h))

/-- All upper capacities here count *actual marks*, not completed support products. -/
structure Caps [DecidableEq A] [DecidableEq B] [DecidableEq C] (P : Roster A B C E) (d : ℕ) : Prop where
  ab : PairCap P.M P.a P.b d
  ac : PairCap P.M P.a P.c d
  bc : PairCap P.M P.b P.c d

structure Chart (P : Roster A B C E) where
  x : A → ℝ
  y : B → ℝ
  z : C → ℝ
  on : ∀ e∈P.M, x (P.a e)+y (P.b e)=z (P.c e)

namespace Chart
variable (P : Roster A B C E) (D : Chart P)

def pos (e : E) := (D.x (P.a e), D.y (P.b e))
def vals := P.M.image (D.pos P)
def rows (p : ℝ×ℝ) := fib P.M (D.pos P) p

def split := ∀ p∈D.vals P, (D.rows P p).card<P.M.card

def child (p : D.vals P) := P.sub (D.rows P p)

lemma child_nonempty (p : D.vals P) : (D.child P p).M.Nonempty := by
  obtain ⟨e,he,hv⟩ := mem_image.mp p.2; exact ⟨e,mem_filter.mpr ⟨he,hv⟩⟩

lemma role_child {F : Type*} (a : E→F) (t : F→ℝ) [DecidableEq F] (p : D.vals P) (v : ℝ)
    (h : ∀e∈D.rows P p, t (a e)=v) : ((D.rows P p).image a) ⊆ fib (P.M.image a) t v := by
  intro i hi; obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp he).1,h _ he⟩

lemma flags (p : D.vals P) {e : E} (he : e∈D.rows P p) :
    D.x (P.a e)=p.val.1 ∧ D.y (P.b e)=p.val.2 ∧ D.z (P.c e)=p.val.1+p.val.2 := by
  obtain ⟨he,hp⟩ := mem_filter.mp he
  have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
  exact ⟨h1,h2,(D.on e he).symm.trans (congrArg₂ (·+·) h1 h2)⟩

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [DecidableEq B] [DecidableEq C] in
lemma roleA (p : D.vals P) : (D.child P p).Aset ⊆ fib P.Aset D.x p.val.1 :=
  D.role_child P P.a D.x p _ (fun _ he => (D.flags P p he).1)
omit [DecidableEq A] [DecidableEq C] in
lemma roleB (p : D.vals P) : (D.child P p).Bset ⊆ fib P.Bset D.y p.val.2 :=
  D.role_child P P.b D.y p _ (fun _ he => (D.flags P p he).2.1)
omit [DecidableEq A] [DecidableEq B] in
lemma roleC (p : D.vals P) : (D.child P p).Cset ⊆ fib P.Cset D.z (p.val.1+p.val.2) :=
  D.role_child P P.c D.z p _ (fun _ he => (D.flags P p he).2.2)

/-- The order is reversed on Y; all fixed-sum fibers are order matched.
The position type excludes empty children. -/
def frame (h : P.M.Nonempty) : Frame ℝ ℝᵒᵈ ℝ (D.vals P) where
  a := law P.Aset (h.image _) D.x
  b := law P.Bset (h.image _) (fun b => (OrderDual.toDual (D.y b)))
  c := law P.Cset (h.image _) D.z
  S := univ
  x := fun p => p.val.1
  y := fun p => OrderDual.toDual p.val.2
  z := fun p => p.val.1+p.val.2
  xmem := fun p _ => by
    obtain ⟨e,he⟩ := D.child_nonempty P p; apply mem_image.mpr
    exact ⟨_,mem_image_of_mem _ (mem_filter.mp he).1,(D.flags P p he).1⟩
  ymem := fun p _ => by
    obtain ⟨e,he⟩ := D.child_nonempty P p; apply mem_image.mpr
    exact ⟨_,mem_image_of_mem _ (mem_filter.mp he).1,(D.flags P p he).2.1⟩
  zmem := fun p _ => by
    obtain ⟨e,he⟩ := D.child_nonempty P p; apply mem_image.mpr
    exact ⟨_,mem_image_of_mem _ (mem_filter.mp he).1,(D.flags P p he).2.2⟩
  ij := fun _ _ _ _ h => Subtype.ext h
  ik := fun p _ q _ h => by
    obtain ⟨hx,hs⟩ := Prod.mk.inj h; exact Subtype.ext (Prod.ext hx (by linarith))
  jk := fun p _ q _ h => by
    obtain ⟨hy,hs⟩ := Prod.mk.inj h
    change p.val.2=q.val.2 at hy; exact Subtype.ext (Prod.ext (by linarith) hy)

lemma ordered (h : P.M.Nonempty) : (D.frame P h).Ordered := by
  intro p _ q _ hh; change p.val.1+p.val.2=q.val.1+q.val.2 at hh
  change p.val.1<q.val.1 ↔ q.val.2<p.val.2; constructor <;> intro h <;> linarith

end Chart

variable (P : Roster A B C E) [DecidableEq A] [DecidableEq B] [DecidableEq C]

def prof (h : P.M.Nonempty) : Profile where
  A := P.Aset.card
  B := P.Bset.card
  C := P.Cset.card
  marks := P.M.card
  ap := Nat.cast_pos.mpr (card_pos.mpr (h.image _))
  bp := Nat.cast_pos.mpr (card_pos.mpr (h.image _))
  cp := Nat.cast_pos.mpr (card_pos.mpr (h.image _))
  mp := card_pos.mpr h

def size := max P.Aset.card (max P.Bset.card P.Cset.card)
lemma le_size : P.Aset.card ≤ size P ∧ P.Bset.card ≤ size P ∧ P.Cset.card ≤ size P := by
  exact ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩

private lemma pw {I J : Type*} [DecidableEq I] [DecidableEq J] {d : ℕ} (S : Finset E) (a : E→I) (b : E→J)
      (hk : PairCap S a b d) : S.card ≤ d*(S.image a).card*(S.image b).card := by
    have hv := rectangle_bound S a b (S.image a) (S.image b) hk
    have eq : S.filter (fun e => a e∈S.image a ∧ b e∈S.image b)=S :=
      filter_true_of_mem (fun e he => ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩)
    rwa [eq] at hv

theorem profile_cap {d : ℕ} (hc : Caps P d) (h : P.M.Nonempty) : (prof P h).Cap (d:ℝ) := by
  refine ⟨?_,?_,?_⟩
  · dsimp [prof, Profile.m]; exact_mod_cast pw P.M P.a P.b hc.ab
  · dsimp [prof, Profile.m]; exact_mod_cast pw P.M P.a P.c hc.ac
  · dsimp [prof, Profile.m]; exact_mod_cast pw P.M P.b P.c hc.bc

lemma child_prof [DecidableEq E] (D : Chart P) (s : D.split P) {d : ℕ} (hc : Caps P d)
    (h : P.M.Nonempty) (u : D.vals P) :
    (prof P h).Child (prof (D.child P u) (D.child_nonempty P u)) d := by
  classical
  let T := D.rows P u
  let Q := D.child P u
  have hsub : T⊆P.M := filter_subset ..
  have hA : Q.Aset⊆P.Aset := image_mono _ hsub
  have hB : Q.Bset⊆P.Bset := image_mono _ hsub
  have hC : Q.Cset⊆P.Cset := image_mono _ hsub
  have x (i) (hi : i∈Q.Aset) : D.x i = u.val.1 := (mem_filter.mp (D.roleA P u hi)).2
  have y (i) (hi : i∈Q.Bset) : D.y i = u.val.2 := (mem_filter.mp (D.roleB P u hi)).2
  have z (i) (hi : i∈Q.Cset) : D.z i = u.val.1+u.val.2 := (mem_filter.mp (D.roleC P u hi)).2
  have getA (e) (he:e∈P.M) (hn:P.a e∉P.Aset\Q.Aset) : D.x (P.a e)=u.val.1 :=
    x _ (not_not.mp (fun h' => hn (mem_sdiff.mpr ⟨mem_image_of_mem _ he,h'⟩)))
  have getB (e) (he:e∈P.M) (hn:P.b e∉P.Bset\Q.Bset) : D.y (P.b e)=u.val.2 :=
    y _ (not_not.mp (fun h' => hn (mem_sdiff.mpr ⟨mem_image_of_mem _ he,h'⟩)))
  have getC (e) (he:e∈P.M) (hn:P.c e∉P.Cset\Q.Cset) : D.z (P.c e)=u.val.1+u.val.2 :=
    z _ (not_not.mp (fun h' => hn (mem_sdiff.mpr ⟨mem_image_of_mem _ he,h'⟩)))
  have hl := minority_loss hsub P.a P.b P.c (P.Aset\Q.Aset) (P.Bset\Q.Bset) (P.Cset\Q.Cset)
    hc.ab hc.ac hc.bc
    (fun e he ha hb => mem_filter.mpr ⟨he,Prod.ext (getA _ he ha) (getB _ he hb)⟩)
    (fun e he ha hc' => mem_filter.mpr ⟨he,Prod.ext (getA _ he ha) (by change D.y (P.b e)=_; linarith [D.on _ he,getA _ he ha,getC _ he hc'])⟩)
    (fun e he hb hc' => mem_filter.mpr ⟨he,Prod.ext (by change D.x (P.a e)=_; linarith [D.on _ he,getB _ he hb,getC _ he hc']) (getB _ he hb)⟩)
  refine ⟨s u u.2,Nat.cast_le.mpr (card_le_card hA),Nat.cast_le.mpr (card_le_card hB),Nat.cast_le.mpr (card_le_card hC),?_⟩
  rw [card_sdiff_of_subset hA,card_sdiff_of_subset hB,card_sdiff_of_subset hC] at hl
  have hl' := Nat.cast_le (α:=ℝ).mpr hl
  push_cast [card_le_card hA,card_le_card hB,card_le_card hC,card_le_card hsub] at hl'
  exact hl'
end Erdos104.AdditiveFrames
