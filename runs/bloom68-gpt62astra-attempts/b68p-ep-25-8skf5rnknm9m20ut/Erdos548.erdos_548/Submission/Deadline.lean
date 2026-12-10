import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Linarith

/-!
# Embedding a tree by counting traversals

A state is a directed host edge `q → p` and a permutation of the host labels,
written `q D p V`. The labels in `V` are free for a branch rooted at `q`.
If `V = A w U`, where `w` is the first neighbor of `q` in `V`, a descent
produces `w (A p D) q U`. This is reversible on its image: `p` is the
first neighbor of `q` in `A p D`. Failure requires `p` to be the last
neighbor of `q` in the full word, at most one choice per root and order.

A recursive call at `w` appends its consumed labels `C` to the outside
word without changing the prefix `A p D`. It can therefore return to `q`,
with outside word `D C w A` and the remaining free labels. The return loses
no starts and is injective: `w` is the last neighbor of `q` in `D C w A`.
The consumed labels cannot be reused by a later branch.

There are `2 * |E| * (n - 1)!` states. Each descent, even in a composition,
loses at most `n * (n - 1)!` starts. Cut the tree at an edge and process the
two sides on complementary intervals. Only `k - 1` descents need be paid
for, so strict average degree above `k - 1` leaves a state supporting both
sides, which join to give an injective copy.
-/

namespace Erdos548.Deadline
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {W : Type*} [Fintype W]

@[ext] structure Raw (W : Type*) where
  q : W
  d : List W
  p : W
  v : List W
  deriving DecidableEq

def Raw.rest (a : Raw W) := a.d ++ a.p :: a.v
def Raw.bag (a : Raw W) : Multiset W := ↑(a.q :: a.rest)
def OK (G : SimpleGraph W) (a : Raw W) := G.Adj a.q a.p ∧ a.bag = univ.val
abbrev St (G : SimpleGraph W) := {a : Raw W // OK G a}

theorem nodup_full {G : SimpleGraph W} (a : St G) : (a.1.q :: a.1.rest).Nodup := by
  change a.1.bag.Nodup
  rw [a.2.2]; exact univ.nodup

def orders (q : W) : Finset (List W) := (univ.erase q).toList.permutations.toFinset
abbrev O (q : W) := ↥(orders q)

theorem mem_orders {q : W} {l : List W} : l ∈ orders q ↔ (l : Multiset W) = (univ.erase q).val := by
  simp [orders, List.mem_permutations, ← Multiset.coe_eq_coe]

theorem card_orders (q : W) : Fintype.card (O q) = (Fintype.card W - 1).factorial := by
  simp [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.nodup_toList _)),
    List.length_permutations, Finset.card_erase_of_mem (mem_univ q)]

variable {G : SimpleGraph W}
private theorem bag_ok_iff {a : Raw W} : a.bag = univ.val ↔ a.rest ∈ orders a.q := by
  rw [mem_orders]
  have eq : a.q ::ₘ (univ.erase a.q).val = univ.val := by simp [Finset.erase_val]
  rw [← eq, Raw.bag, ← Multiset.cons_coe]; exact Multiset.cons_inj_right _

def anchor (a : St G) : (q : W) × O q := ⟨a.1.q, a.1.rest, bag_ok_iff.mp a.2.2⟩
def key (a : St G) : (e : G.Dart) × O e.fst :=
  ⟨⟨(a.1.q,a.1.p),a.2.1⟩, a.1.rest, bag_ok_iff.mp a.2.2⟩

private theorem key_inj : Function.Injective (key (G := G)) := by
  intro x y h
  have hq := congrArg (fun z : (e : G.Dart) × O e.fst => z.1.fst) h
  have hp := congrArg (fun z : (e : G.Dart) × O e.fst => z.1.snd) h
  have hl := congrArg (fun z : (e : G.Dart) × O e.fst => z.2.1) h
  change x.1.q = y.1.q at hq; change x.1.p = y.1.p at hp
  change x.1.d ++ x.1.p :: x.1.v = y.1.d ++ y.1.p :: y.1.v at hl
  have nd := List.nodup_cons.mp (nodup_full x) |>.2
  simp only [Raw.rest, List.nodup_append, List.nodup_cons] at nd
  obtain ⟨hd,_,hv⟩ := (List.append_cons_inj_of_notMem
    (show y.1.p ∉ x.1.d by rw [←hp]; intro h'; exact nd.2.2 _ h' _ (by simp) rfl)
    (show y.1.p ∉ x.1.v by rw [←hp]; exact nd.2.1.1)).mp hl
  exact Subtype.ext (Raw.ext hq hd hp hv)

private theorem key_surj : Function.Surjective (key (G := G)) := by
  rintro ⟨⟨⟨q,p⟩,hadj⟩,⟨l,hl⟩⟩
  have hl' := mem_orders.mp hl
  have hp : p ∈ l := by
    change p ∈ (l : Multiset W); rw [hl']; exact mem_erase.mpr ⟨hadj.ne.symm, mem_univ _⟩
  obtain ⟨D,V,rfl⟩ := List.mem_iff_append.mp hp
  exact ⟨⟨⟨q,D,p,V⟩,hadj,bag_ok_iff.mpr hl⟩,rfl⟩

noncomputable instance stateFintype : Fintype (St G) := Fintype.ofInjective key key_inj

theorem card_states : Fintype.card (St G) = (2 * G.edgeSet.ncard) * (Fintype.card W - 1).factorial := by
  rw [Fintype.card_congr (Equiv.ofBijective key ⟨key_inj, key_surj⟩), Fintype.card_sigma]
  simp only [card_orders, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    G.dart_card_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
  rfl

omit [Fintype W] in
/-- Unique cut at the first (or last) occurrence of a predicate. -/
private theorem first_unique {P : W → Prop} {a b c d : List W} {x y : W}
    (ha : ∀ z ∈ a, ¬ P z) (hb : ∀ z ∈ b, ¬ P z) (hx : P x) (hy : P y)
    (h : a ++ x :: c = b ++ y :: d) : a = b ∧ x = y ∧ c = d := by
  have f := congrArg (List.takeWhile (fun z => decide (¬ P z))) h
  rw [List.takeWhile_append_of_pos (by simpa using ha), List.takeWhile_append_of_pos (by simpa using hb)] at f
  simp [hx,hy] at f; subst b; simpa using h

omit [Fintype W] in
private theorem last_unique {P : W → Prop} {a b c d : List W} {x y : W}
    (hc : ∀ z ∈ c, ¬ P z) (hd : ∀ z ∈ d, ¬ P z) (hx : P x) (hy : P y)
    (h : a ++ x :: c = b ++ y :: d) : a = b ∧ x = y ∧ c = d := by
  have h' := congrArg List.reverse h
  simp at h'
  obtain ⟨he, hxy, hf⟩ := first_unique (a := c.reverse) (b := d.reverse)
    (by simpa using hc) (by simpa using hd) hx hy (by simpa [List.append_assoc] using h')
  exact ⟨List.reverse_inj.mp hf,hxy,List.reverse_inj.mp he⟩

omit [Fintype W] in
private theorem first_exists {P : W → Prop} (l : List W) (h : ∃ z ∈ l, P z) :
    ∃ a w b, l = a ++ w :: b ∧ P w ∧ ∀ z ∈ a, ¬ P z := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    by_cases hx : P x
    · exact ⟨[],x,t,rfl,hx,by simp⟩
    · have ht : ∃ z ∈ t, P z := by simpa [hx] using h
      obtain ⟨a,w,b,h',hw,ha⟩ := ih ht
      exact ⟨x::a,w,b,by simp [h'],hw,by simpa [hx] using ha⟩

-- Relational versions of the two partial injections.
inductive Push (G : SimpleGraph W) : Raw W → Raw W → Prop where
  | go (D A U : List W) (p q w : W) (ha : ∀ z ∈ A, ¬G.Adj q z) (hw : G.Adj q w) :
    Push G ⟨q,D,p,A ++ w :: U⟩ ⟨w,A ++ p :: D,q,U⟩
inductive Pop (G : SimpleGraph W) : Raw W → Raw W → Prop where
  | go (E A U : List W) (p q w : W) (ha : ∀ z ∈ A, ¬G.Adj q z) (hp : G.Adj q p) :
    Pop G ⟨w,A ++ p :: E,q,U⟩ ⟨q,E ++ w :: A,p,U⟩

theorem push_ok {x y : Raw W} (h : Push G x y) (hx : OK G x) : OK G y := by
  cases h with | go D A U p q w ha hw =>
    refine ⟨hw.symm, ?_⟩
    convert hx.2 using 1
    simp only [Raw.bag, Raw.rest, ← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.singleton_add]; ac_rfl
theorem pop_ok {x y : Raw W} (h : Pop G x y) (hx : OK G x) : OK G y := by
  cases h with | go E A U p q w ha hp =>
    refine ⟨hp, ?_⟩
    convert hx.2 using 1
    simp only [Raw.bag, Raw.rest, ← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.singleton_add]; ac_rfl

abbrev Down (a b : St G) := Push G a.1 b.1
abbrev Up (a b : St G) := Pop G a.1 b.1

/- Left-uniqueness only requires validity of the inputs, not uniformity of a recursive call's output. -/
def LU {S : Type*} (R : S → S → Prop) := ∀ ⦃a b c⦄, R a c → R b c → a = b
theorem down_lu : LU (Down (G := G)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ h₁ h₂
  change Push G x z at h₁; change Push G y z at h₂
  cases h₁ with | go D A U p q w ha hw =>
    generalize he : (⟨w,A ++ p :: D,q,U⟩ : Raw W) = zz at h₂
    cases h₂ with | go E B V t u g hb hg =>
      simp only [Raw.mk.injEq] at he; obtain ⟨rfl,h,rfl,rfl⟩ := he
      obtain ⟨rfl,rfl,rfl⟩ := first_unique ha hb hx.1 hy.1 h
      rfl
theorem up_lu : LU (Up (G := G)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ h₁ h₂
  change Pop G x z at h₁; change Pop G y z at h₂
  cases h₁ with | go E A U p q w ha hp =>
    generalize he : (⟨q,E ++ w :: A,p,U⟩ : Raw W) = zz at h₂
    cases h₂ with | go D B V t u g hb ht =>
      simp only [Raw.mk.injEq] at he; obtain ⟨rfl,h,rfl,rfl⟩ := he
      obtain ⟨rfl,rfl,rfl⟩ := last_unique ha hb hx.1.symm hy.1.symm h
      rfl

variable {S : Type*} [Fintype S]
def failures (R : S → S → Prop) : Finset S := univ.filter fun x => ¬ ∃ y, R x y
@[simp] theorem mem_failures {R : S → S → Prop} {x : S} : x ∈ failures R ↔ ¬∃ y, R x y := by simp [failures]

theorem down_loss : (failures (Down (G := G))).card ≤ Fintype.card W * (Fintype.card W - 1).factorial := by
  have emptyV {x : St G} (h : x ∈ failures Down) : ∀ z ∈ x.1.v, ¬G.Adj x.1.q z := by
    by_contra! ex
    obtain ⟨A,w,U,e,hw,ha⟩ := first_exists _ ex
    rcases x with ⟨⟨q,D,p,V⟩,hx⟩; change V = _ at e; subst V
    have ht := Push.go (G := G) D A U p q w ha hw
    exact (mem_failures.mp h) ⟨⟨_,push_ok ht hx⟩,ht⟩
  have hi : Set.InjOn (anchor (G := G)) (failures (Down (G := G)) : Set (St G)) := by
    intro x hx y hy eq
    have hq : x.1.q = y.1.q := congrArg Sigma.fst eq
    have h : x.1.rest = y.1.rest := congrArg (fun z : (q : W) × O q => z.2.1) eq
    obtain ⟨hd,hp,hv⟩ := last_unique (emptyV hx) (hq ▸ emptyV hy) x.2.1 (hq ▸ y.2.1) h
    exact Subtype.ext (Raw.ext hq hd hp hv)
  simpa only [Finset.card_univ, Fintype.card_sigma,card_orders, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using Finset.card_le_card_of_injOn anchor (t := univ)
    (fun _ _ => mem_univ _) hi

/-- Sum of the two losses under composition. -/
def seqR (A B : S → S → Prop) (x z : S) := ∃ y, A x y ∧ B y z

omit [Fintype S] in
theorem lu_seq {A B : S → S → Prop} (a : LU A) (b : LU B) : LU (seqR A B) := by
  rintro _ _ _ ⟨_,h₁,h₂⟩ ⟨_,h₃,h₄⟩; exact a h₁ (b h₄ h₂ ▸ h₃)

theorem loss_seq {A B : S → S → Prop} (a : LU A) :
    (failures (seqR A B)).card ≤ (failures A).card + (failures B).card := by
  classical
  let X := failures (seqR A B) \ failures A
  have ex (x : X) : ∃ y, A x y := by simpa using (mem_sdiff.mp x.2).2
  let f (x : X) : S := (ex x).choose
  have hf (x : X) : A x (f x) := (ex x).choose_spec
  have hb (x : X) : f x ∈ failures B := by
    rw [mem_failures]; rintro ⟨z,hz⟩
    exact (mem_failures.mp (mem_sdiff.mp x.2).1) ⟨z,_, hf x,hz⟩
  let g (x : X) : failures B := ⟨f x,hb x⟩
  have hi : Function.Injective g := by
    intro x y h; have e : f x = f y := congrArg Subtype.val h; exact Subtype.ext (a (e ▸ hf x) (hf y))
  have hc : X.card ≤ (failures B).card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hi
  have hd := card_sdiff_add_card_inter (failures (seqR A B)) (failures A)
  have he := card_le_card (inter_subset_right (s₁ := failures (seqR A B)) (s₂ := failures A))
  dsimp [X] at hc; omega
end
end Erdos548.Deadline

namespace Erdos548.Deadline
open SimpleGraph
open scoped Classical
noncomputable section
variable {A W : Type*} {T : SimpleGraph A} {G : SimpleGraph W}

theorem split_forest [Nontrivial A] (ht : T.IsAcyclic) (r : A) :
    ∃ (L : Set A) (hr : r ∈ L) (b : ↥Lᶜ), ∀ x : L, ∀ y : ↥Lᶜ,
      T.Adj x.val y.val → x = ⟨r,hr⟩ ∧ y = b := by
  by_cases h : ∃ b, T.Adj r b
  · obtain ⟨b,hb⟩ := h
    let H := T.deleteEdges {s(r,b)}
    let L : Set A := {x | H.Reachable r x}
    have hb' : b ∉ L := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht hb)
    have hr : r ∈ L := Reachable.refl r
    refine ⟨L,hr,⟨b,hb'⟩,?_⟩
    intro x y hxy
    have heq : s(x.val,y.val) = s(r,b) := by
      by_contra hn
      have hadj : H.Adj x.val y.val := deleteEdges_adj.mpr ⟨hxy,hn⟩
      exact y.2 ((show H.Reachable r x from x.2).trans hadj.reachable)
    rcases Sym2.eq_iff.mp heq with ⟨e,f⟩ | ⟨e,_⟩
    · exact ⟨Subtype.ext e,Subtype.ext f⟩
    · exact (hb' (e ▸ x.2)).elim
  · obtain ⟨b,hb⟩ := exists_ne r
    refine ⟨{r},rfl,⟨b,hb⟩,?_⟩
    rintro ⟨x,hx⟩ y hadj; obtain rfl : x = r := hx
    exact (h ⟨_,hadj⟩).elim

theorem glue {L : Set A} {a : L} {b : ↥Lᶜ}
    (cross : ∀ x : L, ∀ y : ↥Lᶜ, T.Adj x.val y.val → x = a ∧ y = b)
    (f : (T.induce L).Copy G) (g : (T.induce Lᶜ).Copy G)
    (sep : ∀ x y, f x ≠ g y) (adj : G.Adj (f a) (g b)) :
    ∃ F : T.Copy G, (∀ x : L, F x.val = f x) ∧ (∀ y : ↥Lᶜ, F y.val = g y) := by
  let F (x : A) := if h : x ∈ L then f ⟨x,h⟩ else g ⟨x,h⟩
  have h₁ (x : L) : F x = f x := dif_pos x.2
  have h₂ (y : ↥Lᶜ) : F y = g y := dif_neg y.2
  have inj : Function.Injective F := by
    intro x y eq
    dsimp [F] at eq; split_ifs at eq with hx hy hy
    · exact congrArg Subtype.val (f.injective eq)
    · exact (sep _ _ eq).elim
    · exact (sep _ _ eq.symm).elim
    · exact congrArg Subtype.val (g.injective eq)
  have edge {x y} (h : T.Adj x y) : G.Adj (F x) (F y) := by
    dsimp [F]; split_ifs with hx hy hy
    · exact f.toHom.map_adj (show (T.induce L).Adj _ _ from h)
    · obtain ⟨e,e'⟩ := cross ⟨x,hx⟩ ⟨y,hy⟩ h; rwa [e,e']
    · obtain ⟨e,e'⟩ := cross ⟨y,hy⟩ ⟨x,hx⟩ h.symm; rw [e,e']; exact adj.symm
    · exact g.toHom.map_adj (show (T.induce Lᶜ).Adj _ _ from h)
  exact ⟨⟨⟨F,edge⟩,inj⟩,h₁,h₂⟩
end
end Erdos548.Deadline

namespace Erdos548.Deadline
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {W A : Type*} [Fintype W] {G : SimpleGraph W} {T : SimpleGraph A}

def toll (W : Type*) [Fintype W] := Fintype.card W * (Fintype.card W - 1).factorial

/-- A successful branch call preserves its root and cursor, appending to the outside word
all its nonroot images and possibly other discarded labels. -/
def Done (T : SimpleGraph A) (r : A) (x y : St G) : Prop :=
  ∃ C U : List W, y.val = ⟨x.1.q,x.1.d ++ C,x.1.p,U⟩ ∧ C ⊆ x.1.v ∧ U ⊆ x.1.v ∧
    ∃ f : T.Copy G, f r = x.1.q ∧ ∀ u, u ≠ r → f u ∈ C

structure Proc (T : SimpleGraph A) (r : A) (G : SimpleGraph W) (k : ℕ) where
  rel : St G → St G → Prop
  lu : LU rel
  bound : (failures rel).card ≤ k * toll W
  sound : ∀ ⦃x y⦄, rel x y → Done T r x y

theorem pivot_out (i : St G) : i.1.q ∉ i.1.v := by
  have h := (List.nodup_cons.mp (nodup_full i)).1
  intro hv; exact h (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
theorem left_out (i : St G) {w : W} (hw : w ∈ i.1.d) : w ∉ i.1.v := by
  have h := List.nodup_append.mp (List.nodup_cons.mp (nodup_full i)).2
  intro hv; exact h.2.2 _ hw _ (List.mem_cons_of_mem _ hv) rfl
theorem cursor_out (i : St G) : i.1.p ∉ i.1.v :=
  (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_cons.mp (nodup_full i)).2).2.1).1

theorem down_view {i j : St G} (h : Down i j) : ∃ A w U, i.1.v = A ++ w :: U ∧
    j.1 = ⟨w,A ++ i.1.p :: i.1.d,i.1.q,U⟩ ∧ (∀ z ∈ A, ¬ G.Adj i.1.q z) ∧ G.Adj i.1.q w := by
  rcases i with ⟨i,hi⟩; rcases j with ⟨j,hj⟩; change Push G i j at h
  cases h with | go D A U p q w ha hw => exact ⟨A,w,U,rfl,rfl,ha,hw⟩

variable {L : Set A} {a : L} {b : ↥Lᶜ}
/-- After processing the left part, descend across the attachment edge and process the
right part. Its prefix guarantee makes the return possible, and the two images are disjoint. -/
private theorem close_call
    (cross : ∀ x : L, ∀ y : ↥Lᶜ, T.Adj x.val y.val → x = a ∧ y = b)
    {x i j z : St G} (left : Done (T.induce L) a x i) (ent : Down i j)
    (right : Done (T.induce Lᶜ) b j z) : ∃ y : St G, Up z y ∧ Done T a.val x y := by
  obtain ⟨C,V,ei,hC,hV,f,fa,hf⟩ := left
  obtain ⟨S,w,U,ev,ej,hs,hw⟩ := down_view ent
  obtain ⟨B,Y,ez,hB,hY,g,gb,hg⟩ := right
  have eu : ∀ u ∈ U, u ∈ i.1.v := by intro u hu; simp [ev,hu]
  have gbw : g b = w := by simpa only [ej] using gb
  have hBU : B ⊆ U := by simpa only [ej] using hB
  have hYU : Y ⊆ U := by simpa only [ej] using hY
  have wi : w ∈ i.1.v := by simp [ev]
  have wf (u : L) : f u ∉ i.1.v := by
    rcases eq_or_ne u a with rfl | h
    · rw [fa, show x.1.q = i.1.q by rw [ei]]; exact pivot_out _
    · exact left_out i (by simpa only [ei] using List.mem_append_right x.1.d (hf u h))
  have wg (v : ↥Lᶜ) : g v ∈ i.1.v := by
    rcases eq_or_ne v b with rfl | h
    · rwa [gbw]
    · exact eu _ (hBU (hg v h))
  obtain ⟨F,F₁,F₂⟩ := glue cross f g (fun u v eq => wf u (eq ▸ wg v))
    (show G.Adj (f a) (g b) by rw [fa,gbw]; simpa only [ei] using hw)
  let C' := C ++ B ++ w :: S
  let yy : Raw W := ⟨x.1.q,x.1.d ++ C',x.1.p,Y⟩
  have hup : Pop G z.1 yy := by
    rw [ez,ej]; dsimp only
    have h := Pop.go (G := G) (i.1.d ++ B) S Y i.1.p i.1.q w hs i.2.1
    simpa only [yy,C',ei,List.append_assoc,List.cons_append] using h
  refine ⟨⟨yy,pop_ok hup z.2⟩,hup,C',Y,rfl,?_,?_,F,(F₁ a).trans fa,?_⟩
  · intro t ht
    simp only [C',List.mem_append,List.mem_cons] at ht
    rcases ht with (h|h)|(rfl|h)
    · exact hC h
    · exact hV (by simpa only [ei] using eu _ (hBU h))
    · exact hV (by simpa only [ei] using wi)
    · exact hV (by have hh : t ∈ i.1.v := by rw [ev]; exact List.mem_append_left _ h
                   simpa only [ei] using hh)
  · intro t ht; exact hV (by simpa only [ei] using eu _ (hYU ht))
  · intro t hta
    by_cases hL : t ∈ L
    · let t' : L := ⟨t,hL⟩
      rw [show F t = f t' from F₁ t']; have hh := hf t' (fun e => hta (congrArg Subtype.val e))
      simp [C',hh]
    · let t' : ↥Lᶜ := ⟨t,hL⟩
      rw [show F t = g t' from F₂ t']; by_cases e : t' = b
      · simp [C',e,gbw]
      · simp [C',hg t' e]

private def combine {m n : ℕ}
    (cross : ∀ x : L, ∀ y : ↥Lᶜ, T.Adj x.val y.val → x = a ∧ y = b)
    (A₁ : Proc (T.induce L) a G m) (A₂ : Proc (T.induce Lᶜ) b G n) :
    Proc T a.val G ((m+1)+n) := by
  let M := seqR (seqR A₁.rel Down) A₂.rel
  let R (x y : St G) := seqR M Up x y ∧ Done T a.val x y
  have hm : LU M := lu_seq (lu_seq A₁.lu down_lu) A₂.lu
  refine ⟨R,fun _ _ _ h g => (lu_seq hm up_lu) h.1 g.1,?_,fun {_ _} h => h.2⟩
  have hs : failures R ⊆ failures M := by
    intro x hx; rw [mem_failures]; rintro ⟨z,j,⟨i,h₁,h₂⟩,h₃⟩
    obtain ⟨y,h₄,h₅⟩ := close_call cross (A₁.sound h₁) h₂ (A₂.sound h₃)
    exact (mem_failures.mp hx) ⟨y,⟨z,⟨j,⟨i,h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩
  have ha := loss_seq (B := Down) A₁.lu
  have hb := loss_seq (B := A₂.rel) (lu_seq A₁.lu down_lu)
  change (failures M).card ≤ _ at hb
  have hc := Finset.card_le_card hs
  have hd : (failures (Down (G := G))).card ≤ toll W := down_loss
  have he := A₁.bound; have hf := A₂.bound
  simp only [Nat.add_mul, one_mul]; omega

/-- A processor exists for every rooted finite forest, with one entry toll per nonroot vertex. -/
theorem processor {A : Type*} [Fintype A] {T : SimpleGraph A} (hT : T.IsAcyclic) (r : A) (G : SimpleGraph W) :
    Nonempty (Proc T r G (Fintype.card A - 1)) := by
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · have hzero : failures (Eq : St G → St G → Prop) = ∅ := by ext; simp
    refine ⟨Eq,fun _ _ _ h h' => h.trans h'.symm,by simp [hzero],?_⟩
    intro x y e; subst y
    let f : T.Copy G := ⟨⟨fun _ => x.1.q,fun {u v} h => (h.ne (Subsingleton.elim u v)).elim⟩,
      fun _ _ _ => Subsingleton.elim ..⟩
    exact ⟨[],x.1.v,by simp,List.nil_subset _,List.Subset.refl _,f,rfl,fun v h => (h (Subsingleton.elim v r)).elim⟩
  · obtain ⟨L,hr,b,cross⟩ := split_forest hT r
    let a : L := ⟨r,hr⟩
    have hp : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
    have h₁ : Fintype.card L < Fintype.card A := Fintype.card_subtype_lt b.2
    have h₂ : Fintype.card ↥Lᶜ < Fintype.card A := Fintype.card_subtype_lt (x := r) (by simpa using hr)
    have hs : Fintype.card ↥Lᶜ = Fintype.card A - Fintype.card L := Fintype.card_subtype_compl _
    obtain ⟨p₁⟩ := processor (hT.induce L) a G
    obtain ⟨p₂⟩ := processor (hT.induce Lᶜ) b G
    exact ⟨(show Fintype.card L - 1 + 1 + (Fintype.card ↥Lᶜ - 1) = Fintype.card A - 1 by omega) ▸
      combine cross p₁ p₂⟩
termination_by Fintype.card A
decreasing_by
  · exact h₁
  · exact h₂
end
end Erdos548.Deadline

namespace Erdos548.Deadline
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {A W : Type*} [Fintype W] {T : SimpleGraph A} {G : SimpleGraph W}

def Fits (T : SimpleGraph A) (r : A) (x : St G) :=
  ∃ f : T.Copy G, f r = x.1.q ∧ ∀ v, v ≠ r → f v ∈ x.1.v

def late (T : SimpleGraph A) (r : A) (G : SimpleGraph W) : Finset (St G) :=
  univ.filter (fun x => ¬Fits T r x)

/-- Sum of the actual late-dart counts over all cyclic orders (coded with the dart's tail first).
The left counts states without *any* rooted copy in the prescribed interval. -/
theorem total_late [Fintype A] (ht : T.IsAcyclic) (r : A) :
    (late T r G).card ≤ (Fintype.card A - 1) * (Fintype.card W * (Fintype.card W - 1).factorial) := by
  obtain ⟨p⟩ := processor ht r G
  apply le_trans (Finset.card_le_card ?_) p.bound
  intro x hx; rw [mem_failures]; rintro ⟨y,hy⟩
  obtain ⟨_,_,_,hc,_,f,hr,h⟩ := p.sound hy
  exact (mem_filter.mp hx).2 ⟨f,hr,fun v hv => hc (h v hv)⟩

def flip (x : St G) : St G := ⟨⟨x.1.p,x.1.v,x.1.q,x.1.d⟩,x.2.1.symm,by
  convert x.2.2 using 1
  simp only [Raw.bag, Raw.rest, ← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.singleton_add]; ac_rfl⟩
theorem flip_inj : Function.Injective (flip (G := G)) := fun _ _ h => congrArg flip h

private theorem joint {L : Set A} {a : L} {b : ↥Lᶜ}
    (cross : ∀ x : L, ∀ y : ↥Lᶜ, T.Adj x.val y.val → x = a ∧ y = b) (x : St G)
    (hl : Fits (T.induce L) a x) (hr : Fits (T.induce Lᶜ) b (flip x)) : T.IsContained G := by
  obtain ⟨f,fa,hf⟩ := hl; obtain ⟨g,gb,hg⟩ := hr
  change g b = x.1.p at gb; change ∀ u, u ≠ b → g u ∈ x.1.d at hg
  have sep (u : L) (v : ↥Lᶜ) : f u ≠ g v := by
    intro e
    rcases eq_or_ne u a with rfl | hu
    · rcases eq_or_ne v b with rfl | hv
      · exact x.2.1.ne (fa.symm.trans (e.trans gb))
      · have hm : x.1.q ∈ x.1.d := by rw [←fa,e]; exact hg v hv
        exact (List.nodup_cons.mp (nodup_full x)).1 (List.mem_append_left _ hm)
    · rcases eq_or_ne v b with rfl | hv
      · exact cursor_out x (gb ▸ e ▸ hf u hu)
      · exact left_out x (hg v hv) (e ▸ hf u hu)
  obtain ⟨F,_,_⟩ := glue cross f g sep (by simpa only [fa,gb] using x.2.1)
  exact ⟨F⟩

/-- A failed embedding would cover the entire state space by the failures on the
two sides of the cut, contrary to the strict edge count. -/
theorem strict_forest [Fintype A] [Nontrivial A] (ht : T.IsAcyclic)
    (density : (Fintype.card A - 2) * Fintype.card W < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  let r : A := Classical.arbitrary A
  obtain ⟨L,hr,b,cross⟩ := split_forest ht r
  let a : L := ⟨r,hr⟩
  let B := late (T.induce L) a G
  let D := late (T.induce Lᶜ) b G
  let E := univ.filter fun x : St G => flip x ∈ D
  have he : E.card ≤ D.card := card_le_card_of_injOn flip (fun _ h => (mem_filter.mp h).2) flip_inj.injOn
  by_contra hn
  have cov : (univ : Finset (St G)) ⊆ B ∪ E := by
    intro x _
    by_contra! hh
    have h₁ : Fits (T.induce L) a x := by simpa [B,late] using ((not_or.mp (hh ∘ mem_union.mpr)).1)
    have h₂ : Fits (T.induce Lᶜ) b (flip x) := by simpa [E,D,late] using ((not_or.mp (hh ∘ mem_union.mpr)).2)
    exact hn (joint cross x h₁ h₂)
  have cv := (card_le_card cov).trans (card_union_le ..)
  have hleft : B.card ≤ (Fintype.card L - 1) * toll W := total_late (ht.induce L) a
  have hright : D.card ≤ (Fintype.card ↥Lᶜ - 1) * toll W := total_late (ht.induce Lᶜ) b
  have h₁ : Fintype.card L < Fintype.card A := Fintype.card_subtype_lt (x := b.val) b.2
  have h₂ : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
  have hs : Fintype.card ↥Lᶜ = Fintype.card A - Fintype.card L := Fintype.card_subtype_compl _
  have eq : Fintype.card L - 1 + (Fintype.card ↥Lᶜ - 1) = Fintype.card A - 2 := by omega
  have total := le_trans cv (Nat.add_le_add hleft (he.trans hright))
  rw [card_univ,card_states, ← Nat.add_mul,eq,toll,← Nat.mul_assoc] at total
  exact (Nat.mul_lt_mul_of_pos_right density (Nat.factorial_pos _)).not_ge total

theorem erdos_sos_strict (n k : ℕ) (hn : k+1 ≤ n) (G : SimpleGraph (Fin n))
    (hd : ((k : ℚ)-1)/2*n < G.edgeSet.ncard)
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) : T.IsContained G := by
  cases k with
  | zero =>
    let : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Subsingleton.elim T (⊥ : SimpleGraph (Fin 1)),bot_isContained_iff_card_le]; simpa using hn
  | succ k =>
    apply strict_forest hT.isAcyclic
    simp only [Fintype.card_fin]; have e : k+1+1-2=k := by omega
    rw [e]; have h : ((k*n : ℕ) : ℚ) < ((2*G.edgeSet.ncard : ℕ) : ℚ) := by
      push_cast at hd ⊢; linarith
    exact_mod_cast h
end
end Erdos548.Deadline
