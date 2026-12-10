import Mathlib

/-!
# A failure bound for tree copies with a pinned edge

Pin an oriented edge of a tree to an oriented edge `xy` of a host graph. Order all
remaining host vertices uniformly along with a marker; the vertices before the marker
form the pool for the rest of the tree. We bound the sum, over oriented host edges,
of the probabilities that their pools do not support the required copy. We use
factorial weights to count the orders without normalizing to probabilities.

* When gluing two branches at a pinned edge, we need disjoint witnesses in the pool.
  If the full set does not contain disjoint witnesses, complementary pools force a
  failure for at least one branch. Otherwise the full-set failure cost is zero, and
  conditioning on the last element of the order gives the bound by induction (`join_le`).
* To adjoin a leaf at the head `y` and use it as the new tail, order the vertices other
  than `y`, treating each candidate tail as the marker. After the first neighboring
  tail that supports the old tree, every later neighboring tail works for the new tree.
  This costs at most one additional failure per head. `sprout_head` expresses this count
  using a telescoping sum of the increments when inserting the marker (`pivot`).

Every edge-rooted tree can be built from a single edge by these steps and edge reversal:
when neither endpoint is a leaf, split the tree across the pinned edge and restore the
edge to both pieces. Thus for a tree with `k` edges the normalized total failure cost
is at most `(k - 1) * n`. In a tree-free host every oriented edge fails, so the cost
is `2 * e`, giving the desired extremal bound.
-/

namespace Erdos548
namespace ExposedRoot
open Finset
variable {V : Type*} [DecidableEq V]

def wt (W S : Finset V) : ℚ := S.card.factorial * ((W \ S).card.factorial : ℚ)

def mass (W : Finset V) (f : Finset V → ℚ) : ℚ := ∑ S ∈ W.powerset, wt W S * f S

noncomputable def miss (p : Prop) : ℚ := by classical exact if p then 0 else 1

private theorem wt_nonneg (W S : Finset V) : 0 ≤ wt W S := by unfold wt; positivity

theorem mass_mono (W : Finset V) {f g : Finset V → ℚ}
    (h : ∀ S ⊆ W, f S ≤ g S) : mass W f ≤ mass W g :=
  sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS)) (wt_nonneg ..)

private theorem mass_add (W : Finset V) (f g : Finset V → ℚ) :
    mass W (fun S ↦ f S + g S) = mass W f + mass W g := by simp [mass, mul_add, sum_add_distrib]

private theorem pred_factorial {m : ℕ} (hm : m ≠ 0) :
    (m : ℚ) * ((m-1).factorial : ℚ) = m.factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp [Nat.factorial_succ]

/-- Exact last-element recurrence; no positivity/monotonicity hypothesis on the observable. -/
theorem mass_last (W : Finset V) (f : Finset V → ℚ) :
    mass W f = W.card.factorial * f W + ∑ v ∈ W, mass (W.erase v) f := by
  classical
  have sw := sum_comm' (s := W) (t := fun v ↦ (W.erase v).powerset) (t' := W.powerset)
    (s' := fun S ↦ W \ S) (f := fun v S ↦ wt (W.erase v) S * f S)
    (by intro v S; simp only [mem_powerset, mem_sdiff]; grind [erase_subset])
  have row (S : Finset V) (hS : S ∈ W.powerset) :
      (∑ v ∈ W \ S, wt (W.erase v) S * f S) = if S = W then 0 else wt W S * f S := by
    split_ifs with he
    · simp [he]
    · have non : (W \ S).card ≠ 0 := by
        simpa [card_eq_zero, sdiff_eq_empty_iff_subset] using
          (show ¬ W ⊆ S from fun hs ↦ he ((mem_powerset.mp hS).antisymm hs))
      calc
        _ = ∑ _v ∈ W \ S, (S.card.factorial : ℚ) * (((W\S).card - 1).factorial : ℚ) * f S := by
          apply sum_congr rfl; intro v hv
          simp [wt, erase_sdiff_comm, card_erase_of_mem hv]
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, wt, ← pred_factorial non]; ring
  change mass W f = _ + ∑ v ∈ W, ∑ S ∈ (W.erase v).powerset, wt (W.erase v) S * f S
  rw [sw, sum_congr rfl row]
  have last := sum_erase_add W.powerset (fun S ↦ wt W S * f S) (mem_powerset.mpr (Subset.rfl : W ⊆ W))
  have hrest : (∑ S ∈ W.powerset, if S = W then 0 else wt W S * f S) =
      ∑ S ∈ W.powerset.erase W, wt W S * f S := by
    rw [← sum_erase W.powerset (f := fun S ↦ if S = W then 0 else wt W S * f S) (a := W) (by simp)]
    apply sum_congr rfl; intro S hS; simp [(mem_erase.mp hS).1]
  rw [hrest, mass, ← last]; simp [wt, add_comm]

/-- Complementing the prefix leaves its distribution unchanged. -/
theorem mass_compl (W : Finset V) (f : Finset V → ℚ) :
    mass W (fun S ↦ f (W \ S)) = mass W f := by
  classical
  apply sum_bij' (fun S _ ↦ W \ S) (fun S _ ↦ W \ S)
  · intro S _; exact mem_powerset.mpr sdiff_subset
  · intro S _; exact mem_powerset.mpr sdiff_subset
  · intro S hS; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
  · intro S hS; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
  · intro S hS; simp [wt, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS), mul_comm]

/-- The disjoint-occurrence family. Membership is monotone in S by construction. -/
def Join (A B : Finset V → Prop) (S : Finset V) : Prop :=
  ∃ P ⊆ S, ∃ Q ⊆ S, Disjoint P Q ∧ A P ∧ B Q

/-- The new gluing inequality, for arbitrary witness predicates. -/
theorem join_le (A B : Finset V → Prop) (W : Finset V) :
    mass W (fun S ↦ miss (Join A B S)) ≤
    mass W (fun S ↦ miss (A S)) + mass W (fun S ↦ miss (B S)) := by
  classical
  induction W using eraseInduction with
  | H W ih =>
    by_cases hw : Join A B W
    · rw [mass_last W _, mass_last W (fun S ↦ miss (A S)), mass_last W (fun S ↦ miss (B S))]
      simp only [miss, hw, if_true, mul_zero, zero_add] at *
      have hh := sum_le_sum ih
      rw [sum_add_distrib] at hh
      have ha : 0 ≤ (W.card.factorial : ℚ) * (if A W then (0 : ℚ) else 1) := by split_ifs <;> positivity
      have hb : 0 ≤ (W.card.factorial : ℚ) * (if B W then (0 : ℚ) else 1) := by split_ifs <;> positivity
      linarith
    · rw [← mass_compl W (fun S ↦ miss (B S)), ← mass_add]
      apply mass_mono; intro S hs
      have no : ¬ (A S ∧ B (W \ S)) := fun ⟨ha,hb⟩ ↦ hw ⟨S,hs,W\S,sdiff_subset,disjoint_sdiff,ha,hb⟩
      unfold miss; split_ifs <;> simp_all

theorem mass_congr (W : Finset V) {f g : Finset V → ℚ}
    (h : ∀ S ⊆ W, f S = g S) : mass W f = mass W g := by
  apply sum_congr rfl; intro S hS; rw [h S (mem_powerset.mp hS)]

private theorem mass_sub (W : Finset V) (f g : Finset V → ℚ) :
    mass W (fun S ↦ f S - g S) = mass W f - mass W g := by simp [mass, mul_sub, sum_sub_distrib]

/-- Shapley's pivot identity (unnormalized), proved using first and last elements. -/
theorem pivot (W : Finset V) (f : Finset V → ℚ) :
    (∑ x ∈ W, mass (W.erase x) (fun S ↦ f S - f (insert x S))) =
      W.card.factorial * (f ∅ - f W) := by
  classical
  have hfirst (x : V) (hx : x ∈ W) :
      mass (W.erase x) (fun S ↦ f (insert x S)) = mass (W.erase x) (fun S ↦ f (W \ S)) := by
    rw [← mass_compl (W.erase x) (fun S ↦ f (insert x S))]
    apply mass_congr; intro S hs
    congr 1; ext z; simp only [mem_sdiff, mem_erase, mem_insert]; grind
  have h₂ := mass_last W (fun S ↦ f (W \ S))
  rw [mass_compl] at h₂; simp only [sdiff_self, Finset.bot_eq_empty] at h₂
  simp only [mass_sub, sum_sub_distrib, sum_congr rfl hfirst]
  linarith [mass_last W f]

/-- Syntax for trees with an oriented distinguished edge. `sprout T` adjoins a leaf at
its head, making the leaf the new tail; `glue` identifies just the oriented root edges. -/
inductive Piece where
  | edge
  | flip (T : Piece)
  | sprout (T : Piece)
  | glue (L R : Piece)

namespace Piece
/-- Number of vertices other than the two distinguished endpoints, i.e. h-1. -/
def extra : Piece → ℕ
  | edge => 0
  | flip T => T.extra
  | sprout T => T.extra + 1
  | glue L R => L.extra + R.extra

/-- Existence of a witness; called with an actual host arc xy and a pool S excluding x,y. -/
def ok (G : SimpleGraph V) : Piece → V → V → Finset V → Prop
  | edge, _, _, _ => True
  | flip T, x, y, S => T.ok G y x S
  | sprout T, _, y, S => ∃ z ∈ S, G.Adj z y ∧ T.ok G z y (S.erase z)
  | glue L R, x, y, S => Join (L.ok G x y) (R.ok G x y) S

theorem ok_mono (G : SimpleGraph V) (T : Piece) (x y : V) {S U : Finset V} (hs : S ⊆ U) :
    T.ok G x y S → T.ok G x y U := by
  induction T generalizing x y S U with
  | edge => exact id
  | flip T ih => exact ih _ _ hs
  | sprout T ih =>
    rintro ⟨z,hz,ha,hok⟩
    exact ⟨z,hs hz,ha,ih z y (erase_subset_erase _ hs) hok⟩
  | glue L R _ _ =>
    rintro ⟨P,hp,Q,hq,hd,hl,hr⟩
    exact ⟨P,hp.trans hs,Q,hq.trans hs,hd,hl,hr⟩

/-- Contribution from a single potential tail (0 if the arc does not exist). -/
noncomputable def arc (G : SimpleGraph V) (T : Piece) (x y : V) (U : Finset V) : ℚ := by
  classical exact if G.Adj x y then mass U (fun S ↦ miss (T.ok G x y S)) else 0

private theorem sprout_head (G : SimpleGraph V) (T : Piece) (y : V) (W : Finset V) :
    (∑ x ∈ W, T.sprout.arc G x y (W.erase x)) ≤
      (∑ x ∈ W, T.arc G x y (W.erase x)) + W.card.factorial := by
  classical
  let Q (S : Finset V) : Prop := ∃ z ∈ S, G.Adj z y ∧ T.ok G z y (S.erase z)
  let f (S : Finset V) : ℚ := miss (Q S)
  have hrow (x : V) (hx : x ∈ W) :
      T.sprout.arc G x y (W.erase x) - T.arc G x y (W.erase x) ≤
        mass (W.erase x) (fun S ↦ f S - f (insert x S)) := by
    by_cases ha : G.Adj x y
    · simp only [arc, ha, if_true, ← mass_sub]; apply mass_mono; intro S hs
      have hnot : x ∉ S := fun hm ↦ notMem_erase x W (hs hm)
      have imp (ht : T.ok G x y S) : Q (insert x S) :=
        ⟨x, mem_insert_self .., ha, by simpa [hnot] using ht⟩
      change miss (Q S) - miss (T.ok G x y S) ≤ miss (Q S) - miss (Q (insert x S))
      unfold miss; split_ifs <;> simp_all
    · simp only [arc, ha, if_false, sub_self]
      have zz : mass (W.erase x) (fun _ ↦ 0) = 0 := by simp [mass]
      rw [← zz]; apply mass_mono; intro S _
      have imp : Q S → Q (insert x S) :=
        T.sprout.ok_mono G x y (subset_insert ..)
      dsimp only [f]; unfold miss; split_ifs <;> simp_all
  have billed := sum_le_sum hrow
  rw [sum_sub_distrib, pivot] at billed
  have hcap : f ∅ - f W ≤ 1 := by dsimp [f,miss]; split_ifs <;> norm_num
  linarith [mul_le_mul_of_nonneg_left hcap (show 0 ≤ (W.card.factorial : ℚ) by positivity)]

/-- Total unnormalized failure measure of all directed host edges on W.
For |W|≥2 the common normalization for every arc is (|W|-1)!. -/
noncomputable def cost (G : SimpleGraph V) (T : Piece) (W : Finset V) : ℚ :=
  ∑ y ∈ W, ∑ x ∈ W, T.arc G x y ((W.erase y).erase x)

private theorem flip_cost (G : SimpleGraph V) (T : Piece) (W : Finset V) :
    T.flip.cost G W = T.cost G W := by
  classical
  unfold cost; rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  simp only [arc, ok, G.adj_comm y x, erase_right_comm (s := W) (a := y) (b := x)]

/-- The averaged bound in factorial-scaled form, for every tree built with the constructors. -/
theorem budget (G : SimpleGraph V) (T : Piece) (W : Finset V) :
    T.cost G W ≤ T.extra * (W.card : ℚ) * ((W.card - 1).factorial : ℚ) := by
  classical
  induction T with
  | edge => simp [cost, arc, mass, miss, ok, extra]
  | flip T ih => simpa only [flip_cost,extra] using ih
  | sprout T ih =>
    have hh (y : V) (hy : y ∈ W) : (∑ x ∈ W, T.sprout.arc G x y ((W.erase y).erase x)) ≤
        (∑ x ∈ W, T.arc G x y ((W.erase y).erase x)) + ((W.card - 1).factorial : ℚ) := by
      have horig := sprout_head G T y (W.erase y)
      have drop (P : Piece) := sum_erase W (a := y) (f := fun x ↦ P.arc G x y ((W.erase y).erase x)) (by simp [arc])
      simpa only [card_erase_of_mem hy, drop] using horig
    have bound := sum_le_sum hh
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at bound
    change T.sprout.cost G W ≤ T.cost G W + (W.card : ℚ) * ((W.card-1).factorial : ℚ) at bound
    simp only [extra, Nat.cast_add, Nat.cast_one]; linarith
  | glue L R ihL ihR =>
    have harc (x y : V) (U : Finset V) : (glue L R).arc G x y U ≤ L.arc G x y U + R.arc G x y U := by
      by_cases h : G.Adj x y
      · simpa only [arc, h, if_true, ok] using join_le (L.ok G x y) (R.ok G x y) U
      · simp [arc, h]
    have hh : (glue L R).cost G W ≤ L.cost G W + R.cost G W := by
      unfold cost; simp only [← sum_add_distrib]; exact sum_le_sum (fun _ _ ↦ sum_le_sum (fun _ _ ↦ harc ..))
    simp only [extra,Nat.cast_add]; linarith
end Piece
end ExposedRoot

set_option linter.unusedSectionVars false

namespace ExposedRoot
open Finset SimpleGraph
variable {A V : Type*} [DecidableEq A] [DecidableEq V]

/-- `f` assigns the extra roles X; the two roots are assigned separately to x,y. -/
structure Fits (T : SimpleGraph A) (a b : A) (X : Finset A) (G : SimpleGraph V)
    (x y : V) (S : Finset V) (f : A → V) : Prop where
  into : ∀ u ∈ X, f u ∈ S
  inj : ∀ u ∈ X, ∀ v ∈ X, f u = f v → u = v
  tail : ∀ u ∈ X, T.Adj a u → G.Adj x (f u)
  head : ∀ u ∈ X, T.Adj b u → G.Adj y (f u)
  internal : ∀ u ∈ X, ∀ v ∈ X, T.Adj u v → G.Adj (f u) (f v)

private def Rep (T : SimpleGraph A) (G : SimpleGraph V) (a b : A) (X : Finset A) : Prop :=
  ∃ p : Piece, p.extra = X.card ∧ ∀ x y S, G.Adj x y → p.ok G x y S → ∃ f, Fits T a b X G x y S f

private lemma rep_empty (T : SimpleGraph A) (G : SimpleGraph V) (a b : A) : Rep T G a b ∅ := by
  refine ⟨.edge, rfl, fun x _ _ _ _ ↦ ⟨fun _ ↦ x, ?_⟩⟩
  constructor <;> simp

private lemma rep_flip {T : SimpleGraph A} {G : SimpleGraph V} {a b : A} {X : Finset A}
    (h : Rep T G a b X) : Rep T G b a X := by
  obtain ⟨p,hp,hr⟩ := h
  refine ⟨p.flip,hp,?_⟩; intro x y S ha ho
  obtain ⟨f,hf⟩ := hr y x S ha.symm ho
  exact ⟨f,hf.into,hf.inj,hf.head,hf.tail,hf.internal⟩

private lemma rep_sprout {T : SimpleGraph A} {G : SimpleGraph V} {a b c : A} {X : Finset A}
    (hc : c ∈ X) (hl : ∀ u ∈ X, ¬ T.Adj a u) (h : Rep T G c b (X.erase c)) : Rep T G a b X := by
  classical
  obtain ⟨p,hp,hr⟩ := h
  refine ⟨p.sprout,?_,?_⟩
  · change p.extra + 1 = _; rw [hp, card_erase_add_one hc]
  intro x y S _ ho; obtain ⟨z,hz,hadj,hold⟩ := ho
  obtain ⟨f,into,inj,tail,head,internal⟩ := hr z y (S.erase z) hadj hold
  have hn u (hu : u ∈ X) (hne : u ≠ c) := mem_erase.mp (into u (mem_erase.mpr ⟨hne,hu⟩))
  refine ⟨fun u ↦ if u = c then z else f u,?_,?_,?_,?_,?_⟩
  · intro u hu; split_ifs <;> grind
  · intro u hu v hv; split_ifs <;> grind
  · exact fun u hu ha ↦ (hl _ hu ha).elim
  · intro u hu; split_ifs <;> grind [Adj.symm]
  · intro u hu v hv h; have := h.ne; split_ifs <;> grind [Adj.symm]

private lemma rep_glue {T : SimpleGraph A} {G : SimpleGraph V} {a b : A} {XL XR : Finset A}
    (hd : Disjoint XL XR) (no : ∀ i ∈ XL, ∀ j ∈ XR, ¬T.Adj i j)
    (L : Rep T G a b XL) (R : Rep T G a b XR) : Rep T G a b (XL ∪ XR) := by
  classical
  obtain ⟨p,hp,hp'⟩ := L; obtain ⟨q,hq,hq'⟩ := R
  refine ⟨p.glue q,by simp [Piece.extra,hp,hq,card_union_of_disjoint hd],?_⟩
  intro x y S he ho; obtain ⟨P,Psub,Q,Qsub,PQ,hL,hR⟩ := ho
  obtain ⟨f,fi,fj,fl,fr,fd⟩ := hp' x y P he hL
  obtain ⟨g,gi,gj,gl,gr,gd⟩ := hq' x y Q he hR
  have sep : ∀ u ∈ P, ∀ v ∈ Q, u ≠ v := fun _ hu _ hv eq ↦ Finset.disjoint_left.mp PQ hu (eq ▸ hv)
  refine ⟨fun u ↦ if u ∈ XL then f u else g u,?_,?_,?_,?_,?_⟩
  · intro u hu; split_ifs <;> grind
  · intro u hu v hv; split_ifs <;> grind
  · intro u hu; split_ifs <;> grind
  · intro u hu; split_ifs <;> grind
  · intro u hu v hv h; have := h.ne; split_ifs <;> grind [Adj.symm]

/-- Every nonempty set of extras has an edge to the roots or to some other extra. -/
private def Attached (T : SimpleGraph A) (a b : A) (X : Finset A) : Prop :=
  ∀ D ⊆ X, D.Nonempty → ∃ i ∈ D, ∃ j, T.Adj i j ∧ (j = a ∨ j = b ∨ j ∈ X \ D)

private lemma att_flip {T : SimpleGraph A} {a b : A} {X : Finset A}
    (h : Attached T a b X) : Attached T b a X := by
  intro D d hD; obtain ⟨i,hi,j,hij,hj⟩ := h D d hD; exact ⟨i,hi,j,hij,by tauto⟩

private lemma att_sprout {T : SimpleGraph A} {a b c : A} {X : Finset A}
    (h : Attached T a b X) (hl : ∀ u ∈ X, ¬T.Adj a u) : Attached T c b (X.erase c) := by
  intro D d hD; have dx := d.trans (erase_subset _ _)
  obtain ⟨i,hi,j,hij,hj⟩ := h D dx hD
  exact ⟨i,hi,j,hij,by grind [Adj.symm]⟩

private lemma att_restrict {T : SimpleGraph A} {a b : A} {X Z : Finset A}
    (h : Attached T a b X) (sub : Z ⊆ X) (closed : ∀ i ∈ Z, ∀ j ∈ X, T.Adj i j → j ∈ Z) :
    Attached T a b Z := by
  intro D d hD; obtain ⟨i,hi,j,hij,hj⟩ := h D (d.trans sub) hD
  exact ⟨i,hi,j,hij,by grind⟩

/-- Induction on the extra roles. An internal distinguished edge separates two smaller
attached pieces; a leaf is the sprout of the smaller tree rooted at another edge. -/
private theorem represent (T : SimpleGraph A) (ht : T.IsAcyclic) (G : SimpleGraph V)
    (a b : A) (X : Finset A) (ab : T.Adj a b) (ha : a ∉ X) (hb : b ∉ X)
    (hc : Attached T a b X) : Rep T G a b X := by
  classical
  induction X using strongInductionOn generalizing a b with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hnon
    · exact rep_empty ..
    have leaf {u v : A} (huv : T.Adj u v) (hu : u ∉ X) (hv : v ∉ X) (atc : Attached T u v X)
        (hl : ∀ i ∈ X, ¬T.Adj u i) : Rep T G u v X := by
      obtain ⟨i,hi,j,ij,hj⟩ := atc X Subset.rfl hnon
      have iv : T.Adj i v := by grind [Adj.symm]
      exact rep_sprout hi hl (ih (X.erase i) (erase_ssubset hi) i v iv (notMem_erase i X)
        (fun h ↦ hv (mem_erase.mp h).2) (att_sprout atc hl))
    by_cases left : ∃ i ∈ X, T.Adj a i
    · by_cases right : ∃ j ∈ X, T.Adj b j
      · let J := T.deleteEdges {s(a,b)}
        let C (u : A) := J.Reachable a u
        have nb : ¬C b := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht ab)
        have same {u v : A} (hu : u ∈ X) (h : T.Adj u v) : C u ↔ C v := by
          have e : J.Adj u v := deleteEdges_adj.mpr ⟨h, by simp only [Set.mem_singleton_iff,Sym2.eq_iff]; grind⟩
          exact ⟨fun hr ↦ hr.trans e.reachable, fun hr ↦ hr.trans e.reachable.symm⟩
        let L := X.filter C
        let R := X.filter (fun i ↦ ¬C i)
        have lu : L ⊆ X := filter_subset ..
        have ru : R ⊆ X := filter_subset ..
        have un : L ∪ R = X := by ext i; simp [L,R]; tauto
        have dis : Disjoint L R := by simp [L,R,Finset.disjoint_left]; tauto
        have ac : C a := Reachable.refl _
        obtain ⟨i,hi,ai⟩ := left; obtain ⟨j,hj,bj⟩ := right
        have li : i ∈ L := mem_filter.mpr ⟨hi,(same hi ai.symm).mpr ac⟩
        have rj : j ∈ R := mem_filter.mpr ⟨hj,mt (same hj bj.symm).mp nb⟩
        have cl : ∀ i ∈ L, ∀ j ∈ X, T.Adj i j → j ∈ L := by
          intro u hu v hv e; exact mem_filter.mpr ⟨hv,(same (lu hu) e).mp (mem_filter.mp hu).2⟩
        have cr : ∀ i ∈ R, ∀ j ∈ X, T.Adj i j → j ∈ R := by
          intro u hu v hv e; exact mem_filter.mpr ⟨hv,mt (same (ru hu) e).mpr (mem_filter.mp hu).2⟩
        have nL : L ⊂ X := by exact lt_of_le_of_ne lu (fun eql ↦ Finset.disjoint_left.mp dis (eql ▸ hj) rj)
        have nR : R ⊂ X := by exact lt_of_le_of_ne ru (fun eqr ↦ Finset.disjoint_left.mp dis li (eqr ▸ hi))
        have pl := ih L nL a b ab (fun h ↦ ha (lu h)) (fun h ↦ hb (lu h)) (att_restrict hc lu cl)
        have pr := ih R nR a b ab (fun h ↦ ha (ru h)) (fun h ↦ hb (ru h)) (att_restrict hc ru cr)
        rw [← un]; exact rep_glue dis (fun u hu v hv e ↦ Finset.disjoint_left.mp dis (cl u hu v (ru hv) e) hv) pl pr
      · exact rep_flip (leaf ab.symm hb ha (att_flip hc) (by push Not at right; exact right))
    · exact leaf ab ha hb hc (by push Not at left; exact left)

/-- The ordinary (not necessarily induced) pinned copy predicate. -/
def Pinned (T : SimpleGraph A) (a b : A) (G : SimpleGraph V) (x y : V) (S : Finset V) : Prop :=
  ∃ g : T.Copy G, g a = x ∧ g b = y ∧ ∀ u, u ≠ a → u ≠ b → g u ∈ S

private theorem fits_pinned {T : SimpleGraph A} {a b : A} {G : SimpleGraph V} {x y : V}
    {S : Finset V} {X : Finset A} {f : A → V} (ab : a ≠ b) (xy : G.Adj x y)
    (nx : x ∉ S) (ny : y ∉ S) (allX : ∀ u, u ∈ X ↔ u ≠ a ∧ u ≠ b)
    (ok : Fits T a b X G x y S f) : Pinned T a b G x y S := by
  classical
  obtain ⟨into,inj,tail,head,int'⟩ := ok
  let g (u : A) : V := if u = a then x else if u = b then y else f u
  have nexy := xy.ne
  have hi : Function.Injective g := by
    intro u v; dsimp only [g]; split_ifs <;> grind
  have he {u v : A} (e : T.Adj u v) : G.Adj (g u) (g v) := by
    have hne := e.ne; dsimp only [g]; split_ifs <;> grind [Adj.symm]
  refine ⟨⟨⟨g,fun e ↦ he e⟩,hi⟩,?_,?_,?_⟩
  · change g a = x; simp [g]
  · change g b = y; simp [g,ab.symm]
  · intro u h₁ h₂; change g u ∈ S; simpa [g,h₁,h₂] using into u ((allX u).mpr ⟨h₁,h₂⟩)

private theorem full_piece [Fintype A] (T : SimpleGraph A) (ht : T.IsTree) (a b : A)
    (ab : T.Adj a b) (G : SimpleGraph V) :
    ∃ p : Piece, p.extra = Fintype.card A - 2 ∧
      ∀ x y S, G.Adj x y → x ∉ S → y ∉ S → p.ok G x y S → Pinned T a b G x y S := by
  classical
  let X : Finset A := (univ.erase a).erase b
  have allX (u : A) : u ∈ X ↔ u ≠ a ∧ u ≠ b := by simp [X,and_comm]
  have ha : a ∉ X := by simp [X]
  have hb : b ∉ X := by simp [X]
  have ac : Attached T a b X := by
    intro D d hn; obtain ⟨i,hi⟩ := hn; obtain ⟨w⟩ := ht.connected.preconnected i a
    obtain ⟨e,_,e₁,e₂⟩ := w.exists_boundary_dart (D : Set A) hi (fun hm ↦ ha (d hm))
    refine ⟨e.fst,e₁,e.snd,e.adj,?_⟩
    change e.snd ∉ D at e₂; grind
  obtain ⟨p,hp,hr⟩ := represent T ht.isAcyclic G a b X ab ha hb ac
  refine ⟨p,?_,?_⟩
  · rw [hp,show X = (univ.erase a).erase b from rfl,card_erase_of_mem (by simp [ab.ne.symm]),
      card_erase_of_mem (mem_univ a),card_univ]; omega
  · intro x y S xy nx ny hok; obtain ⟨f,hf⟩ := hr x y S xy hok
    exact fits_pinned ab.ne xy nx ny allX hf

/-- Sum of the failure measures, with common denominator (|W|-1)! suppressed. A finite-sum
formulation of the expected hitting-time budget: numerator mass of a subset S is |S|!(m-|S|)!
for m=|W|-2, its probability under uniform arrival of the dummy cutoff being this divided by
(m+1)!. Nonedges contribute 0. -/
noncomputable def exposedMass (T : SimpleGraph A) (a b : A) (G : SimpleGraph V) (W : Finset V) : ℚ := by
  classical
  exact ∑ y ∈ W, ∑ x ∈ W, if G.Adj x y then mass ((W.erase y).erase x) (fun S ↦ miss (Pinned T a b G x y S)) else 0

/-- The averaged inequality for ordinary finite simple trees rooted at any oriented edge. -/
theorem averaged_budget [Fintype A] (T : SimpleGraph A) (ht : T.IsTree) (a b : A) (ab : T.Adj a b)
    (G : SimpleGraph V) (W : Finset V) : exposedMass T a b G W ≤
    ((Fintype.card A - 2 : ℕ) : ℚ) * W.card * ((W.card - 1).factorial : ℚ) := by
  classical
  obtain ⟨p,hp,hr⟩ := full_piece T ht a b ab G
  refine le_trans ?_ (by simpa only [← hp] using p.budget G W)
  unfold exposedMass Piece.cost; apply sum_le_sum; intro y _; apply sum_le_sum; intro x _
  by_cases xy : G.Adj x y
  · simp only [xy,ite_true,Piece.arc]; apply mass_mono; intro S hs
    have nx : x ∉ S := fun h ↦ (notMem_erase x (W.erase y)) (hs h)
    have ny : y ∉ S := fun h ↦ (notMem_erase y W) (mem_erase.mp (hs h)).2
    have h := hr x y S xy nx ny; unfold miss; split_ifs <;> simp_all
  · simp [xy,Piece.arc]

private theorem mass_one (W : Finset V) : mass W (fun _ ↦ 1) = (W.card + 1).factorial := by
  induction W using eraseInduction with
  | H W ih =>
    rw [mass_last]; have row (v : V) (hv : v ∈ W) : mass (W.erase v) (fun _ ↦ 1) = W.card.factorial := by
      rw [ih v hv,card_erase_add_one hv]
    rw [sum_congr rfl row,sum_const,nsmul_eq_mul,Nat.factorial_succ]; push_cast; ring

private theorem free_mass [Fintype V] (T : SimpleGraph A) (a b : A) (G : SimpleGraph V)
    (h : ¬ T.IsContained G) : exposedMass T a b G univ =
    2 * (G.edgeSet.ncard : ℚ) * ((Fintype.card V - 1).factorial : ℚ) := by
  classical
  let D : ℚ := (Fintype.card V - 1).factorial
  have row (y : V) : (∑ x : V, if G.Adj x y then mass (((univ : Finset V).erase y).erase x)
      (fun S ↦ miss (Pinned T a b G x y S)) else 0) = (G.degree y : ℚ) * D := by
    have emp x S : ¬ Pinned T a b G x y S := fun ⟨f,_⟩ ↦ h ⟨f⟩
    have one (x : V) (xy : G.Adj x y) : mass (((univ : Finset V).erase y).erase x)
        (fun S ↦ miss (Pinned T a b G x y S)) = D := by
      simp only [miss,emp,if_false,mass_one,card_erase_add_one (show x ∈ univ.erase y by simp [xy.ne]),
        card_erase_of_mem (mem_univ y),card_univ,D]
    calc
      _ = ∑ x : V, (if G.Adj y x then (1 : ℚ) else 0) * D := by
        apply sum_congr rfl; intro x _
        by_cases xy : G.Adj x y
        · simp [xy,xy.symm,one x xy]
        · simp [xy,mt Adj.symm xy]
      _ = _ := by rw [← Finset.sum_mul, sum_boole, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  unfold exposedMass; simp only [sum_congr rfl (fun y _ ↦ row y), ← Finset.sum_mul]
  have hc : (∑ y : V, (G.degree y : ℚ)) = 2 * (G.edgeSet.ncard : ℚ) := by
    have he := G.sum_degrees_eq_twice_card_edges
    simpa only [edgeFinset_card,Set.fintypeCard_eq_ncard] using (show (∑ y : V, (G.degree y : ℚ)) =
      2 * (G.edgeFinset.card : ℚ) by exact_mod_cast he)
  rw [hc]

/-- Direct Erdős–Sós consequence, with the usual strict edge inequality. -/
theorem strict_of_root [Fintype A] [Fintype V] (T : SimpleGraph A) (ht : T.IsTree) (a b : A)
    (ab : T.Adj a b) (G : SimpleGraph V)
    (h : ((Fintype.card A - 2 : ℕ) : ℚ) * Fintype.card V < 2 * (G.edgeSet.ncard : ℚ)) : T.IsContained G := by
  classical
  by_contra hn
  have hh := averaged_budget T ht a b ab G univ
  rw [free_mass T a b G hn,card_univ] at hh
  have hfac : 0 < (((Fintype.card V - 1).factorial : ℕ) : ℚ) := by positivity
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right h hfac)

end ExposedRoot
end Erdos548
