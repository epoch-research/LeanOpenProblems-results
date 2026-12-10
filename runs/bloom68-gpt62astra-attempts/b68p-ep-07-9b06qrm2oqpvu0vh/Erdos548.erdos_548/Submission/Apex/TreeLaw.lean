import Submission.Apex.Sampler
import Submission.Apex.Shape

/-!
# Realizing edge kernels with a prefix invariant

A joining edge `a—b` is handled in *both* directions: insert the draw of `a`
through the right subtree conditional on `b`, then expose `b` from `a` and use
reversibility. Row gluing at `a` preserves the left subtree and this entire
new branch. The only exchange hypothesis concerns two single draws.
-/

namespace Erdos548.Diffuse.Apex
open Finset SimpleGraph
noncomputable section
variable {V W : Type*}

namespace Row

/-- Read a vertex's label; the default is used only for absent names. -/
def read [Inhabited W] (l : List V) : Row W l → V → W := by
  classical
  exact match l with
  | [] => fun _ _ => default
  | v :: s => fun t u => if u = v then t.1 else read s t.2 u

@[simp] lemma read_first [Inhabited W] (v : V) (s : List V) (t : Row W (v :: s)) :
    read (v :: s) t v = t.1 := by simp [read]

lemma read_left [Inhabited W] {a : List V} (b : List V) {u : V} (h : u ∈ a)
    (t : Row W (a ++ b)) : read (a ++ b) t u = read a (split a b t).1 u := by
  induction a with
  | nil => simp at h
  | cons v a ih =>
    by_cases hv : u = v
    · simp [read,hv,split]
    · exact (by simpa [read, hv, split] using ih ((List.mem_cons.mp h).resolve_left hv) t.2)

lemma read_right [Inhabited W] {a : List V} (b : List V) {u : V} (h : u ∉ a)
    (t : Row W (a ++ b)) : read (a ++ b) t u = read b (split a b t).2 u := by
  induction a with
  | nil => rfl
  | cons v a ih =>
    simp only [List.mem_cons, not_or] at h
    simpa [read,h.1,split] using ih h.2 t.2

/-- Every new label avoids the forbidden set and all preceding labels. -/
def Clean : (l : List V) → Set W → Row W l → Prop
  | [], _, _ => True
  | _ :: l, F, t => t.1 ∉ F ∧ Clean l (insert t.1 F) t.2

lemma read_fresh [Inhabited W] {l : List V} {F : Set W} {t : Row W l}
    (ht : Clean l F t) {u : V} (hu : u ∈ l) : read l t u ∉ F := by
  induction l generalizing F with
  | nil => simp at hu
  | cons v l ih =>
    rcases List.mem_cons.mp hu with rfl | hl
    · simpa using ht.1
    · by_cases hv : u = v
      · simpa [hv] using ht.1
      · simpa [read,hv] using fun h => ih ht.2 hl (Set.mem_insert_of_mem _ h)

lemma read_injOn [Inhabited W] {l : List V} {F : Set W} {t : Row W l}
    (ht : Clean l F t) : Set.InjOn (read l t) {v | v ∈ l} := by
  induction l generalizing F with
  | nil => intro x hx; simp at hx
  | cons v l ih =>
    intro u hu w hw he
    by_cases h : u = v <;> by_cases h' : w = v
    · exact h.trans h'.symm
    · have hw' := (List.mem_cons.mp hw).resolve_left h'
      have hout := read_fresh ht.2 hw'
      simp [read,h,h'] at he
      exact (hout (Set.mem_insert_iff.mpr (Or.inl he.symm))).elim
    · have hu' := (List.mem_cons.mp hu).resolve_left h
      have hout := read_fresh ht.2 hu'
      simp [read,h,h'] at he
      exact (hout (Set.mem_insert_iff.mpr (Or.inl he))).elim
    · exact ih ht.2 ((List.mem_cons.mp hu).resolve_left h) ((List.mem_cons.mp hw).resolve_left h')
        (by simpa [read,h,h'] using he)

end Row

variable [Fintype W] {K : Family W} {d : ℕ} {T : SimpleGraph V}

/-- Distinctness on assignments avoiding the designated label. No restriction
is made on collisions in an assignment already containing that label. -/
lemma Program.clean_of_emits [Inhabited W] (o : W)
    (fresh : ∀ d F p, Allowed K d F p → o ∉ F → ∀ x, p x ≠ 0 → x ∉ F)
    {l : List V} {P : Program W l} {F : Set W} (ho : o ∉ F) (nodup : l.Nodup)
    (hv : P.Valid (K := K) d F) {t : Row W l} (ht : P.Emits t)
    (clear : ∀ u ∈ l, Row.read l t u ≠ o) : Row.Clean l F t := by
  classical
  induction P generalizing d F with
  | stop => trivial
  | @draw l v p next ih =>
    have hx : t.1 ≠ o := by simpa using clear v List.mem_cons_self
    refine ⟨fresh _ _ _ hv.1 ho _ ht.1, ih _ (by simp [ho,hx.symm]) nodup.of_cons (hv.2 _ ht.1) ht.2 ?_⟩
    intro u hu
    have hne : u ≠ v := fun h => (List.nodup_cons.mp nodup).1 (h ▸ hu)
    simpa [Row.read,hne] using clear u (List.mem_cons_of_mem _ hu)

/-- Vertex mass and two-way oriented edge kernels. Null rows are never used.
The joint mass on an ordered edge is `node u x * move u v x y`. -/
structure EdgeData (T : SimpleGraph V) (K : Family W) (d : ℕ) where
  node : V → W → ℝ
  nonneg : ∀ u x, 0 ≤ node u x
  total : ∀ u, ∑ x, node u x = 1
  move : V → V → W → W → ℝ
  step : ∀ {u v}, T.Adj u v → ∀ x, node u x ≠ 0 → Allowed K d {x} (move u v x)
  balance : ∀ {u v}, T.Adj u v → ∀ x y, node u x * move u v x y = node v y * move v u y x

namespace EdgeData
variable (D : EdgeData T K d)

def edgeTest (u v : V) (g : W → W → ℝ) := ∑ x, ∑ y, (D.node u x * D.move u v x y) * g x y

lemma flip {u v : V} (h : T.Adj u v) (g : W → W → ℝ) :
    D.edgeTest u v (fun x y => g y x) = D.edgeTest v u g := by
  unfold edgeTest; simp_rw [D.balance h]; rw [sum_comm]

/-- Unconditional law obtained by drawing the root from its prescribed marginal. -/
def integral (s : Shape V) (P : W → Program W s.tail) (f : Row W s.verts → ℝ) :=
  ∑ x, D.node s.root x * (P x).eval (fun t => f (x,t))

/-- Join along `a.root — b.root`, preserving both complete row laws and the joining edge. -/
theorem join (ex : Exchange K) {a b : Shape V} (hab : T.Adj a.root b.root)
    {A : W → Program W a.tail} {B : W → Program W b.tail}
    (hA : ∀ x, D.node a.root x ≠ 0 → (A x).Valid (K := K) d {x})
    (hB : ∀ y, D.node b.root y ≠ 0 → (B y).Valid (K := K) d {y})
    (room : a.tail.length + b.verts.length ≤ d) :
    ∃ R : W → Program W (a.join b).tail,
      (∀ x, D.node a.root x ≠ 0 → (R x).Valid (K := K) d {x}) ∧
      (∀ f, D.integral (a.join b) R (fun t => f (split a.verts b.verts t).1) = D.integral a A f) ∧
      (∀ f, D.integral (a.join b) R (fun t => f (split a.verts b.verts t).2) = D.integral b B f) ∧
      ∀ g, D.integral (a.join b) R (fun t => g t.1 (split a.verts b.verts t).2.1) =
        D.edgeTest a.root b.root g := by
  have sub (y : W) : ∃ C : W → Program W b.tail, D.node b.root y ≠ 0 →
      (∀ x, D.move b.root a.root y x ≠ 0 → (C x).Valid (K := K) (d-1) (insert x {y})) ∧
      ∀ f, (∑ x, D.move b.root a.root y x * (C x).eval f) = (B y).eval f := by
    by_cases hy : D.node b.root y = 0
    · exact ⟨fun _ => default, fun h => (h hy).elim⟩
    · obtain ⟨c,hc⟩ := Program.splice ex (D.step hab.symm y hy) (hB y hy)
        (by simp only [Shape.verts,List.length_cons] at room; omega)
      exact ⟨c,fun _ => hc⟩
  choose C hc using sub
  let P (x : W) : Program W b.verts := .draw b.root (D.move a.root b.root x) (fun y => C y x)
  have hvP (x : W) (hx : D.node a.root x ≠ 0) : (P x).Valid (K := K) d {x} := by
    refine ⟨D.step hab x hx, fun y hxy => ?_⟩
    have ne := (D.balance hab x y) ▸ mul_ne_zero hx hxy
    have := (hc y (left_ne_zero_of_mul ne)).1 x (right_ne_zero_of_mul ne)
    rwa [Set.pair_comm] at this
  have merge (x : W) : ∃ R : Program W (a.join b).tail, D.node a.root x ≠ 0 →
      R.Valid (K := K) d {x} ∧
      (∀ f, R.eval (fun t => f (split a.tail b.verts t).1) = (A x).eval f) ∧
      (∀ f, R.eval (fun t => f (split a.tail b.verts t).2) = (P x).eval f) := by
    by_cases hx : D.node a.root x = 0
    · exact ⟨default, fun h => (h hx).elim⟩
    · obtain ⟨c,hc'⟩ := Program.glue ex (hA x hx) (hvP x hx) room
      exact ⟨c, fun _ => hc'⟩
  choose R hr using merge
  refine ⟨R,fun x hx => (hr x hx).1, ?_, ?_, ?_⟩
  · intro f; apply sum_congr rfl; intro x _
    by_cases hx : D.node a.root x = 0
    · simp [Shape.root,hx]
    · exact congrArg (D.node a.root x * ·) ((hr x hx).2.1 (fun t => f (x,t)))
  · intro f
    calc
      _ = ∑ x, D.node a.root x * (P x).eval f := by
        apply sum_congr rfl; intro x _; by_cases hx : D.node a.root x = 0
        · simp [Shape.root,hx]
        · exact congrArg (D.node a.root x * ·) ((hr x hx).2.2 f)
      _ = _ := by
        simp only [P,Program.eval,mul_sum,← mul_assoc,D.balance hab]
        rw [sum_comm]; apply sum_congr rfl; intro y _
        simp only [mul_assoc, ← mul_sum]
        by_cases hy : D.node b.root y = 0
        · simp [hy]
        · rw [(hc y hy).2 (fun t => f (y,t))]
  · intro g; apply sum_congr rfl; intro x _
    change D.node a.root x * (R x).eval _ = _
    rw [show (∑ y, (D.node a.root x * D.move a.root b.root x y) * g x y) =
      D.node a.root x * ∑ y, D.move a.root b.root x y * g x y by simp [mul_sum,mul_assoc]]
    by_cases hx : D.node a.root x = 0
    · simp [hx]
    · apply congrArg (D.node a.root x * ·)
      change (R x).eval (fun t => g x (split a.tail b.verts t).2.1) = _
      refine ((hr x hx).2.2 (fun t => g x t.1)).trans ?_
      apply sum_congr rfl; intro y _
      by_cases hy : D.move a.root b.root x y = 0
      · simp [hy]
      · exact congrArg (D.move a.root b.root x y * ·) (Program.eval_const ((hvP x hx).2 y hy) (g x y))

/-- Test a function of the assignment, reading just the named vertices of the shape. -/
def expect [Inhabited W] (s : Shape V) (P : W → Program W s.tail) (f : (V → W) → ℝ) :=
  D.integral s P fun t => f (Row.read s.verts t)

private def Local (l : List V) (f : (V → W) → ℝ) :=
  ∀ z z', (∀ u ∈ l, z u = z' u) → f z = f z'

/-- Tree induction on the edge-join presentation. The strengthened invariant is a
conditional sampler starting at the requested root, not a law that is assumed to
have such an exposure simultaneously at all roots. -/
theorem solveShape [Inhabited W] (ex : Exchange K) (s : Shape V) (hn : s.verts.Nodup)
    (sub : ∀ u v, s.Link u v → T.Adj u v) (room : s.tail.length ≤ d) :
    ∃ P : W → Program W s.tail,
      (∀ x, D.node s.root x ≠ 0 → (P x).Valid (K := K) d {x}) ∧
      (∀ u ∈ s.verts, ∀ g : W → ℝ,
        D.expect s P (fun z => g (z u)) = ∑ x, D.node u x * g x) ∧
      ∀ u v, s.Link u v → ∀ g : W → W → ℝ,
        D.expect s P (fun z => g (z u) (z v)) = D.edgeTest u v g := by
  induction s with
  | leaf r =>
    refine ⟨fun _ => .stop, fun _ _ => trivial, ?_, fun _ _ h => h.elim⟩
    intro u hu g
    have he : u = r := by simpa using hu
    subst u
    unfold expect integral; apply sum_congr rfl; intro x _
    simp [Shape.root,Shape.tail,Row.read,Program.eval]
  | join a b iha ihb =>
    have hn' := List.nodup_append.mp (Shape.verts_join a b ▸ hn)
    change (a.tail ++ b.verts).length ≤ d at room
    rw [List.length_append] at room
    obtain ⟨A,hA,nA,eA⟩ := iha hn'.1 (fun u v h => sub u v (Or.inl h)) (by omega)
    obtain ⟨B,hB,nB,eB⟩ := ihb hn'.2.1 (fun u v h => sub u v (Or.inr (Or.inl h)))
      (by simp only [Shape.verts,List.length_cons] at room; omega)
    have hab := sub a.root b.root (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    obtain ⟨R,hR,lft,rgt,bridge⟩ := D.join ex hab hA hB room
    have out {v : V} (hv : v ∈ b.verts) : v ∉ a.verts := fun h => hn'.2.2 v h v hv rfl
    have useA (f : (V → W) → ℝ) (hf : Local a.verts f) :
        D.expect (a.join b) R f = D.expect a A f := by
      refine Eq.trans ?_ (lft (fun t => f (Row.read a.verts t)))
      apply congrArg (D.integral (a.join b) R); funext t
      exact hf _ _ fun u hu => Row.read_left b.verts hu t
    have useB (f : (V → W) → ℝ) (hf : Local b.verts f) :
        D.expect (a.join b) R f = D.expect b B f := by
      refine Eq.trans ?_ (rgt (fun t => f (Row.read b.verts t)))
      apply congrArg (D.integral (a.join b) R); funext t
      exact hf _ _ fun u hu => Row.read_right b.verts (out hu) t
    have useEdge (g : W → W → ℝ) :
        D.expect (a.join b) R (fun z => g (z a.root) (z b.root)) = D.edgeTest a.root b.root g := by
      refine Eq.trans ?_ (bridge g)
      apply congrArg (D.integral (a.join b) R); funext t
      apply congrArg₂ g
      · exact Row.read_first a.root _ t
      · exact (Row.read_right b.verts (out b.root_mem) t).trans (Row.read_first b.root b.tail _)
    refine ⟨R,hR,?_,?_⟩
    · intro u hu g; rw [Shape.verts_join] at hu
      rcases List.mem_append.mp hu with h | h
      · exact (useA _ (fun _ _ e => congrArg g (e u h))).trans (nA _ h g)
      · exact (useB _ (fun _ _ e => congrArg g (e u h))).trans (nB _ h g)
    · intro u v huv g
      rcases huv with h | h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have hm := Shape.link_mem h
        exact (useA _ (fun _ _ e => congrArg₂ g (e u hm.1) (e v hm.2))).trans (eA u v h g)
      · have hm := Shape.link_mem h
        exact (useB _ (fun _ _ e => congrArg₂ g (e u hm.1) (e v hm.2))).trans (eB u v h g)
      · exact useEdge g
      · exact (useEdge (fun x y => g y x)).trans (D.flip hab g)

/-- Rooted sampler on an actual `SimpleGraph.IsTree`, with every vertex and oriented
edge law. Here `Valid` is relative to the entire used set. -/
theorem rooted [Fintype V] [Inhabited W] (ex : Exchange K) (hT : T.IsTree)
    (room : T.edgeSet.ncard ≤ d) (r : V) :
    ∃ (s : Shape V) (P : W → Program W s.tail), s.root = r ∧ s.verts.Nodup ∧
      (∀ u, u ∈ s.verts) ∧ (∀ u v, s.Link u v ↔ T.Adj u v) ∧
      (∀ x, D.node s.root x ≠ 0 → (P x).Valid (K := K) d {x}) ∧
      (∀ u (g : W → ℝ), D.expect s P (fun z => g (z u)) = ∑ x, D.node u x * g x) ∧
      ∀ u v, T.Adj u v → ∀ g : W → W → ℝ,
        D.expect s P (fun z => g (z u) (z v)) = D.edgeTest u v g := by
  classical
  obtain ⟨s,hr,hn,all,links⟩ := Shape.of_tree hT r
  have hc := (isTree_iff_connected_and_card.mp hT).2
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at hc
  have hull : s.verts.toFinset = univ := by ext; simp [all]
  have hlen := List.toFinset_card_of_nodup hn
  rw [hull,card_univ,Shape.verts,List.length_cons] at hlen
  obtain ⟨P,hP,node,edge⟩ := D.solveShape ex s hn (fun u v => (links u v).mp) (by omega)
  exact ⟨s,P,hr,hn,all,links,hP,fun u => node u (all u),fun u v h => edge u v ((links u v).mpr h)⟩

end EdgeData
end
end Erdos548.Diffuse.Apex
