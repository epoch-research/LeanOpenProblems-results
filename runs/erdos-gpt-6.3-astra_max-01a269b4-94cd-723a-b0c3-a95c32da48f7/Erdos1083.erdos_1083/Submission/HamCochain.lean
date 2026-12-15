import FormalConjecturesUtil

/-!
# Mod-two cochains for the ham sandwich theorem

A cochain takes a list of vertices to a residue mod two. The coboundary `d`
sums over all single deletions (including the deletion down to the empty list).
`prism u v` implements the simplicial homotopy between two vertex maps.
-/

namespace Erdos1083.Ham

noncomputable section

variable {X Y : Type}

abbrev Co (X : Type) := List X → ZMod 2

def pull (u : X → Y) (f : Co Y) : Co X := fun l => f (l.map u)

def d (f : Co X) : Co X
  | [] => 0
  | x :: l => f l + d (fun k => f (x :: k)) l

lemma d_zero (l : List X) : d 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change 0 + d 0 l = 0
    rw [ih, zero_add]

lemma d_add (f g : Co X) (l : List X) : d (f + g) l = d f l + d g l := by
  induction l generalizing f g with
  | nil => simp [d]
  | cons x l ih =>
    change (f l + g l) + d ((fun k => f (x :: k)) + (fun k => g (x :: k))) l =
      (f l + d (fun k => f (x :: k)) l) + (g l + d (fun k => g (x :: k)) l)
    rw [ih, add_add_add_comm]

lemma d_d (f : Co X) (l : List X) : d (d f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    change d f l + d (f + d (fun k => f (x :: k))) l = 0
    rw [d_add, ih, add_zero, CharTwo.add_self_eq_zero]

lemma d_pull (u : X → Y) (f : Co Y) (l : List X) : d (pull u f) l = d f (l.map u) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    change f (l.map u) + d (pull u (fun k => f (u x :: k))) l = _
    rw [ih, List.map_cons, d]

lemma d_congr (f g : Co X) (l : List X)
    (h : ∀ k : List X, k ⊆ l → k.length + 1 = l.length → f k = g k) :
    d f l = d g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [d, d, h l (List.subset_cons_of_subset _ (List.Subset.refl _)) rfl]
    congr 1
    apply ih
    intro k hk he
    exact h _ (List.cons_subset_cons _ hk) (congrArg Nat.succ he)

/-- For each vertex, duplicate it, applying `u` up to the first copy and
`v` from the second copy onwards. Sum over these lists. -/
def prism (u v : X → Y) (f : Co Y) : Co X
  | [] => 0
  | x :: l => f (u x :: v x :: l.map v) + prism u v (fun k => f (u x :: k)) l

lemma prism_add (u v : X → Y) (f g : Co Y) (l : List X) :
    prism u v (f + g) l = prism u v f l + prism u v g l := by
  induction l generalizing f g with
  | nil => simp [prism]
  | cons x l ih =>
    let k := v x :: l.map v
    change (f (u x :: k) + g (u x :: k)) +
      prism u v ((fun t => f (u x :: t)) + (fun t => g (u x :: t))) l = _
    rw [ih, add_add_add_comm]
    rfl

lemma prism_identity (u v : X → Y) (f : Co Y) (l : List X) :
    d (prism u v f) l + prism u v (d f) l = f (l.map u) + f (l.map v) := by
  induction l generalizing f with
  | nil => simp [d, prism, CharTwo.add_self_eq_zero]
  | cons x l ih =>
    let g : Co Y := fun t => f (u x :: t)
    let b : Co Y := fun t => g (v x :: t)
    change (prism u v f l + d (pull v b + prism u v g) l) +
      ((f (v x :: l.map v) + (g (l.map v) + d b (l.map v))) +
        prism u v (f + d g) l) = g (l.map u) + f (v x :: l.map v)
    rw [d_add, d_pull, prism_add]
    calc
      _ = (prism u v f l + prism u v f l) + (d b (l.map v) + d b (l.map v)) +
          (d (prism u v g) l + prism u v (d g) l) + g (l.map v) + f (v x :: l.map v) := by
            abel
      _ = _ := by
        rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add, ih,
          add_assoc (g _), CharTwo.add_self_eq_zero, add_zero]

/-- All vertices used in the prism come from one of the two given maps. -/
lemma prism_zero (u v : X → Y) (f : Co Y) (l : List X)
    (h : ∀ k : List Y, (∀ y ∈ k, ∃ x ∈ l, y = u x ∨ y = v x) → f k = 0) :
    prism u v f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [prism]
    have h₁ : f (u x :: v x :: l.map v) = 0 := by
      apply h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x, List.mem_cons_self, Or.inl rfl⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x, List.mem_cons_self, Or.inr rfl⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact ⟨z, List.mem_cons_of_mem _ hz, Or.inr rfl⟩
    rw [h₁, zero_add]
    apply ih
    intro k hk
    apply h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, Or.inl rfl⟩
    obtain ⟨z, hz, hz'⟩ := hk _ hy
    exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩

/-- Homotope from `u 0` to `u N`. On the lists under consideration, assume
that each successive prism uses only simplices on which `d f` vanishes. -/
lemma prism_steps (u : ℕ → X → Y) (N : ℕ) (f : Co Y) (P : List X → Prop)
    (h : ∀ m < N, ∀ l, P l → prism (u m) (u (m + 1)) (d f) l = 0) :
    ∃ g : Co X, ∀ l, P l → d g l = f (l.map (u 0)) + f (l.map (u N)) := by
  induction N with
  | zero =>
    refine ⟨0, fun l _ => ?_⟩
    rw [d_zero, CharTwo.add_self_eq_zero]
  | succ N ih =>
    obtain ⟨g, hg⟩ := ih fun m hm => h m (Nat.lt_succ_of_lt hm)
    refine ⟨g + prism (u N) (u (N + 1)) f, fun l hl => ?_⟩
    have hp := prism_identity (u N) (u (N + 1)) f l
    rw [h N (Nat.lt_succ_self _) _ hl, add_zero] at hp
    rw [d_add, hg _ hl, hp, add_assoc, ← add_assoc (f (l.map (u N))),
      CharTwo.add_self_eq_zero, zero_add]

/-- On lists satisfying `P`, can `f` be made antipodally symmetric by
adding a coboundary? -/
def SymEx (a : X → X) (P : List X → Prop) (f : Co X) : Prop :=
  ∃ g : Co X, ∀ l, P l → f l + d g l = f (l.map a) + d g (l.map a)

lemma map_twice (a : X → X) (ha : Function.Involutive a) (l : List X) :
    (l.map a).map a = l := by
  rw [List.map_map, show a ∘ a = id from funext ha, List.map_id]

/-- Descent to the equator. The input `contract` expresses that a cocycle
on `T` is, on `S`, symmetric modulo a coboundary. -/
lemma descent (a : X → X) (ha : Function.Involutive a) (S T : List X → Prop)
    (contract : ∀ q : Co X, (∀ l, T l → d q l = 0) → SymEx a S q)
    (f f' : Co X) (split : ∀ l, T l → f' l + f' (l.map a) = d f l)
    (hs : SymEx a T f') : SymEx a S f := by
  obtain ⟨b, hb⟩ := hs
  let q := f + (b + pull a b)
  have hq : ∀ l, T l → d q l = 0 := by
    intro l hl
    unfold q
    rw [d_add, d_add, d_pull, ← split _ hl, add_add_add_comm, hb _ hl,
      CharTwo.add_self_eq_zero]
  obtain ⟨g, hg⟩ := contract q hq
  refine ⟨g, fun l hl => ?_⟩
  have e := hg _ hl
  change f l + (b l + b (l.map a)) + d g l = f (l.map a) +
    (b (l.map a) + b ((l.map a).map a)) + d g (l.map a) at e
  rw [map_twice a ha, add_comm (b (l.map a)), add_right_comm (f l),
    add_right_comm (f (l.map a))] at e
  exact add_right_cancel e

end

end Erdos1083.Ham
