import Submission.HeavyBroom

/-! # The disjoint resources for alternating chains of rich paths

The terminals, the private junctions and the private interiors live in separate
summands. We choose an embedding of the first two summands before making any
rich-path choices; each path then avoids their whole image and the interiors
chosen earlier. Richness only needs to avoid a bounded finite set in the
interior (the prescribed endpoints themselves may be in the set).
-/

namespace Erdos571.Heavy

open Finset

variable {V : Type} {G : SimpleGraph V} {X Y : Finset V} {s t m h r R : ℕ}

/-- Number of vertices sufficient in *each* pool, before removing the brooms. -/
def gluePool (s t m r : ℕ) : ℕ := (1+s) + (1+t+t*(s*r)) + s*t*m

/-- A uniform bound on the forbidden set at every rich-path choice. -/
def glueBound (s t m h r : ℕ) : ℕ := gluePool s t m r + s*t*m*h

/-- Definitionally the `Rich` predicate for simple paths, written here to keep
this purely combinatorial module independent of path counting. -/
abbrev GlueRich (G : SimpleGraph V) (h R : ℕ) (x y : V) : Prop :=
  ∀ S : Finset V, S.card ≤ R → ∃ p : Fin (h+1) → V, BroomPathValid G p ∧
    p 0 = x ∧ p (Fin.last h) = y ∧ ∀ i : Fin (h+1), 0 < i.val → i.val < h → p i ∉ S

/-- A star is a zero-arm-length broom. The number of arms is one; for `r=0`
the arm's unique vertex is its branch. -/
def zeroBroom (p : V) (b : Fin s ↪ V) (adj : ∀ a, G.Adj p (b a))
    (mem : ∀ a, b a ∈ Y) : Broom G Y 1 s 0 := by
  let f : BroomNode 1 s 0 → V := Sum.elim (fun _ => p)
    (Sum.elim b (fun z => z.2.2.elim0))
  have hf : Function.Injective f := by
    rintro (⟨⟩ | a | ⟨_,_,k⟩) (⟨⟩ | a' | ⟨_,_,k'⟩) he
    · rfl
    · exact ((adj _).ne he).elim
    · exact k'.elim0
    · exact ((adj _).ne he.symm).elim
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (b.injective he)
    · exact k'.elim0
    all_goals exact k.elim0
  exact ⟨⟨f,hf⟩, adj, fun _ _ k => k.elim0, fun i _ => mem i⟩

@[simp] theorem zeroBroom_center (p : V) (b : Fin s ↪ V) (adj : ∀ a, G.Adj p (b a))
    (mem : ∀ a, b a ∈ Y) : (zeroBroom p b adj mem).center = p := rfl

@[simp] theorem zeroBroom_branch (p : V) (b : Fin s ↪ V) (adj : ∀ a, G.Adj p (b a))
    (mem : ∀ a, b a ∈ Y) (a : Fin s) : (zeroBroom p b adj mem).branch a = b a := rfl

open scoped Classical in
@[simp] theorem zeroBroom_footprint (p : V) (b : Fin s ↪ V) (adj : ∀ a, G.Adj p (b a))
    (mem : ∀ a, b a ∈ Y) : (zeroBroom p b adj mem).footprint = insert p (univ.map b) := by
  ext v
  simp only [Broom.footprint, mem_map, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨⟨⟩ | a | ⟨_,_,k⟩, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨a, rfl⟩
    · exact k.elim0
  · rintro (rfl | ⟨a,rfl⟩)
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr (.inl a),rfl⟩

namespace Glue

abbrev Pair (s t : ℕ) := Fin s × Fin t
abbrev Hub (s t m : ℕ) := Pair s t × Fin (m-1)
abbrev Hop (s t m : ℕ) := Pair s t × Fin m
abbrev Base (s t m r : ℕ) := (BroomNode 1 s 0 ⊕ BroomNode s t r) ⊕ Hub s t m
abbrev Role (s t m h r : ℕ) := Base s t m r ⊕ Hop s t m × Fin (h-1)

abbrev left (n : BroomNode 1 s 0) : Base s t m r := .inl (.inl n)
abbrev right (n : BroomNode s t r) : Base s t m r := .inl (.inr n)

/-- At junction `k`, there are `m-k` hops still to go; the port is on side `Y`. -/
def side (X Y : Finset V) (m k : ℕ) := if (m-k)%2=1 then X else Y

/-- The junctions at the two ends are not private. They come from the brooms. -/
def junction (e : Pair s t) (k : Fin (m+1)) : Base s t m r :=
  if h0 : k.val = 0 then left (.inr (.inl e.1))
  else if hm : k.val = m then right (broomArmNode e.2 e.1 (Fin.last r))
  else .inr (e, ⟨k.val-1, by have := k.isLt; omega⟩)

/-- Interpolate a single hop, reusing the two anchors rather than allocating
new vertices for them. -/
def interp {A : Type} (a b : A) (mid : Fin (h-1) → A) (k : Fin (h+1)) : A :=
  if h0 : k.val = 0 then a else if hl : k.val = h then b
  else mid ⟨k.val-1, by have := k.isLt; omega⟩

/-- Node at a step of a particular hop in the disjoint-union model. -/
def onHop (e : Pair s t) (u : Fin m) (k : Fin (h+1)) : Role s t m h r :=
  interp (.inl (junction e u.castSucc)) (.inl (junction e u.succ))
    (fun l => .inr ((e,u),l)) k

private def sumEmb {A B : Type} (f : A ↪ V) (g : B ↪ V) (hne : ∀ a b, f a ≠ g b) :
    A ⊕ B ↪ V := ⟨Sum.elim f g, f.injective.sumElim g.injective hne⟩

private theorem card_hub_le : Fintype.card (Hub s t m) ≤ s*t*m := by
  simpa only [Hub, Pair, Fintype.card_prod, Fintype.card_fin] using
    Nat.mul_le_mul_left (s*t) (Nat.sub_le m 1)

private theorem card_base_le : Fintype.card (Base s t m r) ≤ gluePool s t m r := by
  have hh := card_hub_le (s := s) (t := t) (m := m)
  simpa [Base, BroomNode, gluePool, Nat.add_assoc] using
    Nat.add_le_add_left hh ((1+s)+(1+t+t*(s*r)))

/-- Reserve all terminals and pairwise private intermediate junctions, using
fresh pools for both parities. -/
private theorem reserve (L : Broom G (if m%2=1 then X else Y) 1 s 0)
    (B : Broom G Y s t r) (sep : Disjoint L.footprint B.footprint)
    (hXY : Disjoint X Y) (hX : gluePool s t m r ≤ X.card) (hY : gluePool s t m r ≤ Y.card) :
    ∃ f : Base s t m r ↪ V,
      (∀ n, f (left n) = L.emb n) ∧ (∀ n, f (right n) = B.emb n) ∧
      ∀ (e : Pair s t) (k : Fin (m+1)), f (junction e k) ∈ side X Y m k.val := by
  classical
  let terminals := L.footprint ∪ B.footprint
  have hterm : terminals.card ≤ (1+s)+(1+t+t*(s*r)) := by
    simpa [terminals] using card_union_le L.footprint B.footprint
  have pool (Q : Finset V) (hQ : gluePool s t m r ≤ Q.card) :
      ∃ g : Hub s t m ↪ V, ∀ u, g u ∈ Q ∧ g u ∉ terminals := by
    have hsize : Fintype.card (Hub s t m) ≤ (Q \ terminals).card := by
      apply (card_hub_le.trans ?_).trans (le_card_sdiff terminals Q)
      unfold gluePool at hQ; omega
    obtain ⟨g,hg⟩ := Function.Embedding.exists_of_card_le_finset hsize
    exact ⟨g, fun u => mem_sdiff.mp (hg ⟨u,rfl⟩)⟩
  obtain ⟨fx,hx⟩ := pool X hX
  obtain ⟨fy,hy⟩ := pool Y hY
  let wantsX (u : Hub s t m) := (m-(u.2.val+1))%2=1
  let pick (u : Hub s t m) := if wantsX u then fx u else fy u
  have hne (u v) : fx u ≠ fy v := fun he => disjoint_left.mp hXY (he ▸ (hx u).1) (hy v).1
  have hpi : Function.Injective pick := by
    intro u v he
    dsimp only [pick] at he
    split_ifs at he with h1 h2 h3
    · exact fx.injective he
    · exact (hne _ _ he).elim
    · exact (hne _ _ he.symm).elim
    · exact fy.injective he
  let ft := sumEmb L.emb B.emb (fun a b he => disjoint_left.mp sep (he ▸ L.mem_footprint a)
    (B.mem_footprint b))
  have hft (z) : ft z ∈ terminals := by
    cases z with
    | inl a => exact mem_union_left _ (L.mem_footprint a)
    | inr b => exact mem_union_right _ (B.mem_footprint b)
  have hpout (u) : pick u ∉ terminals := by
    dsimp only [pick]; split
    · exact (hx _).2
    · exact (hy _).2
  let f := sumEmb ft ⟨pick,hpi⟩ (fun z u (he : ft z = pick u) => hpout u (he ▸ hft z))
  refine ⟨f, fun _ => rfl, fun _ => rfl, ?_⟩
  intro e k
  unfold junction
  split_ifs with h0 hm
  · change L.branch e.1 ∈ side X Y m k.val
    simpa [side,h0] using L.branch_mem_zero (by decide) e.1
  · change B.arm e.2 e.1 (Fin.last r) ∈ side X Y m k.val
    simpa [side,hm] using B.leaf_mem e.2 e.1
  · let u : Hub s t m := (e, ⟨k.val-1, by have := k.isLt; omega⟩)
    have hu : u.2.val + 1 = k.val := by dsimp [u]; omega
    change pick u ∈ side X Y m k.val
    simp only [pick, wantsX, hu, side]
    split
    · exact (hx _).1
    · exact (hy _).1

/-- Finite greedy packing with a different local specification at every index. -/
private theorem packFin {A : Type} [Fintype A] (n : ℕ) (P : Fin n → (A → V) → Prop)
    (pick : ∀ i (S : Finset V), S.card ≤ n * Fintype.card A →
      ∃ e : A ↪ V, P i e ∧ ∀ a, e a ∉ S) :
    ∃ f : Fin n × A ↪ V, ∀ i, P i (fun a => f (i,a)) := by
  induction n with
  | zero => exact ⟨⟨fun z => z.1.elim0, fun {z} => z.1.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    have hle := Nat.mul_le_mul_right (Fintype.card A) (Nat.le_succ n)
    obtain ⟨f,hf⟩ := ih (fun i => P i.succ) fun i S hS => pick i.succ S (hS.trans hle)
    obtain ⟨g,hg,hn⟩ := pick 0 (univ.map f) (by simpa using hle)
    have hne (a i b) : g a ≠ f (i,b) := fun he => hn a (he ▸ mem_map.mpr ⟨_,mem_univ _,rfl⟩)
    let fs : Fin (n+1) → A → V := Fin.cons g (fun i a => f (i,a))
    refine ⟨⟨fun z => fs z.1 z.2, ?_⟩, Fin.cases hg hf⟩
    rintro ⟨i,a⟩ ⟨j,b⟩
    induction i using Fin.cases <;> induction j using Fin.cases
    · intro he; exact congrArg (fun a => (0,a)) (g.injective he)
    · exact fun he => (hne _ _ _ he).elim
    · exact fun he => (hne _ _ _ he.symm).elim
    · intro he; exact congrArg (fun z : Fin n × A => (z.1.succ,z.2)) (f.injective he)

private theorem packFam {I A : Type} [Fintype I] [Fintype A] (P : I → (A → V) → Prop)
    (pick : ∀ i (S : Finset V), S.card ≤ Fintype.card I * Fintype.card A →
      ∃ e : A ↪ V, P i e ∧ ∀ a, e a ∉ S) :
    ∃ f : I × A ↪ V, ∀ i, P i (fun a => f (i,a)) := by
  let e := Fintype.equivFin I
  obtain ⟨f,hf⟩ := packFin _ (fun i => P (e.symm i)) fun i S => pick (e.symm i) S
  refine ⟨(e.toEmbedding.prodMap (.refl A)).trans f, fun i => ?_⟩
  change P i (fun a => f (e i,a))
  simpa only [Equiv.symm_apply_apply] using hf (e i)

private theorem reverseRich {x y : V} (rich : GlueRich G h R x y) : GlueRich G h R y x := by
  intro S hS
  obtain ⟨p,valid,hfirst,hlast,havoid⟩ := rich S hS
  refine ⟨fun i => p i.rev, ⟨valid.1.comp Fin.rev_injective, fun k => ?_⟩,
    by simpa using hlast, by simpa using hfirst, ?_⟩
  · simpa only [Fin.rev_castSucc, Fin.rev_succ] using (valid.2 k.rev).symm
  · intro i hi hl; exact havoid i.rev (by change 0 < h+1-(i.val+1); omega)
      (by change h+1-(i.val+1) < h; omega)

private theorem nextRich {a b : V} (u : Fin m) (ha : a ∈ side X Y m u.val)
    (hb : b ∈ side X Y m (u.val+1)) (rich : ∀ x ∈ X, ∀ y ∈ Y, GlueRich G h R x y) :
    GlueRich G h R a b := by
  have hu := u.isLt
  by_cases hx : (m-u.val)%2=1
  · have hy : ¬ (m-(u.val+1))%2=1 := by omega
    exact rich a (by simpa [side,hx] using ha) b (by simpa [side,hy] using hb)
  · have hy : (m-(u.val+1))%2=1 := by omega
    exact reverseRich (rich b (by simpa [side,hy] using hb) a (by simpa [side,hx] using ha))

/-- Select all vertices of the disjoint-union model at once. In particular,
`f` is injective even across *different* chains, hops, brooms and pools. -/
theorem realize (L : Broom G (if m%2=1 then X else Y) 1 s 0) (B : Broom G Y s t r)
    (sep : Disjoint L.footprint B.footprint) (hXY : Disjoint X Y)
    (hX : gluePool s t m r ≤ X.card) (hY : gluePool s t m r ≤ Y.card)
    (hR : glueBound s t m h r ≤ R) (rich : ∀ x ∈ X, ∀ y ∈ Y, GlueRich G h R x y) :
    ∃ f : Role s t m h r ↪ V,
      (∀ n, f (.inl (left n)) = L.emb n) ∧ (∀ n, f (.inl (right n)) = B.emb n) ∧
      ∀ (e : Pair s t) (u : Fin m) (k : Fin h),
        G.Adj (f (onHop e u k.castSucc)) (f (onHop e u k.succ)) := by
  classical
  obtain ⟨base, hL, hB, hside⟩ := reserve L B sep hXY hX hY
  let D := univ.map base
  let a (z : Hop s t m) := base (junction z.1 z.2.castSucc)
  let b (z : Hop s t m) := base (junction z.1 z.2.succ)
  let P (z : Hop s t m) (mid : Fin (h-1) → V) := (∀ k, mid k ∉ D) ∧ ∀ k : Fin h,
    G.Adj (interp (a z) (b z) mid k.castSucc) (interp (a z) (b z) mid k.succ)
  obtain ⟨g,hg⟩ : ∃ g : Hop s t m × Fin (h-1) ↪ V, ∀ z, P z (fun l => g (z,l)) := by
    apply packFam P
    intro z S hS
    have hD : D.card ≤ gluePool s t m r := by simpa [D] using (card_base_le (s:=s) (t:=t) (m:=m) (r:=r))
    have hs' : S.card ≤ s*t*m*h := by
      simp only [Hop, Pair, Fintype.card_prod, Fintype.card_fin] at hS
      exact hS.trans (Nat.mul_le_mul_left _ (Nat.sub_le h 1))
    have hsize := (card_union_le D S).trans ((Nat.add_le_add hD hs').trans hR)
    have hab : GlueRich G h R (a z) (b z) := nextRich z.2
      (hside z.1 z.2.castSucc) (hside z.1 z.2.succ) rich
    obtain ⟨p,valid,hfirst,hlast,havoid⟩ := hab _ hsize
    let off (l : Fin (h-1)) : Fin (h+1) := ⟨l.val+1, by have := l.isLt; omega⟩
    let mid : Fin (h-1) ↪ V := ⟨fun l => p (off l), valid.1.comp (fun i j he =>
      Fin.ext (Nat.add_right_cancel (congrArg Fin.val he)))⟩
    have hn (l) : mid l ∉ D ∪ S := havoid _ (by dsimp [off]; omega)
      (by have := l.isLt; dsimp [off]; omega)
    have heq (k : Fin (h+1)) : interp (a z) (b z) mid k = p k := by
      unfold interp
      split_ifs with h0 hl
      · exact hfirst.symm.trans (congrArg p (Fin.ext h0.symm))
      · exact hlast.symm.trans (congrArg p (Fin.ext hl.symm))
      · apply congrArg p; apply Fin.ext; dsimp [off]; omega
    exact ⟨mid, ⟨fun l hl => hn l (mem_union_left _ hl),
      fun k => by rw [heq,heq]; exact valid.2 k⟩, fun l hl => hn l (mem_union_right _ hl)⟩
  let f := sumEmb base g (fun n z he => (hg z.1).1 z.2 (show g z ∈ D from
    he ▸ mem_map.mpr ⟨n,mem_univ _,rfl⟩))
  have heq (e : Pair s t) (u : Fin m) (k : Fin (h+1)) : f (onHop e u k) =
      interp (a (e,u)) (b (e,u)) (fun l => g ((e,u),l)) k := by
    simp only [onHop, interp]; split_ifs <;> rfl
  refine ⟨f,hL,hB, fun e u k => ?_⟩
  rw [heq,heq]; exact (hg (e,u)).2 k

end Glue
end Erdos571.Heavy
