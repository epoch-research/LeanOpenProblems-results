import Submission.AnchoredGraph
import Submission.LevelledTree
import Submission.FinitePacking

/-!
# The two-anchor scaffold

For `k ≥ ell ≥ 2` and `s,t ≥ 1`, `exists_scaffold` gives fixed constants
`W,M,R` and `T : LevelledTree (Fin W) ell`, uniformly over all host graphs.
Here `M = s + k*s*t` and `R = W + M + k*s*t + 2`. An injective parent-edge
copy of T, disjoint from a vertex v and its M reserved neighbors S, forces
`Q_k(K_{s,t})` if every S-by-leaf pair supplies length-ell paths avoiding any
forbidden set of fewer than R vertices internally.

* `exists_scaffold_of_packing` is the formulation with more than R pairwise
  internally disjoint paths for each pair. Families for different pairs need
  not be compatible. `avoidingPaths_of_disjoint_family` is the packing bridge.
* `Parameters.tree` exposes the sum-tagged padded-broom construction directly;
  `Parameters.finTree` is its fixed relabeling. `leaf_iff` and `finTree_leaf_iff`
  identify rooted leaves exactly with the final level. `W_eq` counts the tree.
* `realize_links` chooses all rich links with globally fresh interiors.
  `template_injective` proves all scaffold collision exclusions through a
  coordinate decoder, and `point_segment` verifies the exact path lengths.

The scaffold has a padded beta-broom, a padded alpha-star, and kst private
spare arms. The alpha-star is retained (but unused) when the quotient is odd;
this harmless enlargement makes the finite vertex type uniform. Remainder
zero, either quotient parity, and beta at the tree root are all included.
Containment is ordinary, not induced; no host nonedges are prescribed. The
host theorems do not even require finiteness of the host vertex type.
-/

namespace Erdos571Proof
namespace AnchoredScaffold

open SimpleGraph

/-- The Euclidean-division parameters of a scaffold. -/
structure Parameters where
  ell : ℕ
  j : ℕ
  i : ℕ
  s : ℕ
  t : ℕ
  ell_ge_two : 2 ≤ ell
  j_pos : 0 < j
  i_lt : i < ell
  s_pos : 0 < s
  t_pos : 0 < t

namespace Parameters

variable (d : Parameters)

def k : ℕ := d.j * d.ell + d.i
abbrev Pair := Fin d.s × Fin d.t
/-- There are `kst` slots. Only some of them are used as chain stations. -/
abbrev Slot := d.Pair × Fin d.k
abbrev SCoord := Fin d.s ⊕ d.Slot

def M : ℕ := d.s + d.k * d.s * d.t

/-- Root, beta padding, b-vertices, broom legs, alpha padding, a-leaves,
and spare arms, with disjoint sum tags. Padding indices start at depth one. -/
abbrev Node := Unit ⊕ (Fin (d.ell - d.i - 1) ⊕ (Fin d.t ⊕
  ((d.Pair × Fin d.i) ⊕ (Fin (d.ell - 1) ⊕ (Fin d.s ⊕ (d.Slot × Fin d.ell))))))

namespace Node

abbrev root : d.Node := .inl ()
abbrev betaPad (h : Fin (d.ell - d.i - 1)) : d.Node := .inr (.inl h)
abbrev b (b : Fin d.t) : d.Node := .inr (.inr (.inl b))
abbrev leg (e : d.Pair) (h : Fin d.i) : d.Node := .inr (.inr (.inr (.inl (e, h))))
abbrev alphaPad (h : Fin (d.ell - 1)) : d.Node := .inr (.inr (.inr (.inr (.inl h))))
abbrev a (a : Fin d.s) : d.Node := .inr (.inr (.inr (.inr (.inr (.inl a)))))
abbrev spare (q : d.Slot) (h : Fin d.ell) : d.Node :=
  .inr (.inr (.inr (.inr (.inr (.inr (q, h))))))

def beta : d.Node :=
  if h : d.ell - d.i - 1 = 0 then root d
  else betaPad d ⟨d.ell - d.i - 2, by omega⟩

def alpha : d.Node := alphaPad d ⟨d.ell - 2, by have := d.ell_ge_two; omega⟩

def depth : d.Node → ℕ
  | .inl _ => 0
  | .inr (.inl h) => h.val + 1
  | .inr (.inr (.inl _)) => d.ell - d.i
  | .inr (.inr (.inr (.inl (_, h)))) => d.ell - d.i + h.val + 1
  | .inr (.inr (.inr (.inr (.inl h)))) => h.val + 1
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => d.ell
  | .inr (.inr (.inr (.inr (.inr (.inr (_, h)))))) => h.val + 1

def parent : d.Node → d.Node
  | .inl _ => root d
  | .inr (.inl h) =>
      if hz : h.val = 0 then root d else betaPad d ⟨h.val - 1, by omega⟩
  | .inr (.inr (.inl _b)) => beta d
  | .inr (.inr (.inr (.inl (e, h)))) =>
      if hz : h.val = 0 then b d e.2 else leg d e ⟨h.val - 1, by omega⟩
  | .inr (.inr (.inr (.inr (.inl h)))) =>
      if hz : h.val = 0 then root d else alphaPad d ⟨h.val - 1, by omega⟩
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => alpha d
  | .inr (.inr (.inr (.inr (.inr (.inr (q, h)))))) =>
      if hz : h.val = 0 then root d else spare d q ⟨h.val - 1, by omega⟩

@[simp] theorem depth_beta : depth d (beta d) = d.ell - d.i - 1 := by
  unfold beta
  split <;> simp_all [depth]
  omega

@[simp] theorem depth_alpha : depth d (alpha d) = d.ell - 1 := by
  have := d.ell_ge_two
  simp only [alpha, depth]
  omega

theorem depth_le (x : d.Node) : depth d x ≤ d.ell := by
  have := d.i_lt
  rcases x with _ | (h | (b | (⟨e, h⟩ | (h | (a | ⟨q, h⟩))))) <;>
    simp only [depth] <;> omega

theorem depth_parent (x : d.Node) (hx : x ≠ root d) :
    depth d (parent d x) + 1 = depth d x := by
  have := d.i_lt
  have := d.ell_ge_two
  rcases x with u | (h | (b | (⟨e, h⟩ | (h | (a | ⟨q, h⟩)))))
  · cases u; exact (hx rfl).elim
  · simp only [parent]
    split <;> simp_all [depth]
    all_goals omega
  · change depth d (beta d) + 1 = d.ell - d.i
    rw [depth_beta]; omega
  · simp only [parent]
    split <;> simp_all [depth]
    all_goals omega
  · simp only [parent]
    split <;> simp_all [depth]
    all_goals omega
  · change depth d (alpha d) + 1 = d.ell
    rw [depth_alpha]; omega
  · simp only [parent]
    split <;> simp_all [depth]
    all_goals omega

/-- Every vertex below the final level has a child. -/
theorem exists_child (x : d.Node) (hx : depth d x < d.ell) :
    ∃ y : d.Node, y ≠ root d ∧ parent d y = x := by
  have hell := d.ell_ge_two
  have hi := d.i_lt
  have hs := d.s_pos
  have ht := d.t_pos
  rcases x with u | (h | (b | (⟨e, h⟩ | (h | (a | ⟨q, h⟩)))))
  · cases u
    exact ⟨alphaPad d ⟨0, by omega⟩, by simp [root, alphaPad], by simp [parent]⟩
  · by_cases hh : h.val + 1 < d.ell - d.i - 1
    · refine ⟨betaPad d ⟨h.val + 1, hh⟩, by simp [root, betaPad], ?_⟩
      simp [parent]
    · refine ⟨Node.b d ⟨0, ht⟩, by simp [root, Node.b], ?_⟩
      simp only [parent, beta]
      split
      · omega
      · congr 2
        omega
  · have hip : 0 < d.i := by simp only [depth] at hx; omega
    exact ⟨leg d (⟨0, hs⟩, b) ⟨0, hip⟩, by simp [root, leg], by simp [parent]⟩
  · have hh : h.val + 1 < d.i := by simp only [depth] at hx; omega
    refine ⟨leg d e ⟨h.val + 1, hh⟩, by simp [root, leg], ?_⟩
    simp [parent]
  · by_cases hh : h.val + 1 < d.ell - 1
    · refine ⟨alphaPad d ⟨h.val + 1, hh⟩, by simp [root, alphaPad], ?_⟩
      simp [parent]
    · refine ⟨Node.a d ⟨0, hs⟩, by simp [root, Node.a], ?_⟩
      simp only [parent, alpha]
      congr 5
      omega
  · simp [depth] at hx
  · have hh : h.val + 1 < d.ell := hx
    refine ⟨spare d q ⟨h.val + 1, hh⟩, by simp [root, spare], ?_⟩
    simp [parent]

end Node

/-- The explicit finite levelled tree, in the general parent/depth API. -/
def tree : LevelledTree d.Node d.ell where
  root := Node.root d
  parent := Node.parent d
  depth := Node.depth d
  depth_root := rfl
  depth_le := Node.depth_le d
  depth_parent := Node.depth_parent d

/-- Rooted leaves are exactly the vertices on the last level. -/
theorem leaf_iff (x : d.Node) :
    (¬ ∃ y, y ≠ d.tree.root ∧ d.tree.parent y = x) ↔ d.tree.depth x = d.ell := by
  constructor
  · intro h
    change Node.depth d x = d.ell
    have hle := Node.depth_le d x
    by_contra hn
    exact h (Node.exists_child d x (by omega))
  · rintro hx ⟨y, hy, hp⟩
    have hd := d.tree.depth_parent y hy
    have hl := d.tree.depth_le y
    rw [hp, hx] at hd
    omega

def W : ℕ := Fintype.card d.Node
def R : ℕ := d.W + d.M + d.k * d.s * d.t + 2

@[simp] theorem card_slot : Fintype.card d.Slot = d.k * d.s * d.t := by
  simp [Slot, Pair, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

@[simp] theorem card_scoord : Fintype.card d.SCoord = d.M := by
  simp [SCoord, M, Slot, Pair, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem W_eq : d.W = 1 + (d.ell - d.i - 1) + d.t + d.s * d.t * d.i +
    (d.ell - 1) + d.s + d.k * d.s * d.t * d.ell := by
  simp [W, Node, Pair, Nat.add_assoc, Slot, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

end Parameters

/-- Position of a private vertex on a length-`ell` path. -/
def innerPos {ell : ℕ} (h : Fin (ell - 1)) : Fin (ell + 1) :=
  ⟨h.val + 1, by omega⟩

theorem innerPos_injective (ell : ℕ) : Function.Injective (@innerPos ell) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [innerPos] at this
  omega

/-- Finite set of internal vertices, not including either endpoint. -/
noncomputable def interiors {V : Type*} {G : SimpleGraph V} {ell : ℕ}
    (p : Path G ell) : Finset V := by
  classical
  exact Finset.univ.image (fun h : Fin (ell - 1) => p (innerPos h))

@[simp] theorem mem_interiors {V : Type*} {G : SimpleGraph V} {ell : ℕ}
    (p : Path G ell) (v : V) :
    v ∈ interiors p ↔ ∃ h : Fin (ell - 1), p (innerPos h) = v := by
  classical
  simp [interiors]

@[simp] theorem card_interiors {V : Type*} {G : SimpleGraph V} {ell : ℕ}
    (p : Path G ell) : (interiors p).card = ell - 1 := by
  classical
  change (Finset.univ.image (p.toFun ∘ innerPos)).card = ell - 1
  rw [Finset.card_image_of_injective _ (p.injective.comp (innerPos_injective ell))]
  simp

/-- The useful strong form of richness. Forbidden endpoints are permitted:
only internal vertices are required to avoid the forbidden set. -/
def AvoidingPaths {V : Type*} (G : SimpleGraph V) (ell R : ℕ) (x y : V) : Prop :=
  ∀ F : Finset V, F.card < R → ∃ p : Path G ell,
    p.initial = x ∧ p.terminal = y ∧
      ∀ h : Fin (ell - 1), p (innerPos h) ∉ F

theorem AvoidingPaths.symm {V : Type*} {G : SimpleGraph V} {ell R : ℕ} {x y : V}
    (h : AvoidingPaths G ell R x y) : AvoidingPaths G ell R y x := by
  intro F hF
  obtain ⟨p, hp, hq, ha⟩ := h F hF
  refine ⟨p.reverse, by simpa, by simpa, ?_⟩
  intro a
  let b : Fin (ell - 1) := ⟨ell - 2 - a.val, by omega⟩
  have heq : (innerPos a).rev = innerPos b := by
    apply Fin.ext
    simp only [Fin.val_rev, innerPos, b]
    omega
  simpa only [Path.reverse_apply, heq] using ha b

/-- A family of more than `R` pairwise internally disjoint paths supplies the
strong avoidance property. This is the bridge from finite path packing. -/
theorem avoidingPaths_of_disjoint_family {V : Type*} {G : SimpleGraph V} {ell R : ℕ}
    {x y : V} (A : Finset (Path G ell))
    (hstart : ∀ p ∈ A, p.initial = x) (hend : ∀ p ∈ A, p.terminal = y)
    (hpair : (A : Set (Path G ell)).PairwiseDisjoint interiors)
    (hcard : R < A.card) : AvoidingPaths G ell R x y := by
  classical
  intro F hF
  have hd (v : V) : (A.filter (fun p => v ∈ interiors p)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    obtain ⟨hpA, hpv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqA, hqv⟩ := Finset.mem_filter.mp hq
    by_contra hpq
    exact Finset.disjoint_left.mp (hpair hpA hqA hpq) hpv hqv
  have hb := card_filter_not_disjoint_le A interiors F 1 (fun v _ => hd v)
  obtain ⟨p, hp, ha⟩ : ∃ p ∈ A, Disjoint F (interiors p) := by
    by_contra hn
    have heq : A.filter (fun p => ¬ Disjoint F (interiors p)) = A := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      exact fun hh => hn ⟨p, hp, hh⟩
    rw [heq] at hb
    omega
  refine ⟨p, hstart p hp, hend p hp, ?_⟩
  intro a haF
  exact Finset.disjoint_left.mp ha haF ((mem_interiors p _).mpr ⟨a, rfl⟩)

/-- The vertex at a position on an abstract link. All private link vertices
have their own sum tag. -/
def segment {B I : Type*} (a b : I → B) (ell : ℕ) (e : I) (h : Fin (ell + 1)) :
    B ⊕ (I × Fin (ell - 1)) :=
  if h0 : h.val = 0 then .inl (a e)
  else if h1 : h.val = ell then .inl (b e)
  else .inr (e, ⟨h.val - 1, by omega⟩)

/-- Realize finitely many prescribed links simultaneously. No restrictions on
coincidences among their endpoints are needed; private vertices avoid *all*
base vertices and are globally distinct. -/
theorem realize_links {B I V : Type*} [Fintype B] [Fintype I]
    {G : SimpleGraph V} {ell R : ℕ} (g : B ↪ V) (a b : I → B)
    (hrich : ∀ e, AvoidingPaths G ell R (g (a e)) (g (b e)))
    (hR : Fintype.card B + Fintype.card I * (ell - 1) < R) :
    ∃ r : (B ⊕ (I × Fin (ell - 1))) ↪ V,
      (∀ x, r (.inl x) = g x) ∧
      ∀ (e : I) (h : Fin ell),
        G.Adj (r (segment a b ell e h.castSucc)) (r (segment a b ell e h.succ)) := by
  classical
  let base : Finset V := Finset.univ.image g
  have hbase : base.card = Fintype.card B := by
    simp [base, Finset.card_image_of_injective _ g.injective]
  have hRp : 0 < R := by omega
  choose P₀ hP₀ using fun e => hrich e ∅ (by simpa using hRp)
  have aux (A : Finset I) : ∃ P : I → Path G ell,
      (∀ e ∈ A, (P e).initial = g (a e) ∧ (P e).terminal = g (b e)) ∧
      (∀ e ∈ A, ∀ h : Fin (ell - 1), ∀ x : B, P e (innerPos h) ≠ g x) ∧
      (∀ e ∈ A, ∀ f ∈ A, ∀ h l : Fin (ell - 1),
        P e (innerPos h) = P f (innerPos l) → e = f ∧ h = l) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨P₀, by simp, by simp, by simp⟩
    | @insert e A he ih =>
      obtain ⟨P, hends, havoid, hinj⟩ := ih
      let U := base ∪ A.biUnion (fun f => interiors (P f))
      have hU : U.card < R := by
        calc
          U.card ≤ base.card + (A.biUnion (fun f => interiors (P f))).card :=
            Finset.card_union_le _ _
          _ ≤ Fintype.card B + A.card * (ell - 1) := by
            rw [hbase]
            exact Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _
              (fun f _ => le_of_eq (card_interiors (P f)))) _
          _ ≤ Fintype.card B + Fintype.card I * (ell - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_univ A)) _
          _ < R := hR
      obtain ⟨p, hp, hq, ha⟩ := hrich e U hU
      have hb (h : Fin (ell - 1)) (x : B) : p (innerPos h) ≠ g x := by
        intro hh
        apply ha h
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hh.symm⟩
      have hf (f : I) (hf : f ∈ A) (h l : Fin (ell - 1)) :
          p (innerPos h) ≠ P f (innerPos l) := by
        intro hh
        apply ha h
        apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        exact ⟨f, hf, (mem_interiors (P f) _).mpr ⟨l, hh.symm⟩⟩
      refine ⟨Function.update P e p, ?_, ?_, ?_⟩
      · intro f hfA
        rcases Finset.mem_insert.mp hfA with rfl | hfA
        · simpa using And.intro hp hq
        · have hfe : f ≠ e := fun h => he (h ▸ hfA)
          simpa only [Function.update_of_ne hfe] using hends f hfA
      · intro f hfA h x
        rcases Finset.mem_insert.mp hfA with rfl | hfA
        · simpa using hb h x
        · have hfe : f ≠ e := fun h => he (h ▸ hfA)
          simpa only [Function.update_of_ne hfe] using havoid f hfA h x
      · intro f hfA f' hf'A h l hh
        by_cases hfe : f = e <;> by_cases hf'e : f' = e
        · subst f; subst f'
          simp only [Function.update_self] at hh
          exact ⟨rfl, innerPos_injective ell (p.injective hh)⟩
        · subst f
          simp only [Function.update_self, Function.update_of_ne hf'e] at hh
          exact (hf f' (Finset.mem_of_mem_insert_of_ne hf'A hf'e) h l hh).elim
        · subst f'
          simp only [Function.update_self, Function.update_of_ne hfe] at hh
          exact (hf f (Finset.mem_of_mem_insert_of_ne hfA hfe) l h hh.symm).elim
        · simp only [Function.update_of_ne hfe, Function.update_of_ne hf'e] at hh
          exact hinj f (Finset.mem_of_mem_insert_of_ne hfA hfe)
            f' (Finset.mem_of_mem_insert_of_ne hf'A hf'e) h l hh
  obtain ⟨P, hends, havoid, hinj⟩ := aux Finset.univ
  let rfun : B ⊕ (I × Fin (ell - 1)) → V := Sum.elim g (fun z => P z.1 (innerPos z.2))
  have hr : Function.Injective rfun := by
    rintro (x | ⟨e, h⟩) (y | ⟨f, l⟩) hh
    · exact congrArg Sum.inl (g.injective hh)
    · exact (havoid f (Finset.mem_univ _) l x hh.symm).elim
    · exact (havoid e (Finset.mem_univ _) h y hh).elim
    · obtain ⟨rfl, rfl⟩ := hinj e (Finset.mem_univ _) f (Finset.mem_univ _) h l hh
      rfl
  let r : (B ⊕ (I × Fin (ell - 1))) ↪ V := ⟨rfun, hr⟩
  have heval (e : I) (h : Fin (ell + 1)) : r (segment a b ell e h) = P e h := by
    unfold segment
    split
    · rename_i h0
      have hh : h = 0 := Fin.ext h0
      subst h
      exact (hends e (Finset.mem_univ _)).1.symm
    · split
      · rename_i h1
        have hh : h = Fin.last ell := Fin.ext h1
        subst h
        exact (hends e (Finset.mem_univ _)).2.symm
      · change P e (innerPos _) = P e h
        congr 1
        apply Fin.ext
        simp only [innerPos]
        omega
  refine ⟨r, fun _ => rfl, ?_⟩
  intro e h
  rw [heval, heval]
  exact (P e).adj h

namespace Parameters

variable (d : Parameters)

theorem ell_pos : 0 < d.ell := by have := d.ell_ge_two; omega

theorem j_le_k : d.j ≤ d.k := by
  have := d.ell_ge_two
  unfold k
  nlinarith

theorem k_pos : 0 < d.k := lt_of_lt_of_le d.j_pos d.j_le_k

/-- Vertices already supplied by the host: v, the reserved neighbors, and the tree. -/
abbrev Base := Unit ⊕ (d.SCoord ⊕ d.Node)

namespace Base
abbrev v : d.Base := .inl ()
abbrev s (x : d.SCoord) : d.Base := .inr (.inl x)
abbrev tree (x : d.Node) : d.Base := .inr (.inr x)
end Base

abbrev Link := d.Pair × Fin d.j
abbrev Expanded := d.Base ⊕ (d.Link × Fin (d.ell - 1))

def alphaBase : d.Base :=
  if d.j % 2 = 1 then Base.v d else Base.tree d (Node.alpha d)

def aBase (a : Fin d.s) : d.Base :=
  if d.j % 2 = 1 then Base.s d (.inl a) else Base.tree d (Node.a d a)

abbrev betaBase : d.Base := Base.tree d (Node.beta d)
abbrev bBase (b : Fin d.t) : d.Base := Base.tree d (Node.b d b)

/-- A point at distance h from b on a broom leg. At h=0 it is b itself,
independent of a; this is important when the remainder is zero. -/
def tail (e : d.Pair) (h : Fin (d.i + 1)) : d.Node :=
  if h0 : h.val = 0 then Node.b d e.2 else Node.leg d e ⟨h.val - 1, by omega⟩

@[simp] theorem tail_zero (e : d.Pair) : d.tail e 0 = Node.b d e.2 := by simp [tail]

@[simp] theorem tail_succ (e : d.Pair) (h : Fin d.i) :
    d.tail e h.succ = Node.leg d e h := by simp [tail]

theorem tail_parent (e : d.Pair) (h : Fin d.i) :
    d.tree.parent (Node.leg d e h) = d.tail e h.castSucc := by
  simp only [tree, Node.parent, tail, Fin.val_castSucc]

@[simp] theorem tail_last_depth (e : d.Pair) :
    d.tree.depth (d.tail e (Fin.last d.i)) = d.ell := by
  have := d.i_lt
  simp only [tail, Fin.val_last]
  split <;> simp_all [tree, Node.depth]
  all_goals omega

def stationSlot (e : d.Pair) (q : Fin d.j) : d.Slot :=
  (e, ⟨q.val - 1, by have := d.j_le_k; omega⟩)

def station (e : d.Pair) (q : Fin d.j) : d.Base :=
  if q.val = 0 then d.aBase e.1
  else if (d.j + q.val) % 2 = 1 then Base.s d (.inr (d.stationSlot e q))
  else Base.tree d (Node.spare d (d.stationSlot e q)
    ⟨d.ell - 1, by have := d.ell_pos; omega⟩)

/-- The successive endpoints of a chain of j rich links. -/
def endpoint (e : d.Pair) (q : Fin (d.j + 1)) : d.Base :=
  if hq : q.val = d.j then Base.tree d (d.tail e (Fin.last d.i))
  else d.station e ⟨q.val, by omega⟩

@[simp] theorem endpoint_castSucc (e : d.Pair) (q : Fin d.j) :
    d.endpoint e q.castSucc = d.station e q := by
  simp [endpoint, Nat.ne_of_lt q.isLt]

@[simp] theorem endpoint_last (e : d.Pair) :
    d.endpoint e (Fin.last d.j) = Base.tree d (d.tail e (Fin.last d.i)) := by
  simp [endpoint]

def left (e : d.Link) : d.Base := d.endpoint e.1 e.2.castSucc
def right (e : d.Link) : d.Base := d.endpoint e.1 e.2.succ

/-- Position p on the eventual k-edge path: whole ell-blocks first, then the
reversed broom leg. Internal block boundaries use the fresh station slots. -/
def point (e : d.Pair) (p : Fin (d.k + 1)) : d.Expanded :=
  if hp : p.val < d.j * d.ell then
    if hr : p.val % d.ell = 0 then
      .inl (d.station e ⟨p.val / d.ell, (Nat.div_lt_iff_lt_mul d.ell_pos).mpr hp⟩)
    else .inr ((e, ⟨p.val / d.ell, (Nat.div_lt_iff_lt_mul d.ell_pos).mpr hp⟩),
      ⟨p.val % d.ell - 1, by have := Nat.mod_lt p.val d.ell_pos; omega⟩)
  else .inl (Base.tree d (d.tail e ⟨d.k - p.val, by
    have := p.isLt
    have hk : d.k = d.j * d.ell + d.i := rfl
    omega⟩))

@[simp] theorem point_zero (e : d.Pair) : d.point e 0 = .inl (d.aBase e.1) := by
  have hjell : 0 < d.j * d.ell := Nat.mul_pos d.j_pos d.ell_pos
  simp [point, hjell, station]

@[simp] theorem point_last (e : d.Pair) :
    d.point e (Fin.last d.k) = .inl (d.bBase e.2) := by
  have h : ¬ d.k < d.j * d.ell := by unfold k; omega
  simp [point, h, tail, bBase]

/-- Decoder into an unconstrained coordinate type. It is deliberately not
injective on unused padding. A left-inverse on the selected Q vertices proves
all the needed collision exclusions at once. -/
abbrev Code := Bool ⊕ ((Fin d.s ⊕ Fin d.t) ⊕ (d.Pair × ℕ))

def decodeNode : d.Node → d.Code
  | .inl _ => .inl true
  | .inr (.inl _) => .inl true
  | .inr (.inr (.inl b)) => .inr (.inl (.inr b))
  | .inr (.inr (.inr (.inl (e, h)))) => .inr (.inr (e, d.k - (h.val + 1)))
  | .inr (.inr (.inr (.inr (.inl _)))) => .inl false
  | .inr (.inr (.inr (.inr (.inr (.inl a))))) => .inr (.inl (.inl a))
  | .inr (.inr (.inr (.inr (.inr (.inr ((e, q), _)))))) =>
      .inr (.inr (e, (q.val + 1) * d.ell))

def decodeBase : d.Base → d.Code
  | .inl _ => .inl false
  | .inr (.inl (.inl a)) => .inr (.inl (.inl a))
  | .inr (.inl (.inr (e, q))) => .inr (.inr (e, (q.val + 1) * d.ell))
  | .inr (.inr x) => d.decodeNode x

def decode : d.Expanded → d.Code
  | .inl x => d.decodeBase x
  | .inr ((e, q), h) => .inr (.inr (e, q.val * d.ell + h.val + 1))

@[simp] theorem decode_alpha : d.decodeBase d.alphaBase = .inl false := by
  unfold alphaBase
  split <;> rfl

@[simp] theorem decode_beta : d.decodeBase d.betaBase = .inl true := by
  unfold betaBase Node.beta
  split <;> rfl

@[simp] theorem decode_a (a : Fin d.s) : d.decodeBase (d.aBase a) = .inr (.inl (.inl a)) := by
  unfold aBase
  split <;> rfl

@[simp] theorem decode_b (b : Fin d.t) : d.decodeBase (d.bBase b) = .inr (.inl (.inr b)) := rfl

theorem decode_station (e : d.Pair) (q : Fin d.j) (hq : 0 < q.val) :
    d.decodeBase (d.station e q) = .inr (.inr (e, q.val * d.ell)) := by
  have h0 : q.val ≠ 0 := by omega
  have hsub : q.val - 1 + 1 = q.val := by omega
  simp only [station, if_neg h0]
  split <;> simp [decodeBase, decodeNode, stationSlot, hsub]

theorem decode_tail (e : d.Pair) (h : Fin (d.i + 1)) (hh : 0 < h.val) :
    d.decodeNode (d.tail e h) = .inr (.inr (e, d.k - h.val)) := by
  have h0 : h.val ≠ 0 := by omega
  have hsub : h.val - 1 + 1 = h.val := by omega
  simp [tail, h0, decodeNode, hsub]

/-- At an interior position, the decoder recovers both the pair and position. -/
theorem decode_point_inner (e : d.Pair) (p : Fin (d.k + 1))
    (h0 : 0 < p.val) (hk : p.val < d.k) :
    d.decode (d.point e p) = .inr (.inr (e, p.val)) := by
  have hdiv := Nat.mod_add_div p.val d.ell
  rw [Nat.mul_comm d.ell] at hdiv
  unfold point
  split
  · rename_i hp
    split
    · rename_i hr
      have hq : 0 < p.val / d.ell := by
        by_contra hn
        have heq : p.val / d.ell = 0 := Nat.eq_zero_of_not_pos hn
        simp [hr, heq] at hdiv
        omega
      change d.decodeBase (d.station e _) = _
      rw [decode_station d e _ hq]
      congr 3
      dsimp only
      omega
    · rename_i hr
      change Sum.inr (Sum.inr (e, p.val / d.ell * d.ell + (p.val % d.ell - 1) + 1)) = _
      congr 3
      omega
  · change d.decodeNode (d.tail e _) = _
    rw [decode_tail d e _ (by dsimp; omega)]
    congr 3
    simp only
    omega

abbrev completeGraph : SimpleGraph (Fin d.s ⊕ Fin d.t) :=
  completeBipartiteGraph (Fin d.s) (Fin d.t)

/-- The standard Boolean coloring: left=false, right=true. -/
abbrev completeColor : d.completeGraph.Coloring Bool :=
  CompleteBipartiteGraph.bicoloring (Fin d.s) (Fin d.t)

abbrev target := AnchoredGraph.Q d.completeGraph d.completeColor d.k
abbrev TargetVertex := AnchoredGraph.QVertex d.completeGraph d.completeColor d.k

def canonicalEdge (e : d.Pair) : Subdivision.OrientedEdge d.completeGraph d.completeColor :=
  ⟨(.inl e.1, .inr e.2), by simp [completeGraph], rfl, rfl⟩

theorem canonicalEdge_bijective : Function.Bijective d.canonicalEdge := by
  constructor
  · intro e f h
    apply Prod.ext
    · exact Sum.inl.inj (congrArg (fun z => z.val.1) h)
    · exact Sum.inr.inj (congrArg (fun z => z.val.2) h)
  · rintro ⟨⟨a | b, a' | b'⟩, ha, h0, h1⟩
    · cases h1
    · exact ⟨(a, b'), rfl⟩
    · cases h0
    · cases h0

noncomputable def edgeCoordinates :
    d.Pair ≃ Subdivision.OrientedEdge d.completeGraph d.completeColor :=
  Equiv.ofBijective d.canonicalEdge d.canonicalEdge_bijective

theorem edge_first (e : Subdivision.OrientedEdge d.completeGraph d.completeColor) :
    e.val.1 = .inl (d.edgeCoordinates.symm e).1 :=
  (congrArg (fun z => z.val.1) (d.edgeCoordinates.apply_symm_apply e)).symm

theorem edge_last (e : Subdivision.OrientedEdge d.completeGraph d.completeColor) :
    e.val.2 = .inr (d.edgeCoordinates.symm e).2 :=
  (congrArg (fun z => z.val.2) (d.edgeCoordinates.apply_symm_apply e)).symm

/-- The fixed combinatorial placement of Q in the tree, station, and link tags. -/
noncomputable def template : d.TargetVertex → d.Expanded
  | .inl false => .inl d.alphaBase
  | .inl true => .inl d.betaBase
  | .inr (.inl (.inl a)) => .inl (d.aBase a)
  | .inr (.inl (.inr b)) => .inl (d.bBase b)
  | .inr (.inr (e, h)) => d.point (d.edgeCoordinates.symm e) (innerPos h)

noncomputable def targetCode : d.TargetVertex → d.Code :=
  Sum.map id (Sum.map id (fun z => (d.edgeCoordinates.symm z.1, z.2.val + 1)))

theorem targetCode_injective : Function.Injective d.targetCode := by
  unfold targetCode
  rw [Sum.map_injective, Sum.map_injective]
  refine ⟨Function.injective_id, Function.injective_id, ?_⟩
  rintro ⟨e, h⟩ ⟨f, l⟩ hh
  have he := d.edgeCoordinates.symm.injective (congrArg Prod.fst hh)
  have hl := congrArg Prod.snd hh
  have hhl : h = l := by apply Fin.ext; dsimp only at hl; omega
  exact Prod.ext he hhl

theorem decode_template (x : d.TargetVertex) : d.decode (d.template x) = d.targetCode x := by
  rcases x with b | ((a | b) | ⟨e, h⟩)
  · cases b
    · exact d.decode_alpha
    · exact d.decode_beta
  · exact d.decode_a a
  · exact d.decode_b b
  · exact d.decode_point_inner (d.edgeCoordinates.symm e) (innerPos h)
      (by simp [innerPos]) (by simp only [innerPos]; omega)

/-- Global injectivity includes both anchors, shared branch vertices, every
station, and every private vertex. In particular it handles i=0 uniformly. -/
theorem template_injective : Function.Injective d.template := by
  intro x y h
  apply d.targetCode_injective
  rw [← d.decode_template x, ← d.decode_template y, h]

theorem template_pathVertex
    (e : Subdivision.OrientedEdge d.completeGraph d.completeColor) (p : Fin (d.k + 1)) :
    d.template (AnchoredGraph.Q.pathVertex d.completeGraph d.completeColor d.k e p) =
      d.point (d.edgeCoordinates.symm e) p := by
  change d.template (.inr (Subdivision.edgeVertex d.completeGraph d.completeColor d.k e p)) = _
  unfold Subdivision.edgeVertex
  split
  · rename_i h0
    have hp : p = 0 := Fin.ext h0
    subst p
    rw [point_zero, edge_first]
    rfl
  · split
    · rename_i hk
      have hp : p = Fin.last d.k := Fin.ext hk
      subst p
      rw [point_last, edge_last]
      rfl
    · change d.point _ (innerPos _) = d.point _ p
      congr 1
      apply Fin.ext
      simp only [innerPos]
      omega

/-- Exact positions of all block boundaries, including the last boundary. -/
theorem point_mul (e : d.Pair) (q : ℕ) (hq : q ≤ d.j) :
    d.point e ⟨q * d.ell, by
      have := Nat.mul_le_mul_right d.ell hq
      have hk : d.k = d.j * d.ell + d.i := rfl
      omega⟩ = .inl (d.endpoint e ⟨q, by omega⟩) := by
  by_cases hj : q = d.j
  · subst q
    simp [point, endpoint, k, Fin.last]
  · have hlt : q < d.j := by omega
    have hm := Nat.mul_lt_mul_of_pos_right hlt d.ell_pos
    have hd := Nat.mul_div_left q d.ell_pos
    simp [point, hm, hd, endpoint, hj]

/-- A strict interior point of an ell-block has its private link tag. -/
theorem point_inside (e : d.Pair) (q : Fin d.j) (h : Fin (d.ell - 1)) :
    d.point e ⟨q.val * d.ell + h.val + 1, by
      have hh : h.val + 1 < d.ell := by omega
      have hq := q.isLt
      have hk : d.k = d.j * d.ell + d.i := rfl
      nlinarith⟩ = .inr ((e, q), h) := by
  have hh : h.val + 1 < d.ell := by omega
  have hm : q.val * d.ell + h.val + 1 < d.j * d.ell := by
    have := q.isLt
    nlinarith
  have hd : (q.val * d.ell + h.val + 1) / d.ell = q.val :=
    Nat.div_eq_of_lt_le (by omega) (by nlinarith)
  have hr : (q.val * d.ell + h.val + 1) % d.ell = h.val + 1 := by
    have hz := Nat.div_add_mod (q.val * d.ell + h.val + 1) d.ell
    rw [hd, Nat.mul_comm d.ell] at hz
    omega
  simp [point, hm, hr, hd]

/-- Compatibility of the k-path coordinate with each ell-link coordinate. -/
theorem point_segment (e : d.Pair) (q : Fin d.j) (r : Fin (d.ell + 1)) :
    d.point e ⟨q.val * d.ell + r.val, by
      have hq := q.isLt
      have hr := r.isLt
      have hk : d.k = d.j * d.ell + d.i := rfl
      nlinarith⟩ = segment d.left d.right d.ell (e, q) r := by
  by_cases h0 : r.val = 0
  · simp only [segment, h0, dif_pos, Nat.add_zero]
    exact d.point_mul e q.val (Nat.le_of_lt q.isLt)
  · by_cases h1 : r.val = d.ell
    · simp only [segment, dif_neg h0, dif_pos h1]
      have heq : q.val * d.ell + r.val = (q.val + 1) * d.ell := by rw [h1]; ring
      simp only [heq]
      exact d.point_mul e (q.val + 1) (by omega)
    · simp only [segment, dif_neg h0, dif_neg h1]
      convert d.point_inside e q ⟨r.val - 1, by omega⟩ using 1
      congr 1
      apply Fin.ext
      simp only
      omega

/-- Every abstract chain endpoint lies on its prescribed side. -/
theorem endpoint_on_S (e : d.Pair) (q : Fin (d.j + 1))
    (hp : (d.j + q.val) % 2 = 1) : ∃ x : d.SCoord, d.endpoint e q = Base.s d x := by
  have hq : q.val ≠ d.j := by omega
  simp only [endpoint, dif_neg hq]
  unfold station
  split
  · rename_i h0
    change q.val = 0 at h0
    have hj : d.j % 2 = 1 := by simpa only [h0, Nat.add_zero] using hp
    exact ⟨.inl e.1, by simp [aBase, hj]⟩
  · exact ⟨.inr (d.stationSlot e ⟨q.val, by omega⟩), by simp⟩

theorem endpoint_on_Y (e : d.Pair) (q : Fin (d.j + 1))
    (hp : (d.j + q.val) % 2 ≠ 1) :
    ∃ x : d.Node, d.tree.depth x = d.ell ∧ d.endpoint e q = Base.tree d x := by
  by_cases hq : q.val = d.j
  · refine ⟨d.tail e (Fin.last d.i), d.tail_last_depth e, ?_⟩
    simp [endpoint, hq]
  · simp only [endpoint, dif_neg hq]
    unfold station
    split
    · rename_i h0
      change q.val = 0 at h0
      have hj : d.j % 2 ≠ 1 := by simpa only [h0, Nat.add_zero] using hp
      exact ⟨Node.a d e.1, rfl, by simp [aBase, hj]⟩
    · refine ⟨Node.spare d (d.stationSlot e ⟨q.val, by omega⟩) ⟨d.ell - 1, by have := d.ell_pos; omega⟩,
        ?_, by simp⟩
      change d.ell - 1 + 1 = d.ell
      have := d.ell_pos
      omega

/-- Consecutive station parities are opposite, so the supplied S-by-Y
richness suffices for either orientation of every abstract link. -/
theorem links_rich {V : Type*} {G : SimpleGraph V} (g : d.Base → V)
    (h : ∀ (x : d.SCoord) (y : d.Node), d.tree.depth y = d.ell →
      AvoidingPaths G d.ell d.R (g (Base.s d x)) (g (Base.tree d y))) :
    ∀ e : d.Link, AvoidingPaths G d.ell d.R (g (d.left e)) (g (d.right e)) := by
  rintro ⟨e, q⟩
  by_cases hp : (d.j + q.val) % 2 = 1
  · obtain ⟨x, hx⟩ := d.endpoint_on_S e q.castSucc hp
    obtain ⟨y, hy, hye⟩ := d.endpoint_on_Y e q.succ (by simp only [Fin.val_succ]; omega)
    simpa only [left, right, hx, hye] using h x y hy
  · obtain ⟨x, hx⟩ := d.endpoint_on_S e q.succ (by simp only [Fin.val_succ]; omega)
    obtain ⟨y, hy, hye⟩ := d.endpoint_on_Y e q.castSucc hp
    simpa only [left, right, hx, hye] using (h x y hy).symm

/-- The total number of private link vertices fits into the `kst` budget. -/
theorem private_card_le : Fintype.card d.Link * (d.ell - 1) ≤ d.k * d.s * d.t := by
  have hsmall : d.j * (d.ell - 1) ≤ d.k := by
    exact (Nat.mul_le_mul_left d.j (Nat.sub_le d.ell 1)).trans
      (Nat.le_add_right (d.j * d.ell) d.i)
  calc
    Fintype.card d.Link * (d.ell - 1) = (d.j * (d.ell - 1)) * (d.s * d.t) := by
      simp [Link, Pair]
      ring
    _ ≤ d.k * (d.s * d.t) := Nat.mul_le_mul_right _ hsmall
    _ = d.k * d.s * d.t := by ring

theorem card_base : Fintype.card d.Base = 1 + d.M + d.W := by
  change Fintype.card (Unit ⊕ (d.SCoord ⊕ d.Node)) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, d.card_scoord]
  change 1 + (d.M + d.W) = _
  omega

theorem realization_budget : Fintype.card d.Base + Fintype.card d.Link * (d.ell - 1) < d.R := by
  rw [card_base]
  have := d.private_card_le
  unfold R
  omega

/-- Tree edges and realized ell-links preserve every consecutive edge of each
k-path. The tail is traversed backwards, from z to b. -/
theorem point_adj {V : Type*} {G : SimpleGraph V} (f : d.Expanded → V)
    (hlinks : ∀ (e : d.Link) (h : Fin d.ell),
      G.Adj (f (segment d.left d.right d.ell e h.castSucc))
        (f (segment d.left d.right d.ell e h.succ)))
    (htree : ∀ x : d.Node, x ≠ d.tree.root →
      G.Adj (f (.inl (Base.tree d (d.tree.parent x)))) (f (.inl (Base.tree d x))))
    (e : d.Pair) (p : Fin d.k) :
    G.Adj (f (d.point e p.castSucc)) (f (d.point e p.succ)) := by
  by_cases hp : p.val < d.j * d.ell
  · let q : Fin d.j := ⟨p.val / d.ell, (Nat.div_lt_iff_lt_mul d.ell_pos).mpr hp⟩
    let h : Fin d.ell := ⟨p.val % d.ell, Nat.mod_lt p.val d.ell_pos⟩
    have hd := Nat.div_add_mod p.val d.ell
    rw [Nat.mul_comm d.ell] at hd
    have hl : d.point e p.castSucc = segment d.left d.right d.ell (e, q) h.castSucc := by
      rw [← point_segment]
      congr 1
      apply Fin.ext
      exact hd.symm
    have hr : d.point e p.succ = segment d.left d.right d.ell (e, q) h.succ := by
      rw [← point_segment]
      congr 1
      apply Fin.ext
      dsimp [q, h]
      omega
    rw [hl, hr]
    exact hlinks (e, q) h
  · have hk : d.k = d.j * d.ell + d.i := rfl
    let h : Fin d.i := ⟨d.k - p.val - 1, by have := p.isLt; omega⟩
    have hp' : ¬ p.val + 1 < d.j * d.ell := by omega
    have hleft : d.point e p.castSucc = .inl (Base.tree d (Node.leg d e h)) := by
      simp only [point, Fin.val_castSucc, dif_neg hp]
      have hh : (⟨d.k - p.val, by omega⟩ : Fin (d.i + 1)) = h.succ := by
        apply Fin.ext
        dsimp [h]
        have := p.isLt
        omega
      rw [hh, tail_succ]
    have hright : d.point e p.succ = .inl (Base.tree d (d.tail e h.castSucc)) := by
      simp only [point, Fin.val_succ, dif_neg hp']
      congr 3
    rw [hleft, hright]
    have hn : Node.leg d e h ≠ d.tree.root := by simp [tree, Node.leg, Node.root]
    have hh := (htree (Node.leg d e h) hn).symm
    rwa [tail_parent] at hh

end Parameters

/-- To produce an ordinary copy of Q it suffices to preserve its anchor edges
and the consecutive edges of the canonical replacement paths. -/
theorem isContained_of_pathVertex {A V : Type*} (J : SimpleGraph A)
    (c : J.Coloring Bool) (k : ℕ) (G : SimpleGraph V)
    (f : AnchoredGraph.QVertex J c k → V) (hf : Function.Injective f)
    (hanchor : ∀ a, G.Adj (f (AnchoredGraph.Q.anchor J c k (c a)))
      (f (AnchoredGraph.Q.old J c k a)))
    (hpath : ∀ (e : Subdivision.OrientedEdge J c) (h : Fin k),
      G.Adj (f (AnchoredGraph.Q.pathVertex J c k e h.castSucc))
        (f (AnchoredGraph.Q.pathVertex J c k e h.succ))) :
    AnchoredGraph.Q J c k ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro x y hxy
  let e : (AnchoredGraph.Q J c k).edgeSet := ⟨s(x, y), hxy⟩
  obtain ⟨z, hz⟩ := (AnchoredGraph.Q.edgeEquiv J c k).surjective e
  have hv := congrArg Subtype.val hz
  rcases z with a | ⟨a, h⟩
  · rw [AnchoredGraph.Q.edgeEquiv_inl_val] at hv
    rcases Sym2.eq_iff.mp hv with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · simpa only [hx, hy] using hanchor a
    · simpa only [hx, hy] using (hanchor a).symm
  · rw [AnchoredGraph.Q.edgeEquiv_inr_val] at hv
    rcases Sym2.eq_iff.mp hv with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · simpa only [hx, hy] using hpath a h
    · simpa only [hx, hy] using (hpath a h).symm

namespace Parameters

variable (d : Parameters)

/-- The two-anchor scaffold theorem on the explicit sum-tagged vertex type.
It is uniform over all hosts (even infinite ones). The tree copy need only
preserve parent edges; no nonedges or extra host edges are constrained. -/
theorem isContained {V : Type*} (G : SimpleGraph V) (v : V) (S : Finset V)
    (hcard : S.card = d.M) (hS : ∀ x ∈ S, G.Adj v x)
    (f : d.Node → V) (hf : Function.Injective f)
    (hparent : ∀ x, x ≠ d.tree.root → G.Adj (f (d.tree.parent x)) (f x))
    (havoid : ∀ x, f x ∉ S ∧ f x ≠ v)
    (hrich : ∀ x ∈ S, ∀ y, d.tree.depth y = d.ell →
      AvoidingPaths G d.ell d.R x (f y)) : d.target ⊑ G := by
  classical
  let en : d.SCoord ≃ S := Fintype.equivOfCardEq (by
    rw [d.card_scoord, Fintype.card_coe, hcard])
  let gfun : d.Base → V := Sum.elim (fun _ => v) (Sum.elim (fun x => (en x).val) f)
  have hg : Function.Injective gfun := by
    apply Sum.elim_injective.mpr
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩
    · apply Sum.elim_injective.mpr
      refine ⟨Subtype.val_injective.comp en.injective, hf, ?_⟩
      intro x y h
      apply (havoid y).1
      rw [← h]
      exact (en x).property
    · rintro _ (x | y) h
      · exact (hS _ (en x).property).ne h
      · exact (havoid y).2 h.symm
  let g : d.Base ↪ V := ⟨gfun, hg⟩
  have hr : ∀ e : d.Link, AvoidingPaths G d.ell d.R (g (d.left e)) (g (d.right e)) := by
    apply d.links_rich g
    intro x y hy
    exact hrich (en x).val (en x).property y hy
  obtain ⟨r, hbase, hlinks⟩ := realize_links g d.left d.right hr d.realization_budget
  apply isContained_of_pathVertex d.completeGraph d.completeColor d.k G
    (fun x => r (d.template x)) (r.injective.comp d.template_injective)
  · rintro (a | b)
    · change G.Adj (r (.inl d.alphaBase)) (r (.inl (d.aBase a)))
      rw [hbase, hbase]
      by_cases hp : d.j % 2 = 1
      · simp only [alphaBase, aBase, if_pos hp]
        exact hS _ (en (.inl a)).property
      · simp only [alphaBase, aBase, if_neg hp]
        exact hparent (Node.a d a) (by simp [tree, Node.a, Node.root])
    · change G.Adj (r (.inl d.betaBase)) (r (.inl (d.bBase b)))
      rw [hbase, hbase]
      exact hparent (Node.b d b) (by simp [tree, Node.b, Node.root])
  · intro e p
    rw [d.template_pathVertex, d.template_pathVertex]
    apply d.point_adj r hlinks _ (d.edgeCoordinates.symm e) p
    intro x hx
    rw [hbase, hbase]
    exact hparent x hx

/-- Packed internally disjoint paths imply the avoidance hypothesis of the
scaffold theorem; paths belonging to different pairs may overlap arbitrarily. -/
theorem isContained_of_packing {V : Type*} (G : SimpleGraph V) (v : V) (S : Finset V)
    (hcard : S.card = d.M) (hS : ∀ x ∈ S, G.Adj v x)
    (f : d.Node → V) (hf : Function.Injective f)
    (hparent : ∀ x, x ≠ d.tree.root → G.Adj (f (d.tree.parent x)) (f x))
    (havoid : ∀ x, f x ∉ S ∧ f x ≠ v)
    (hrich : ∀ x ∈ S, ∀ y, d.tree.depth y = d.ell →
      ∃ A : Finset (Path G d.ell),
        (∀ p ∈ A, p.initial = x ∧ p.terminal = f y) ∧
        (A : Set (Path G d.ell)).PairwiseDisjoint interiors ∧ d.R < A.card) :
    d.target ⊑ G := by
  apply d.isContained G v S hcard hS f hf hparent havoid
  intro x hx y hy
  obtain ⟨A, he, hp, hc⟩ := hrich x hx y hy
  exact avoidingPaths_of_disjoint_family A (fun p hp => (he p hp).1)
    (fun p hp => (he p hp).2) hp hc

/-- Fixed relabeling of the finite tree, independent of the host. -/
noncomputable def nodeEquiv : d.Node ≃ Fin d.W := Fintype.equivFin d.Node

/-- The same scaffold on `Fin W`, for statements without a type existential. -/
noncomputable def finTree : LevelledTree (Fin d.W) d.ell where
  root := d.nodeEquiv d.tree.root
  parent x := d.nodeEquiv (d.tree.parent (d.nodeEquiv.symm x))
  depth x := d.tree.depth (d.nodeEquiv.symm x)
  depth_root := by simp [d.tree.depth_root]
  depth_le x := d.tree.depth_le _
  depth_parent x hx := by
    simp only [Equiv.symm_apply_apply]
    apply d.tree.depth_parent
    intro h
    apply hx
    exact (d.nodeEquiv.apply_symm_apply x).symm.trans (congrArg d.nodeEquiv h)

@[simp] theorem finTree_depth (x : d.Node) :
    d.finTree.depth (d.nodeEquiv x) = d.tree.depth x := by simp [finTree]

@[simp] theorem finTree_parent (x : d.Node) :
    d.finTree.parent (d.nodeEquiv x) = d.nodeEquiv (d.tree.parent x) := by simp [finTree]

theorem finTree_leaf_iff (x : Fin d.W) :
    (¬ ∃ y, y ≠ d.finTree.root ∧ d.finTree.parent y = x) ↔ d.finTree.depth x = d.ell := by
  change (¬ ∃ y, y ≠ d.finTree.root ∧ d.finTree.parent y = x) ↔
    d.tree.depth (d.nodeEquiv.symm x) = d.ell
  rw [← d.leaf_iff]
  constructor
  · rintro h ⟨y, hy, hp⟩
    apply h
    refine ⟨d.nodeEquiv y, fun hn => hy (d.nodeEquiv.injective hn), ?_⟩
    rw [finTree_parent, hp, Equiv.apply_symm_apply]
  · rintro h ⟨y, hy, hp⟩
    apply h
    refine ⟨d.nodeEquiv.symm y, ?_, ?_⟩
    · intro hn
      apply hy
      change y = d.nodeEquiv d.tree.root
      rw [← hn, Equiv.apply_symm_apply]
    · apply d.nodeEquiv.injective
      simpa only [finTree, Equiv.apply_symm_apply] using hp

theorem W_pos : 0 < d.W := by
  have h : Nonempty d.Node := ⟨Node.root d⟩
  exact Fintype.card_pos

/-- The scaffold theorem with a `Fin W` tree. -/
theorem isContained_fin {V : Type*} (G : SimpleGraph V) (v : V) (S : Finset V)
    (hcard : S.card = d.M) (hS : ∀ x ∈ S, G.Adj v x)
    (f : Fin d.W → V) (hf : Function.Injective f)
    (hparent : ∀ x, x ≠ d.finTree.root → G.Adj (f (d.finTree.parent x)) (f x))
    (havoid : ∀ x, f x ∉ S ∧ f x ≠ v)
    (hrich : ∀ x ∈ S, ∀ y, d.finTree.depth y = d.ell →
      AvoidingPaths G d.ell d.R x (f y)) : d.target ⊑ G := by
  apply d.isContained G v S hcard hS (fun x => f (d.nodeEquiv x))
    (hf.comp d.nodeEquiv.injective)
  · intro x hx
    have hh := hparent (d.nodeEquiv x) (fun hn => hx (d.nodeEquiv.injective hn))
    simpa only [finTree_parent] using hh
  · intro x
    exact havoid (d.nodeEquiv x)
  · intro x hx y hy
    exact hrich x hx (d.nodeEquiv y) (by simpa only [finTree_depth] using hy)

end Parameters

universe u

/-- Fixed scaffold constants and a fixed `Fin W` levelled tree, uniformly for
all hosts. In particular the result applies to every finite host. The alpha
star is harmless extra padding when `k / ell` is odd.

The last hypothesis is the strong avoiding-path formulation. Only interiors
avoid the forbidden set, so endpoints may themselves be forbidden. -/
theorem exists_scaffold (k ell s t : ℕ) (hell : 2 ≤ ell) (hk : ell ≤ k)
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ (W M R : ℕ) (T : LevelledTree (Fin W) ell),
      0 < W ∧ M = s + k * s * t ∧ R = W + M + k * s * t + 2 ∧
      (∀ x, (¬ ∃ y, y ≠ T.root ∧ T.parent y = x) ↔ T.depth x = ell) ∧
      ∀ (V : Type u) (G : SimpleGraph V) (v : V) (S : Finset V),
        S.card = M → (∀ x ∈ S, G.Adj v x) →
        ∀ f : Fin W → V, Function.Injective f →
          (∀ x, x ≠ T.root → G.Adj (f (T.parent x)) (f x)) →
          (∀ x, f x ∉ S ∧ f x ≠ v) →
          (∀ x ∈ S, ∀ y, T.depth y = ell → AvoidingPaths G ell R x (f y)) →
          AnchoredGraph.Q (completeBipartiteGraph (Fin s) (Fin t))
            (CompleteBipartiteGraph.bicoloring (Fin s) (Fin t)) k ⊑ G := by
  let d : Parameters :=
    { ell := ell, j := k / ell, i := k % ell, s := s, t := t,
      ell_ge_two := hell,
      j_pos := Nat.div_pos hk (by omega),
      i_lt := Nat.mod_lt k (by omega),
      s_pos := hs, t_pos := ht }
  have hdk : d.k = k := by
    change k / ell * ell + k % ell = k
    simpa only [Nat.mul_comm] using Nat.div_add_mod k ell
  refine ⟨d.W, d.M, d.R, d.finTree, d.W_pos, ?_, ?_, d.finTree_leaf_iff, ?_⟩
  · change s + d.k * s * t = s + k * s * t
    rw [hdk]
  · change d.W + d.M + d.k * s * t + 2 = d.W + d.M + k * s * t + 2
    rw [hdk]
  · intro V G v S hcard hS f hf hparent havoid hrich
    have hh := d.isContained_fin G v S hcard hS f hf hparent havoid hrich
    change AnchoredGraph.Q (completeBipartiteGraph (Fin s) (Fin t))
      (CompleteBipartiteGraph.bicoloring (Fin s) (Fin t)) d.k ⊑ G at hh
    rwa [hdk] at hh

/-- The original internally-disjoint-path formulation of the scaffold lemma.
Each S-by-leaf pair has its own family; no compatibility between families is
assumed. The output is an ordinary (possibly non-induced) copy. -/
theorem exists_scaffold_of_packing (k ell s t : ℕ) (hell : 2 ≤ ell) (hk : ell ≤ k)
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ (W M R : ℕ) (T : LevelledTree (Fin W) ell),
      0 < W ∧ M = s + k * s * t ∧ R = W + M + k * s * t + 2 ∧
      (∀ x, (¬ ∃ y, y ≠ T.root ∧ T.parent y = x) ↔ T.depth x = ell) ∧
      ∀ (V : Type u) (G : SimpleGraph V) (v : V) (S : Finset V),
        S.card = M → (∀ x ∈ S, G.Adj v x) →
        ∀ f : Fin W → V, Function.Injective f →
          (∀ x, x ≠ T.root → G.Adj (f (T.parent x)) (f x)) →
          (∀ x, f x ∉ S ∧ f x ≠ v) →
          (∀ x ∈ S, ∀ y, T.depth y = ell →
            ∃ A : Finset (Path G ell),
              (∀ p ∈ A, p.initial = x ∧ p.terminal = f y) ∧
              (A : Set (Path G ell)).PairwiseDisjoint interiors ∧ R < A.card) →
          AnchoredGraph.Q (completeBipartiteGraph (Fin s) (Fin t))
            (CompleteBipartiteGraph.bicoloring (Fin s) (Fin t)) k ⊑ G := by
  obtain ⟨W, M, R, T, hW, hM, hR, hleaf, hforce⟩ := exists_scaffold k ell s t hell hk hs ht
  refine ⟨W, M, R, T, hW, hM, hR, hleaf, ?_⟩
  intro V G v S hcard hS f hf hparent havoid hrich
  apply hforce V G v S hcard hS f hf hparent havoid
  intro x hx y hy
  obtain ⟨A, he, hp, hc⟩ := hrich x hx y hy
  exact avoidingPaths_of_disjoint_family A (fun p hp => (he p hp).1)
    (fun p hp => (he p hp).2) hp hc

end AnchoredScaffold
end Erdos571Proof
