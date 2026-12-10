import Submission.UpperPathCount
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Assembling a theta graph from ample path pairs

All paths are the oriented coordinate paths of `Erdos571.UpperPathCount`. Containment
means an injective homomorphism (`⊑`), **not** an induced embedding. Pools, forbidden
sets and path families are finite; the ambient graph need not be finite.

* `theta_isContained_iff` characterizes containment by the usual array of paths.
* `Ample.routable` converts many disjoint paths into the ability to avoid a finite set.
* `IsSpider.extend` attaches a collision-free layer with prescribed fresh tips.
* `assemble_modules` gives the rooted array for `k = r + m * ℓ`, including its prefix
  and alternating pool junctions. `theta_isContained_of_ample` uses the quotient and
  remainder. `assemble_of_dvd` needs no stem witness at all.
-/

open Finset SimpleGraph
open Erdos571.UpperPathCount

namespace Erdos571.UpperThetaAssembly

variable {V : Type*} {G : SimpleGraph V} {k t ℓ : ℕ}

/-- Left and right endpoints, and the labelled interior of every branch. -/
abbrev Vertex (k t : ℕ) := Bool ⊕ (Fin t × Fin (k - 1))

@[simp] theorem card_vertex (k t : ℕ) : Fintype.card (Vertex k t) = 2 + t * (k - 1) := by
  simp [Vertex]

/-- Vertex at a given position on branch `a` (positions start at zero). -/
def atPos (a : Fin t) (i : Fin (k + 1)) : Vertex k t :=
  if h0 : i.val = 0 then .inl false else if hk : i.val = k then .inl true else
    .inr (a, ⟨i.val - 1, by have := i.isLt; omega⟩)

/-- Distance coordinate along a branch, also well-defined at the two endpoints. -/
def level : Vertex k t → ℕ
  | .inl false => 0
  | .inl true => k
  | .inr (_, i) => i.val + 1

@[simp] theorem level_atPos (a : Fin t) (i : Fin (k + 1)) : level (atPos a i) = i.val := by
  unfold atPos
  split <;> rename_i h
  · exact h.symm
  split <;> rename_i h'
  · exact h'.symm
  · change i.val - 1 + 1 = i.val
    omega

@[simp] theorem atPos_zero (a : Fin t) : atPos (k := k) a 0 = .inl false := by simp [atPos]

@[simp] theorem atPos_last (hk : 0 < k) (a : Fin t) : atPos a (Fin.last k) = .inl true := by
  simp [atPos, Nat.ne_of_gt hk]

/-- Exact identifications in the theta vertex set. -/
theorem atPos_eq_iff (a b : Fin t) (i j : Fin (k + 1)) :
    atPos a i = atPos b j ↔ i = j ∧ (a = b ∨ i = 0 ∨ i = Fin.last k) := by
  constructor
  · intro h
    have he : i = j := Fin.ext (by simpa only [level_atPos] using congrArg level h)
    subst j
    refine ⟨rfl, ?_⟩
    by_cases h0 : i.val = 0
    · exact Or.inr (.inl (Fin.ext h0))
    by_cases hk : i.val = k
    · exact Or.inr (.inr (Fin.ext hk))
    exact .inl (by simpa [atPos, h0, hk] using h)
  · rintro ⟨rfl, rfl | rfl | rfl⟩
    · rfl
    · simp
    · simp [atPos]

private theorem exists_atPos (hk : 0 < k) (ht : 0 < t) (v : Vertex k t) :
    ∃ a i, atPos a i = v := by
  rcases v with (_ | _) | ⟨a, n⟩
  · exact ⟨⟨0, ht⟩, 0, atPos_zero _⟩
  · exact ⟨⟨0, ht⟩, Fin.last k, atPos_last hk _⟩
  · have hn := n.isLt
    exact ⟨a, ⟨n.val + 1, by omega⟩, by simp [atPos, show n.val + 1 ≠ k by omega]⟩

/-- `t` labelled paths of length `k` glued only at their corresponding endpoints.
The usual simple theta graph has `2 ≤ k` and `2 ≤ t`. -/
def theta (k t : ℕ) : SimpleGraph (Vertex k t) where
  Adj v w := ∃ (a : Fin t) (i : Fin k),
    (atPos a i.castSucc = v ∧ atPos a i.succ = w) ∨
    (atPos a i.castSucc = w ∧ atPos a i.succ = v)
  symm := ⟨by rintro v w ⟨a, i, h⟩; exact ⟨a, i, h.symm⟩⟩
  loopless := ⟨by
    rintro v ⟨a, i, h | h⟩ <;>
      have he := ((atPos_eq_iff ..).1 (h.1.trans h.2.symm)).1 <;>
      exact Nat.ne_of_lt (Nat.lt_succ_self i.val) (congrArg Fin.val he)⟩

instance (k t : ℕ) : DecidableRel (theta k t).Adj := fun v w =>
  inferInstanceAs (Decidable (∃ (a : Fin t) (i : Fin k),
    (atPos a i.castSucc = v ∧ atPos a i.succ = w) ∨
    (atPos a i.castSucc = w ∧ atPos a i.succ = v)))

theorem theta_isBipartite (k t : ℕ) : (theta k t).IsBipartite := by
  refine ⟨Coloring.mk (fun v => ⟨level v % 2, by omega⟩) ?_⟩
  rintro v w ⟨a, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ he <;>
    have h := congrArg Fin.val he <;>
    simp only [level_atPos, Fin.val_castSucc, Fin.val_succ] at h <;> omega

/-- Labelled rows with `k + 1` coordinates each. -/
abbrev Legs (V : Type*) (k t : ℕ) := Fin t → Fin (k + 1) → V

/-- A path with specified initial and final vertices. -/
structure Between (G : SimpleGraph V) (x y : V) (p : Fin (k + 1) → V) : Prop where
  isPath : IsPath G p
  start : p 0 = x
  finish : p (Fin.last k) = y

/-- The two tuples have no common internal vertex. -/
def InternallyDisjoint (p q : Fin (k + 1) → V) : Prop :=
  ∀ v, HitsInternal p v → ¬ HitsInternal q v

theorem InternallyDisjoint.symm {p q : Fin (k + 1) → V} (h : InternallyDisjoint p q) :
    InternallyDisjoint q p := fun v hq hp => h v hp hq

/-- An ordinary array certificate: common endpoints, simple rows and disjoint interiors. -/
structure IsThetaArray (G : SimpleGraph V) (z w : V) (p : Legs V k t) : Prop where
  between : ∀ a, Between G z w (p a)
  disjoint : Pairwise (fun a b => InternallyDisjoint (p a) (p b))

private theorem IsThetaArray.meet {z w : V} {p : Legs V k t} (h : IsThetaArray G z w p)
    {a b : Fin t} {i j : Fin (k + 1)} (he : p a i = p b j) :
    i = j ∧ (a = b ∨ i = 0 ∨ i = Fin.last k) := by
  by_cases hab : a = b
  · subst b; exact ⟨(h.between a).isPath.1 he, .inl rfl⟩
  have hs := (h.between a).start.trans (h.between b).start.symm
  have hf := (h.between a).finish.trans (h.between b).finish.symm
  by_cases h0 : i = 0
  · subst i; exact ⟨(h.between b).isPath.1 (hs.symm.trans he), .inr (.inl rfl)⟩
  by_cases hk : i = Fin.last k
  · subst i; exact ⟨(h.between b).isPath.1 (hf.symm.trans he), .inr (.inr rfl)⟩
  have j0 : j ≠ 0 := by rintro rfl; exact h0 ((h.between a).isPath.1 (he.trans hs.symm))
  have jk : j ≠ Fin.last k := by rintro rfl; exact hk ((h.between a).isPath.1 (he.trans hf.symm))
  exact False.elim (h.disjoint hab _ ⟨i, h0, hk, he⟩ ⟨j, j0, jk, rfl⟩)

private def label {z w : V} (p : Legs V k t) : Vertex k t → V
  | .inl false => z
  | .inl true => w
  | .inr (a, n) => p a ⟨n.val + 1, by have := n.isLt; omega⟩

private theorem label_atPos {z w : V} {p : Legs V k t} (h : IsThetaArray G z w p)
    (a : Fin t) (i : Fin (k + 1)) : label (z := z) (w := w) p (atPos a i) = p a i := by
  unfold atPos
  split <;> rename_i h0
  · exact ((h.between a).start.symm.trans (congrArg (p a) (Fin.ext h0.symm)))
  split <;> rename_i hk
  · exact ((h.between a).finish.symm.trans (congrArg (p a) (Fin.ext hk.symm)))
  · apply congrArg (p a); apply Fin.ext; change i.val - 1 + 1 = i.val; omega

/-- Realize a theta array as a labelled, not necessarily induced, graph copy. -/
def IsThetaArray.toCopy {z w : V} {p : Legs V k t} (h : IsThetaArray G z w p)
    (hk : 0 < k) (ht : 0 < t) : Copy (theta k t) G where
  toHom := ⟨label (z := z) (w := w) p, by
    rintro v w ⟨a, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rw [label_atPos h, label_atPos h]
    · exact (h.between a).isPath.2 i
    · exact ((h.between a).isPath.2 i).symm⟩
  injective' := by
    intro v v' he
    obtain ⟨a, i, rfl⟩ := exists_atPos hk ht v
    obtain ⟨b, j, rfl⟩ := exists_atPos hk ht v'
    apply (atPos_eq_iff ..).2
    change label p (atPos a i) = label p (atPos b j) at he
    exact h.meet (by simpa only [label_atPos h] using he)

@[simp] theorem IsThetaArray.toCopy_atPos {z w : V} {p : Legs V k t} (h : IsThetaArray G z w p)
    (hk : 0 < k) (ht : 0 < t) (a : Fin t) (i : Fin (k + 1)) :
    h.toCopy hk ht (atPos a i) = p a i := label_atPos h a i

/-- Reading the coordinates off a copy gives simple paths with disjoint interiors. -/
theorem array_of_copy (hk : 0 < k) (f : Copy (theta k t) G) :
    IsThetaArray G (f (.inl false)) (f (.inl true)) (fun a i => f (atPos a i)) where
  between a := ⟨⟨fun _ _ he => ((atPos_eq_iff ..).1 (f.injective he)).1,
    fun i => f.toHom.map_rel ⟨a, i, .inl ⟨rfl, rfl⟩⟩⟩,
    congrArg f (atPos_zero a), congrArg f (atPos_last hk a)⟩
  disjoint := by
    rintro a b hab v ⟨i, h0, hk', he⟩ ⟨j, _, _, he'⟩
    rcases ((atPos_eq_iff ..).1 (f.injective (he.trans he'.symm))).2 with h | h | h
    · exact hab h
    · exact h0 h
    · exact hk' h

/-- Non-induced containment is equivalent to the usual internally disjoint path certificate. -/
theorem theta_isContained_iff (G : SimpleGraph V) (hk : 0 < k) (ht : 0 < t) :
    theta k t ⊑ G ↔ ∃ z w : V, z ≠ w ∧ ∃ p : Legs V k t, IsThetaArray G z w p := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f (.inl false), f (.inl true), ?_, _, array_of_copy hk f⟩
    intro he
    simpa using f.injective he
  · rintro ⟨z, w, _, p, h⟩; exact ⟨h.toCopy hk ht⟩

section Routing

variable {D : ℕ} {x y : V}

/-- `W` is forbidden only for the interior; it may contain either endpoint. -/
def Avoids (p : Fin (ℓ + 1) → V) (W : Finset V) : Prop := ∀ v ∈ W, ¬ HitsInternal p v

/-- Able to route a single length-`ℓ` path around any `D` forbidden vertices. -/
def Routable (G : SimpleGraph V) (ℓ D : ℕ) (x y : V) : Prop :=
  ∀ W : Finset V, W.card ≤ D → ∃ p : Fin (ℓ + 1) → V, Between G x y p ∧ Avoids p W

/-- Strictly more than `D` distinct, pairwise internally disjoint paths of length `ℓ`. -/
def Ample (G : SimpleGraph V) (ℓ D : ℕ) (x y : V) : Prop :=
  ∃ Q : Finset (Fin (ℓ + 1) → V), D < Q.card ∧ (∀ p ∈ Q, Between G x y p) ∧
    (Q : Set (Fin (ℓ + 1) → V)).Pairwise InternallyDisjoint

/-- Length one needs just an edge, not many distinct parallel paths. -/
theorem routable_one_of_adj (hxy : G.Adj x y) : Routable G 1 D x y := by
  intro W _
  let p : Fin (1 + 1) → V := Fin.cons x (fun _ => y)
  refine ⟨p, ⟨?_, rfl, rfl⟩, ?_⟩
  · apply (isPath_cons_iff G _ _).2
    exact ⟨⟨fun _ _ _ => @Subsingleton.elim (Fin 1) _ _ _, fun i => i.elim0⟩,
      hxy.symm, fun ⟨_, he⟩ => hxy.ne he.symm⟩
  · rintro v _ ⟨i, h0, h1, _⟩
    by_cases hi : i.val = 0
    · exact h0 (Fin.ext hi)
    · exact h1 (Fin.ext (by have := i.isLt; change i.val = 1; omega))

/-- Direct input adapter for the path-counting finset. -/
theorem ample_of_pathSet [Fintype V] {Q : Finset (Fin (ℓ + 1) → V)}
    (hQ : Q ⊆ pathSet G ℓ) (hcard : D < Q.card)
    (hend : ∀ p ∈ Q, p 0 = x ∧ p (Fin.last ℓ) = y)
    (hdisj : (Q : Set (Fin (ℓ + 1) → V)).Pairwise InternallyDisjoint) : Ample G ℓ D x y :=
  ⟨Q, hcard, fun p hp => ⟨(mem_pathSet G).1 (hQ hp), (hend p hp).1, (hend p hp).2⟩, hdisj⟩

/-- When the module already has the desired length, a single ample pair suffices. -/
theorem Ample.thetaArray (h : Ample G ℓ D x y) (ht : t ≤ D + 1) :
    ∃ p : Legs V ℓ t, IsThetaArray G x y p := by
  obtain ⟨Q, hc, hQ, hd⟩ := h
  obtain ⟨f⟩ : Nonempty (Fin t ↪ ↥Q) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]; omega
  refine ⟨fun a => (f a).val, ⟨fun a => hQ _ (f a).property, ?_⟩⟩
  intro a b hab
  exact hd (f a).property (f b).property (fun he => hab (f.injective (Subtype.ext he)))

/-- Each forbidden vertex spoils at most one candidate. -/
theorem Ample.routable (h : Ample G ℓ D x y) : Routable G ℓ D x y := by
  classical
  obtain ⟨Q, hc, hQ, hd⟩ := h
  intro W hW
  by_contra hnone
  let bad (w : V) := Q.filter (fun p => HitsInternal p w)
  have hcover : Q ⊆ W.biUnion bad := by
    intro p hp
    have hbad : ¬ Avoids p W := fun ha => hnone ⟨p, hQ p hp, ha⟩
    obtain ⟨w, hw, hit⟩ : ∃ w ∈ W, HitsInternal p w := by
      by_contra hn; exact hbad (fun v hv hit => hn ⟨v, hv, hit⟩)
    exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨hp, hit⟩⟩
  have hone (w : V) : (bad w).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp', hw⟩ := mem_filter.mp hp
    obtain ⟨hq', hw'⟩ := mem_filter.mp hq
    by_contra hpq
    exact hd hp' hq' hpq w hw hw'
  have := (card_le_card hcover).trans (card_biUnion_le_card_mul W bad 1 (fun w _ => hone w))
  simp only [Nat.mul_one] at this
  omega

/-- Reverse the chosen path, keeping the forbidden set unchanged. -/
theorem Routable.symm (h : Routable G ℓ D x y) : Routable G ℓ D y x := by
  intro W hW
  obtain ⟨p, hp, ha⟩ := h W hW
  refine ⟨p ∘ Fin.rev, ⟨⟨hp.isPath.1.comp Fin.rev_injective, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ] using (hp.isPath.2 i.rev).symm
  · simpa using hp.finish
  · simpa using hp.start
  · rintro v hv ⟨i, h0, hk, hit⟩
    exact ha v hv ⟨i.rev, Fin.rev_ne_iff.2 (by simpa using hk),
      Fin.rev_ne_iff.2 (by simpa using h0), hit⟩

/-- All the coordinates of the rows with labels in `s`. -/
noncomputable def usedBy {I : Type*} (s : Finset I) (p : I → Fin (ℓ + 1) → V) : Finset V := by
  classical exact s.biUnion (fun a => univ.image (p a))

theorem mem_usedBy {I : Type*} {s : Finset I} {p : I → Fin (ℓ + 1) → V} {a : I}
    (ha : a ∈ s) (i : Fin (ℓ + 1)) : p a i ∈ usedBy s p := by
  classical exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩

theorem card_usedBy_le {I : Type*} (s : Finset I) (p : I → Fin (ℓ + 1) → V) :
    (usedBy s p).card ≤ s.card * (ℓ + 1) := by
  classical
  exact card_biUnion_le_card_mul _ _ _ fun a _ => card_image_le.trans_eq (by simp)

/-- Greedily choose a whole layer of connectors, even with repeated endpoints.
`W` reserves all prescribed junctions, as well as all vertices of earlier layers. -/
theorem select_routes {I : Type*} [Fintype I] (x y : I → V) (W : Finset V)
    (hb : W.card + Fintype.card I * (ℓ + 1) ≤ D) (h : ∀ a, Routable G ℓ D (x a) (y a)) :
    ∃ q : I → Fin (ℓ + 1) → V, (∀ a, Between G (x a) (y a) (q a) ∧ Avoids (q a) W) ∧
      Pairwise (fun a b => InternallyDisjoint (q a) (q b)) := by
  classical
  have aux (s : Finset I) : ∃ q : I → Fin (ℓ + 1) → V,
      (∀ a ∈ s, Between G (x a) (y a) (q a) ∧ Avoids (q a) W) ∧
      (s : Set _).Pairwise (fun a b => InternallyDisjoint (q a) (q b)) := by
    induction s using Finset.induction with
    | empty => exact ⟨fun a _ => x a, by simp, by simp⟩
    | insert a s has ih =>
      obtain ⟨q, hq, hd⟩ := ih
      have hs := (card_usedBy_le s q).trans (Nat.mul_le_mul_right _ (card_le_univ s))
      obtain ⟨p, hp, ha⟩ := h a (W ∪ usedBy s q) ((card_union_le ..).trans (by omega))
      let q' := Function.update q a p
      have hnew : q' a = p := Function.update_self ..
      have hold {b : I} (hb : b ∈ s) : q' b = q b := Function.update_of_ne
        (fun (he : b = a) => has (he ▸ hb)) ..
      refine ⟨q', ?_, ?_⟩
      · intro b hb
        rcases mem_insert.mp hb with rfl | hb
        · rw [hnew]; exact ⟨hp, fun v hv => ha v (mem_union_left _ hv)⟩
        · rw [hold hb]; exact hq b hb
      · rw [coe_insert]
        apply Set.Pairwise.insert
        · intro b hb c hc hbc
          rw [hold hb, hold hc]; exact hd hb hc hbc
        · intro b hb _
          rw [hnew, hold hb]
          have hpb : InternallyDisjoint p (q b) := by
            rintro v hv ⟨j, _, _, rfl⟩
            exact ha _ (mem_union_right _ (mem_usedBy hb j)) hv
          exact ⟨hpb, hpb.symm⟩
  obtain ⟨q, hq, hd⟩ := aux univ
  exact ⟨q, fun a => hq a (mem_univ _), fun _ _ hab => hd (mem_univ _) (mem_univ _) hab⟩

end Routing

section Layers

variable {r n : ℕ} {z : V}

/-- Stems with a common root and no other intersection. For `r = 0`, all tips are the root. -/
structure IsSpider (G : SimpleGraph V) (z : V) (s : Legs V r t) : Prop where
  isPath : ∀ a, IsPath G (s a)
  start : ∀ a, s a 0 = z
  disjoint : ∀ ⦃a b i j⦄, a ≠ b → s a i = s b j → i = 0 ∧ j = 0

theorem IsSpider.zero (G : SimpleGraph V) (t : ℕ) (z : V) :
    IsSpider G z (r := 0) (fun (_ : Fin t) _ => z) where
  isPath _ := ⟨fun _ _ _ => @Subsingleton.elim (Fin 1) _ _ _, fun i => i.elim0⟩
  start _ := rfl
  disjoint := by
    intro a b i j _ _
    exact ⟨@Subsingleton.elim (Fin 1) _ _ _, @Subsingleton.elim (Fin 1) _ _ _⟩

/-- Positive-length stems automatically end at distinct pool points. -/
theorem IsSpider.tips_injective {s : Legs V r t} (hs : IsSpider G z s) (hr : 0 < r) :
    Function.Injective (fun a => s a (Fin.last r)) := by
  intro a b he
  by_contra hab
  exact hr.ne' (congrArg Fin.val (hs.disjoint hab he).1)

/-- Each longer row agrees with the supplied shorter row on its entire prefix. -/
structure Extends (p : Legs V n t) (s : Legs V r t) : Prop where
  le : r ≤ n
  agrees : ∀ a i, p a (Fin.castLE (Nat.succ_le_succ le) i) = s a i

theorem Extends.trans {p : Legs V n t} {q : Legs V k t} {s : Legs V r t}
    (h : Extends p q) (h' : Extends q s) : Extends p s :=
  ⟨h'.le.trans h.le, fun a i => (h.agrees a (i.castLE _)).trans (h'.agrees a i)⟩

/-- A layer may have repeated tips but admits no other identifications apart from the root. -/
structure IsLayer (G : SimpleGraph V) (z : V) (y : Fin t → V) (p : Legs V n t) : Prop where
  walk : ∀ a, IsWalk G (p a)
  start : ∀ a, p a 0 = z
  finish : ∀ a, p a (Fin.last n) = y a
  meet : ∀ ⦃a b i j⦄, p a i = p b j → i = j ∧ (a = b ∨ i = 0 ∨ i = Fin.last n)

theorem IsLayer.isPath {p : Legs V n t} {y : Fin t → V} (h : IsLayer G z y p) (a : Fin t) :
    IsPath G (p a) := ⟨fun _ _ he => (h.meet he).1, h.walk a⟩

theorem IsLayer.toSpider {p : Legs V n t} {y : Fin t → V} (h : IsLayer G z y p)
    (hy : Function.Injective y) : IsSpider G z p where
  isPath := h.isPath
  start := h.start
  disjoint := by
    intro a b i j hab he
    obtain ⟨rfl, h' | rfl | rfl⟩ := h.meet he
    · contradiction
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hab (hy ((h.finish a).symm.trans (he.trans (h.finish b)))))

theorem IsLayer.toThetaArray {p : Legs V n t} {w : V} (h : IsLayer G z (fun _ => w) p) :
    IsThetaArray G z w p where
  between a := ⟨h.isPath a, h.start a, h.finish a⟩
  disjoint := by
    rintro a b hab v ⟨i, h0, hn, he⟩ ⟨j, _, _, he'⟩
    rcases (h.meet (he.trans he'.symm)).2 with h | h | h
    · exact hab h
    · exact h0 h
    · exact hn h

/-- Concatenate two coordinate paths, writing their common junction only once. -/
def join (p : Fin (r + 1) → V) (q : Fin (ℓ + 1) → V) (i : Fin (r + ℓ + 1)) : V :=
  if h : i.val ≤ r then p ⟨i.val, by omega⟩ else q ⟨i.val - r, by have := i.isLt; omega⟩

private theorem join_left (p : Fin (r + 1) → V) (q : Fin (ℓ + 1) → V)
    (i : Fin (r + ℓ + 1)) (j : Fin (r + 1)) (h : i.val = j.val) : join p q i = p j := by
  have hj := j.isLt
  rw [join, dif_pos (show i.val ≤ r by omega)]
  exact congrArg p (Fin.ext h)

private theorem join_right (p : Fin (r + 1) → V) (q : Fin (ℓ + 1) → V) (hm : p (Fin.last r) = q 0)
    (i : Fin (r + ℓ + 1)) (j : Fin (ℓ + 1)) (h : i.val = r + j.val) : join p q i = q j := by
  unfold join
  split <;> rename_i he
  · have hj : j = 0 := Fin.ext (by change j.val = 0; omega)
    exact (congrArg p (Fin.ext (by change i.val = r; omega))).trans (hm.trans (congrArg q hj.symm))
  · apply congrArg q; apply Fin.ext; change i.val - r = j.val; omega

theorem isWalk_join {p : Fin (r + 1) → V} {q : Fin (ℓ + 1) → V}
    (hp : IsWalk G p) (hq : IsWalk G q) (hm : p (Fin.last r) = q 0) : IsWalk G (join p q) := by
  intro i
  by_cases hi : i.val < r
  · let j : Fin r := ⟨i.val, hi⟩
    rw [join_left p q _ j.castSucc rfl, join_left p q _ j.succ rfl]; exact hp j
  · let j : Fin ℓ := ⟨i.val - r, by have := i.isLt; omega⟩
    have hj : i.val = r + j.val := by dsimp [j]; omega
    rw [join_right p q hm _ j.castSucc hj, join_right p q hm _ j.succ (by simp; omega)]; exact hq j

private theorem join_cases (p : Fin (r + 1) → V) (q : Fin (ℓ + 1) → V) (hm : p (Fin.last r) = q 0)
    (i : Fin (r + ℓ + 1)) :
    (∃ j : Fin (r + 1), i.val = j.val ∧ join p q i = p j) ∨
    (∃ j : Fin (ℓ + 1), j ≠ 0 ∧ i.val = r + j.val ∧ join p q i = q j) := by
  by_cases hi : i.val ≤ r
  · let j : Fin (r + 1) := ⟨i.val, by omega⟩
    exact .inl ⟨j, rfl, join_left p q _ _ rfl⟩
  · let j : Fin (ℓ + 1) := ⟨i.val - r, by have := i.isLt; omega⟩
    have hj : i.val = r + j.val := by dsimp [j]; omega
    exact .inr ⟨j, Fin.ne_of_val_ne (by change i.val - r ≠ 0; omega), hj, join_right p q hm _ _ hj⟩

/-- Attach one simultaneous length-`ℓ` module to every leg. The new tips may coincide with
one another (in particular, they can all be the final endpoint), but must be new to the spider. -/
theorem IsSpider.extend {D : ℕ} {s : Legs V r t} (hs : IsSpider G z s) (y : Fin t → V)
    (hfresh : ∀ a, y a ∉ usedBy univ s) (hb : t * (r + ℓ + 3) ≤ D)
    (hroute : ∀ a, Routable G ℓ D (s a (Fin.last r)) (y a)) :
    ∃ p : Legs V (r + ℓ) t, Extends p s ∧ IsLayer G z y p := by
  classical
  let W := usedBy univ s ∪ univ.image y
  have hW : W.card + Fintype.card (Fin t) * (ℓ + 1) ≤ D := by
    have hold : (usedBy univ s).card ≤ t * (r + 1) := by simpa using card_usedBy_le univ s
    have hnew : (univ.image y).card ≤ t := card_image_le.trans_eq (by simp)
    calc
      _ ≤ (t * (r + 1) + t) + t * (ℓ + 1) := by
        rw [Fintype.card_fin]
        exact Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add hold hnew)) _
      _ = t * (r + ℓ + 3) := by simp only [Nat.mul_add, Nat.mul_succ]; omega
      _ ≤ _ := hb
  obtain ⟨q, hq, hd⟩ := select_routes _ _ W hW hroute
  have hm (a) : s a (Fin.last r) = q a 0 := (hq a).1.start.symm
  have noOld {a b : Fin t} {i : Fin (r + 1)} {j : Fin (ℓ + 1)} (hj : j ≠ 0) : s a i ≠ q b j := by
    intro he
    have hv := mem_usedBy (s := univ) (p := s) (mem_univ a) i
    by_cases hlast : j = Fin.last ℓ
    · subst j; exact hfresh b ((he.trans (hq b).1.finish) ▸ hv)
    · exact (hq b).2 _ (mem_union_left _ hv) ⟨j, hj, hlast, he.symm⟩
  have noTip {a : Fin t} {i : Fin (ℓ + 1)} (h0 : i ≠ 0) (hl : i ≠ Fin.last ℓ) (b : Fin t) :
      q a i ≠ y b := fun he => (hq a).2 _ (mem_union_right _ (mem_image_of_mem y (mem_univ b)))
        ⟨i, h0, hl, he⟩
  have newMeet {a b : Fin t} {i j : Fin (ℓ + 1)} (hi : i ≠ 0) (hj : j ≠ 0) (he : q a i = q b j) :
      i = j ∧ (a = b ∨ i = Fin.last ℓ) := by
    by_cases hab : a = b
    · subst b; exact ⟨(hq a).1.isPath.1 he, .inl rfl⟩
    by_cases hli : i = Fin.last ℓ
    · subst i
      by_cases hlj : j = Fin.last ℓ
      · exact ⟨hlj.symm, .inr rfl⟩
      · exact False.elim (noTip hj hlj a (he.symm.trans (hq a).1.finish))
    by_cases hlj : j = Fin.last ℓ
    · subst j; exact False.elim (noTip hi hli b (he.trans (hq b).1.finish))
    exact False.elim (hd hab _ ⟨i, hi, hli, he⟩ ⟨j, hj, hlj, rfl⟩)
  refine ⟨fun a => join (s a) (q a), ⟨by omega, fun a i => join_left _ _ _ _ rfl⟩, ?_⟩
  refine ⟨fun a => isWalk_join (hs.isPath a).2 (hq a).1.isPath.2 (hm a),
    fun a => (join_left _ _ _ 0 rfl).trans (hs.start a),
    fun a => (join_right _ _ (hm a) _ (Fin.last ℓ) rfl).trans (hq a).1.finish, ?_⟩
  intro a b i j he
  rcases join_cases _ _ (hm a) i with ⟨u, hui, hu⟩ | ⟨u, hu0, hui, hu⟩ <;>
    rcases join_cases _ _ (hm b) j with ⟨v, hvj, hv⟩ | ⟨v, hv0, hvj, hv⟩ <;>
    have huv := hu.symm.trans (he.trans hv)
  · by_cases hab : a = b
    · subst b
      exact ⟨Fin.ext (hui.trans ((congrArg Fin.val ((hs.isPath a).1 huv)).trans hvj.symm)), .inl rfl⟩
    · obtain ⟨rfl, rfl⟩ := hs.disjoint hab huv
      exact ⟨Fin.ext (hui.trans hvj.symm), .inr (.inl (Fin.ext hui))⟩
  · exact False.elim (noOld hv0 huv)
  · exact False.elim (noOld hu0 huv.symm)
  · obtain ⟨rfl, hab | rfl⟩ := newMeet hu0 hv0 huv
    · exact ⟨Fin.ext (hui.trans hvj.symm), .inl hab⟩
    · exact ⟨Fin.ext (hui.trans hvj.symm), .inr (.inr (Fin.ext hui))⟩

end Layers

section Assembly

variable {r m : ℕ} {z : V}

/-- A pool of this size always has `t` unused choices for the next layer. -/
def poolSize (k t : ℕ) := t * (k + 1)

/-- A uniform upper bound on the number of vertices forbidden when routing a module. -/
def routeBudget (k t : ℕ) := t * (k + 3)

/-- The pool reached after `m` alternations, starting in `A`. -/
def poolAfter (m : ℕ) (A B : Finset V) := if m % 2 = 0 then A else B

theorem poolAfter_succ (m : ℕ) (A B : Finset V) : poolAfter (m + 1) A B = poolAfter m B A := by
  unfold poolAfter
  split <;> split <;> first | rfl | omega

theorem IsThetaArray.endpoints_ne {z w : V} {p : Legs V k t} (h : IsThetaArray G z w p)
    (hk : 0 < k) (ht : 0 < t) : z ≠ w := by
  intro he
  let a : Fin t := ⟨0, ht⟩
  have hx := h.between a
  have hpos := hx.isPath.1 (hx.start.trans (he.trans hx.finish.symm))
  exact hk.ne' (congrArg Fin.val hpos).symm

/-- The junction at distance `r + j * ℓ` lies in the `j`th pool, on every leg. -/
def VisitsPools (r ℓ m : ℕ) (A B : Finset V) (p : Legs V k t) : Prop :=
  ∀ j ≤ m, ∀ a (i : Fin (k + 1)), i.val = r + j * ℓ → p a i ∈ poolAfter j A B

private theorem Extends.start_mem {s : Legs V r t} {p : Legs V k t} {A : Finset V}
    (hp : Extends p s) (hs : ∀ a, s a (Fin.last r) ∈ A) (a : Fin t) (i : Fin (k + 1))
    (hi : i.val = r) : p a i ∈ A := by
  have he : i = (Fin.last r).castLE (Nat.succ_le_succ hp.le) := Fin.ext hi
  rw [he, hp.agrees]; exact hs a

private theorem freshTips (C : Finset V) (s : Legs V r t) (hC : t * (r + 2) ≤ C.card) :
    ∃ f : Fin t ↪ V, ∀ a, f a ∈ C ∧ f a ∉ usedBy univ s := by
  classical
  have hc : (usedBy univ s).card ≤ t * (r + 1) := by simpa using card_usedBy_le univ s
  have h := le_card_sdiff (usedBy univ s) C
  obtain ⟨f⟩ : Nonempty (Fin t ↪ ↥(C \ usedBy univ s)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    rw [show r + 2 = (r + 1) + 1 by rfl, Nat.mul_succ] at hC
    omega
  exact ⟨⟨fun a => f a, fun _ _ he => f.injective (Subtype.ext he)⟩,
    fun a => mem_sdiff.mp (f a).property⟩

/-- **Modular assembly with prescribed stems.** From a spider of length `r`, route `m`
alternating modules of length `ℓ` on each leg, using a single fresh tip in the last layer.
The output certifies both the parity of the final pool and agreement with every stem.
No initial avoidance of the pools is needed: later tips are chosen outside the entire spider. -/
theorem assemble_modules {A B : Finset V} {s : Legs V r t}
    (hlen : r + m * ℓ = k) (hm : 0 < m) (hℓ : 0 < ℓ) (ht : 0 < t)
    (hA : poolSize k t ≤ A.card) (hB : poolSize k t ≤ B.card)
    (hR : ∀ x ∈ A, ∀ y ∈ B, Routable G ℓ (routeBudget k t) x y)
    (hs : IsSpider G z s) (hstart : ∀ a, s a (Fin.last r) ∈ A) :
    ∃ w ∈ poolAfter m A B, z ≠ w ∧ ∃ p : Legs V k t, IsThetaArray G z w p ∧ Extends p s ∧
      VisitsPools r ℓ m A B p := by
  induction m generalizing r A B with
  | zero => omega
  | succ m ih =>
    have hlen' : r + ℓ + m * ℓ = k := by rw [Nat.succ_mul] at hlen; omega
    have hle : r + ℓ ≤ k := by omega
    obtain ⟨f, hf⟩ := freshTips B s ((Nat.mul_le_mul_left t (show r + 2 ≤ k + 1 by omega)).trans hB)
    have extend (y : Fin t → V) (hy : ∀ a, y a ∈ B ∧ y a ∉ usedBy univ s) :=
      hs.extend y (fun a => (hy a).2) (Nat.mul_le_mul_left t (show r + ℓ + 3 ≤ k + 3 by omega))
        (fun a => hR _ (hstart a) _ (hy a).1)
    cases m with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero] at hlen'
      clear hlen
      subst k
      let a : Fin t := ⟨0, ht⟩
      obtain ⟨p, hps, hL⟩ := extend (fun _ => f a) (fun _ => hf a)
      refine ⟨f a, (hf a).1, hL.toThetaArray.endpoints_ne (by omega) ht, p, hL.toThetaArray, hps, ?_⟩
      intro j hj b i hi
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact hps.start_mem hstart b i (by simpa using hi)
      · have he : i = Fin.last (r + ℓ) := Fin.ext (by simpa using hi)
        rw [he, hL.finish]; exact (hf a).1
    | succ m =>
      obtain ⟨p, hps, hL⟩ := extend f hf
      obtain ⟨w, hw, hn, q, hq, hqp, hvisit⟩ := ih hlen' (by omega) hB hA
        (fun _ hy _ hx => (hR _ hx _ hy).symm) (hL.toSpider f.injective)
        (fun a => hL.finish a ▸ (hf a).1)
      refine ⟨w, by rw [poolAfter_succ]; exact hw, hn, q, hq, hqp.trans hps, ?_⟩
      intro j hj a i hi
      cases j with
      | zero => exact (hqp.trans hps).start_mem hstart a i (by simpa using hi)
      | succ j =>
        rw [poolAfter_succ]; apply hvisit j (by omega) a i
        rw [Nat.succ_mul] at hi; omega

/-- **Theta assembly from complete ample pairs.** The quotient specifies the number of
modules and the remainder is the stem length. In the divisible case the stem array may
be constant. Only cross-pool pairs, oriented from `A` to `B`, are required. -/
theorem assemble {A B : Finset V} {s : Legs V (k % ℓ) t}
    (hℓ : 0 < ℓ) (hle : ℓ ≤ k) (ht : 0 < t)
    (hA : poolSize k t ≤ A.card) (hB : poolSize k t ≤ B.card)
    (hQ : ∀ x ∈ A, ∀ y ∈ B, Ample G ℓ (routeBudget k t) x y)
    (hs : IsSpider G z s) (hstart : ∀ a, s a (Fin.last (k % ℓ)) ∈ A) :
    ∃ w ∈ poolAfter (k / ℓ) A B, z ≠ w ∧ ∃ p : Legs V k t, IsThetaArray G z w p ∧ Extends p s ∧
      VisitsPools (k % ℓ) ℓ (k / ℓ) A B p :=
  assemble_modules (by rw [Nat.mul_comm (k / ℓ)]; exact Nat.mod_add_div ..) (Nat.div_pos hle hℓ) hℓ ht
    hA hB (fun x hx y hy => (hQ x hx y hy).routable) hs hstart

/-- The graph-containment conclusion of `assemble` in the conventional theta range. -/
theorem theta_isContained_of_ample {A B : Finset V} {s : Legs V (k % ℓ) t}
    (hk : 2 ≤ k) (ht : 2 ≤ t) (hℓ : 0 < ℓ) (hle : ℓ ≤ k)
    (hA : poolSize k t ≤ A.card) (hB : poolSize k t ≤ B.card)
    (hQ : ∀ x ∈ A, ∀ y ∈ B, Ample G ℓ (routeBudget k t) x y)
    (hs : IsSpider G z s) (hstart : ∀ a, s a (Fin.last (k % ℓ)) ∈ A) : theta k t ⊑ G := by
  obtain ⟨_, _, _, _, hp, _⟩ := assemble hℓ hle (by omega) hA hB hQ hs hstart
  exact ⟨hp.toCopy (by omega) (by omega)⟩

/-- If `ℓ ∣ k`, any `z ∈ A` is an admissible common root: no nontrivial spider witness. -/
theorem assemble_of_dvd {A B : Finset V} (hk : 0 < k) (ht : 0 < t) (hℓ : 0 < ℓ) (hd : ℓ ∣ k)
    (hA : poolSize k t ≤ A.card) (hB : poolSize k t ≤ B.card)
    (hQ : ∀ x ∈ A, ∀ y ∈ B, Ample G ℓ (routeBudget k t) x y) (hz : z ∈ A) :
    ∃ w ∈ poolAfter (k / ℓ) A B, z ≠ w ∧ ∃ p : Legs V k t, IsThetaArray G z w p := by
  have hlen : 0 + (k / ℓ) * ℓ = k := by rw [Nat.zero_add, Nat.div_mul_cancel hd]
  obtain ⟨w, hw, hn, p, hp, _⟩ := assemble_modules hlen (Nat.div_pos (Nat.le_of_dvd hk hd) hℓ) hℓ ht
    hA hB (fun x hx y hy => (hQ x hx y hy).routable) (IsSpider.zero G t z) (fun _ => hz)
  exact ⟨w, hw, hn, p, hp⟩

end Assembly
end Erdos571.UpperThetaAssembly
