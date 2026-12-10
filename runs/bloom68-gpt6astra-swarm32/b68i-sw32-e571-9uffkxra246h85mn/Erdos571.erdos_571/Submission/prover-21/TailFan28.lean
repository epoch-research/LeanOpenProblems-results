import Submission.PathBroom28
import Submission.StarPath28

/-!
# Indexed tail fans, including zero-length tails

This is the common interface between path-to-broom extraction and the later
heavy-path concatenation step. Positive tail positions are globally distinct;
the centre of a fan is deliberately shared by its incident arms. At length
zero all arms at one centre are the same constant path.
-/

set_option maxHeartbeats 800000

namespace Erdos571.TailFan28

open Finset
open scoped Classical

variable {V : Type*}

/-- An indexed fan of tails attached to distinct neighbours of one anchor. -/
structure TailFan (G : SimpleGraph V) (u : V) (Q t r : ℕ) where
  center : Fin Q → V
  tail : Fin Q → Fin t → Fin (r + 1) → V
  center_injective : Function.Injective center
  adjacent : ∀ h, G.Adj u (center h)
  start : ∀ h a, tail h a 0 = center h
  walk : ∀ h a, PathCounting.IsWalk G (tail h a)
  simple : ∀ h a, Function.Injective (tail h a)
  avoid_root : ∀ h a i, tail h a i ≠ u
  positions_injective : Function.Injective
    (fun z : Fin Q × Fin t × Fin r => tail z.1 z.2.1 z.2.2.succ)
  positions_ne_centers : ∀ h a (i : Fin r) k, tail h a i.succ ≠ center k

namespace TailFan

variable {G : SimpleGraph V} {u : V} {Q t r : ℕ} (F : TailFan G u Q t r)

/-- All reserved fan vertices except the anchor: centres and positive tail positions. -/
noncomputable def usedVertices : Finset V := by
  classical
  exact (Finset.univ.image F.center) ∪
    (Finset.univ.image (fun z : Fin Q × Fin t × Fin r => F.tail z.1 z.2.1 z.2.2.succ))

/-- All reserved vertices, including the fan anchor. -/
noncomputable def reservedVertices : Finset V := by
  classical
  exact insert u F.usedVertices

lemma mem_usedVertices (v : V) : v ∈ F.usedVertices ↔
    (∃ h, F.center h = v) ∨ ∃ (h : Fin Q) (a : Fin t) (i : Fin r), F.tail h a i.succ = v := by
  classical
  simp only [usedVertices, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (hc | ⟨⟨h, a, i⟩, hi⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨h, a, i, hi⟩
  · rintro (hc | ⟨h, a, i, hi⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨⟨h, a, i⟩, hi⟩

lemma center_mem_usedVertices (h : Fin Q) : F.center h ∈ F.usedVertices :=
  (F.mem_usedVertices _).mpr (Or.inl ⟨h, rfl⟩)

lemma tail_mem_usedVertices (h : Fin Q) (a : Fin t) (i : Fin (r + 1)) :
    F.tail h a i ∈ F.usedVertices := by
  induction i using Fin.cases with
  | zero => simpa only [F.start] using F.center_mem_usedVertices h
  | succ i => exact (F.mem_usedVertices _).mpr (Or.inr ⟨h, a, i, rfl⟩)

lemma root_not_mem_usedVertices : u ∉ F.usedVertices := by
  intro hu
  rcases (F.mem_usedVertices u).mp hu with ⟨h, hh⟩ | ⟨h, a, i, hi⟩
  · exact (F.adjacent h).ne hh.symm
  · exact F.avoid_root h a i.succ hi

lemma usedVertices_card_le : F.usedVertices.card ≤ Q + Q * t * r := by
  classical
  calc
    F.usedVertices.card ≤ (Finset.univ.image F.center).card +
        (Finset.univ.image
          (fun z : Fin Q × Fin t × Fin r => F.tail z.1 z.2.1 z.2.2.succ)).card :=
      Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin Q)).card +
        (Finset.univ : Finset (Fin Q × Fin t × Fin r)).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = Q + Q * t * r := by simp [Nat.mul_assoc]

lemma reservedVertices_card_le : F.reservedVertices.card ≤ 1 + Q + Q * t * r := by
  classical
  have h := F.usedVertices_card_le
  rw [reservedVertices, Finset.card_insert_of_notMem F.root_not_mem_usedVertices]
  omega

/-- Endpoint restrictions, with a repeated endpoint at each centre allowed exactly
when the tail length is zero. -/
def EndsIn (Y : Set V) : Prop := ∀ h a, F.tail h a (Fin.last r) ∈ Y

/-- Avoidance includes centres and all positive positions, so it is safe to
insert the whole fan into a later forbidden set. -/
def Avoids (Z : Set V) : Prop := ∀ v ∈ F.usedVertices, v ∉ Z

lemma avoids_of_tail {Z : Set V} (ht : 0 < t)
    (havoid : ∀ h a i, F.tail h a i ∉ Z) : F.Avoids Z := by
  intro v hv
  rcases (F.mem_usedVertices v).mp hv with ⟨h, rfl⟩ | ⟨h, a, i, rfl⟩
  · simpa only [F.start] using havoid h ⟨0, ht⟩ 0
  · exact havoid h a i.succ

lemma tail_avoids {Z : Set V} (hF : F.Avoids Z)
    (h : Fin Q) (a : Fin t) (i : Fin (r + 1)) : F.tail h a i ∉ Z :=
  hF _ (F.tail_mem_usedVertices h a i)

lemma center_avoids {Z : Set V} (hF : F.Avoids Z) (h : Fin Q) : F.center h ∉ Z :=
  hF _ (F.center_mem_usedVertices h)

lemma endpoint_injective (hr : 0 < r) :
    Function.Injective (fun z : Fin Q × Fin t => F.tail z.1 z.2 (Fin.last r)) := by
  let i : Fin r := ⟨r - 1, by omega⟩
  have hi : i.succ = Fin.last r := by apply Fin.ext; dsimp [i]; omega
  intro z w hzw
  have h := F.positions_injective (a₁ := (z.1, z.2, i)) (a₂ := (w.1, w.2, i))
    (by simpa only [hi] using hzw)
  exact congrArg (fun x : Fin Q × Fin t × Fin r => (x.1, x.2.1)) h

lemma endpoint_ne_centers (hr : 0 < r) (h : Fin Q) (a : Fin t) (k : Fin Q) :
    F.tail h a (Fin.last r) ≠ F.center k := by
  let i : Fin r := ⟨r - 1, by omega⟩
  have hi : i.succ = Fin.last r := by apply Fin.ext; dsimp [i]; omega
  simpa only [hi] using F.positions_ne_centers h a i k

lemma reservedVertices_avoids {Z : Set V} (hF : F.Avoids Z) (hu : u ∉ Z) :
    ∀ v ∈ F.reservedVertices, v ∉ Z := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hu
  · exact hF v hv

/-- The direction used when appending the fan to a chain of heavy paths: from
the leaf in the reservoir towards its intended branch centre. -/
def reverseTail (h : Fin Q) (a : Fin t) (i : Fin (r + 1)) : V :=
  F.tail h a i.rev

@[simp] lemma reverseTail_first (h : Fin Q) (a : Fin t) :
    F.reverseTail h a 0 = F.tail h a (Fin.last r) := by
  simp [reverseTail]

@[simp] lemma reverseTail_last (h : Fin Q) (a : Fin t) :
    F.reverseTail h a (Fin.last r) = F.center h := by
  simp [reverseTail, F.start]

lemma reverseTail_walk (h : Fin Q) (a : Fin t) :
    PathCounting.IsWalk G (F.reverseTail h a) := by
  intro i
  simpa only [reverseTail, Fin.rev_castSucc, Fin.rev_succ] using (F.walk h a i.rev).symm

lemma reverseTail_simple (h : Fin Q) (a : Fin t) :
    Function.Injective (F.reverseTail h a) :=
  (F.simple h a).comp Fin.rev_injective

lemma reverseTail_avoid_root (h : Fin Q) (a : Fin t) (i : Fin (r + 1)) :
    F.reverseTail h a i ≠ u := F.avoid_root h a i.rev

/-- All nonterminal positions of the reversed tails, including their initial
reservoir leaves, are globally distinct. This remains valid at length zero. -/
lemma reverse_positions_injective : Function.Injective
    (fun z : Fin Q × Fin t × Fin r => F.reverseTail z.1 z.2.1 z.2.2.castSucc) := by
  rintro ⟨h, a, i⟩ ⟨k, b, j⟩ he
  change F.tail h a i.castSucc.rev = F.tail k b j.castSucc.rev at he
  rw [Fin.rev_castSucc, Fin.rev_castSucc] at he
  have hpos := F.positions_injective (a₁ := (h, a, i.rev)) (a₂ := (k, b, j.rev)) he
  have hhk : h = k := congrArg (fun x : Fin Q × Fin t × Fin r => x.1) hpos
  have hab : a = b := congrArg (fun x : Fin Q × Fin t × Fin r => x.2.1) hpos
  have hij : i = j := Fin.rev_injective
    (congrArg (fun x : Fin Q × Fin t × Fin r => x.2.2) hpos)
  subst k
  subst b
  subst j
  rfl

lemma reverse_positions_ne_centers (h : Fin Q) (a : Fin t) (i : Fin r) (k : Fin Q) :
    F.reverseTail h a i.castSucc ≠ F.center k := by
  simpa only [reverseTail, Fin.rev_castSucc] using F.positions_ne_centers h a i.rev k

lemma reverseTail_mem_usedVertices (h : Fin Q) (a : Fin t) (i : Fin (r + 1)) :
    F.reverseTail h a i ∈ F.usedVertices := F.tail_mem_usedVertices h a i.rev

lemma reverseTail_avoids {Z : Set V} (hF : F.Avoids Z)
    (h : Fin Q) (a : Fin t) (i : Fin (r + 1)) : F.reverseTail h a i ∉ Z :=
  hF _ (F.reverseTail_mem_usedVertices h a i)

end TailFan

/-- Index a concrete extracted broom, retaining a witness in the original path
family for every arm. -/
noncomputable def ofBroom {n Q t : ℕ} {G : SimpleGraph V} {u : V}
    {P : Finset (Fin (n + 3) → V)} (B : PathBroom28.BroomSystem G u P Q t)
    (ht : 0 < t) : TailFan G u Q t (n + 1) := by
  classical
  let e (h : Fin Q) : Fin t ≃ B.tails h := (Finset.equivFinOfCardEq (B.tails_card h)).symm
  let q (h : Fin Q) (a : Fin t) : Fin (n + 2) → V := (e h a).1
  have hmem (h : Fin Q) (a : Fin t) : q h a ∈ B.tails h := (e h a).2
  have hq (h : Fin Q) (a : Fin t) := B.tails_good h (q h a) (hmem h a)
  have hqin (h : Fin Q) : Function.Injective (q h) := by
    intro a b hab
    exact (e h).injective (Subtype.ext hab)
  have hv (h : Fin Q) (a : Fin t) (i : Fin (n + 2)) :
      q h a i ∈ (B.tails h).biUnion PathBroom28.vertices := by
    apply Finset.mem_biUnion.mpr
    exact ⟨q h a, hmem h a, (PathBroom28.mem_vertices _ _).mpr ⟨i, rfl⟩⟩
  have hs (h : Fin Q) (a : Fin t) (i : Fin (n + 1)) :
      q h a i.succ ∈ PathBroom28.support (q h a) :=
    (PathBroom28.mem_support _ _).mpr ⟨i, rfl⟩
  refine {
    center := B.center
    tail := q
    center_injective := B.centers_injective
    adjacent := B.adjacent
    start := fun h a => (hq h a).1
    walk := fun h a => (hq h a).2.1
    simple := fun h a => (hq h a).2.2.1
    avoid_root := ?_
    positions_injective := ?_
    positions_ne_centers := ?_ }
  · intro h a i hei
    exact (hq h a).2.2.2 ((PathBroom28.mem_vertices _ _).mpr ⟨i, hei⟩)
  · rintro ⟨h, a, i⟩ ⟨k, b, j⟩ heq
    change q h a i.succ = q k b j.succ at heq
    have hhk : h = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (B.tails_across hne) (hv h a i.succ)
        (by rw [heq]; exact hv k b j.succ)
    subst k
    have hab : a = b := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (B.tails_within h (hmem h a) (hmem h b) (fun he => hne (hqin h he)))
        (hs h a i) (by rw [heq]; exact hs h b j)
    subst b
    have hij : i = j := Fin.succ_injective _ ((hq h a).2.2.1 heq)
    subst j
    rfl
  · intro h a i k heq
    by_cases hhk : h = k
    · subst k
      have hi := (hq h a).2.2.1 (heq.trans (hq h a).1.symm)
      exact Fin.succ_ne_zero i hi
    · exact Finset.disjoint_left.mp (B.tails_across hhk) (hv h a i.succ)
        (by rw [heq, ← (hq k ⟨0, ht⟩).1]; exact hv k ⟨0, ht⟩ 0)

/-- Every indexed tail in `ofBroom` is still the tail of one original member. -/
lemma ofBroom_witness {n Q t : ℕ} {G : SimpleGraph V} {u : V}
    {P : Finset (Fin (n + 3) → V)} (B : PathBroom28.BroomSystem G u P Q t)
    (ht : 0 < t) (h : Fin Q) (a : Fin t) :
    ∃ p ∈ P, Fin.tail p = (ofBroom B ht).tail h a := by
  classical
  have hm : (ofBroom B ht).tail h a ∈ B.tails h :=
    ((Finset.equivFinOfCardEq (B.tails_card h)).symm a).2
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hm
  exact ⟨p, B.arms_subset h hp, he⟩

/-- Zero-length tails: each selected neighbour can be reused at all its incident
arms, without claiming that those constant tails are distinct. -/
def ofStar {G : SimpleGraph V} {u : V} {Q : ℕ} (t : ℕ)
    (c : Fin Q ↪ V) (hadj : ∀ h, G.Adj u (c h)) : TailFan G u Q t 0 where
  center := c
  tail := fun h _ _ => c h
  center_injective := c.injective
  adjacent := hadj
  start := fun _ _ => rfl
  walk := fun _ _ i => Fin.elim0 i
  simple := fun _ _ i j _ => by apply Fin.ext; omega
  avoid_root := fun h _ _ => (hadj h).ne.symm
  positions_injective := fun x => Fin.elim0 x.2.2
  positions_ne_centers := fun _ _ i => Fin.elim0 i

/-- Positive-length extraction preserves every endpoint and forbidden-vertex
restriction imposed on the original family. -/
theorem exists_tailFan_pos [Fintype V] (G : SimpleGraph V)
    (D n Q t : ℕ) (hD : ∀ v, G.degree v ≤ D) (ht : 0 < t)
    (u : V) (Y Z : Set V) (P : Finset (Fin (n + 3) → V))
    (hstart : ∀ p ∈ P, p 0 = u)
    (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (hsimple : ∀ p ∈ P, Function.Injective p)
    (hend : ∀ p ∈ P, p (Fin.last (n + 2)) ∈ Y)
    (havoid : ∀ p ∈ P, ∀ i, p i ∉ Z)
    (hlarge : PathBroom28.broomThreshold (n + 2) D Q t < P.card) :
    ∃ F : TailFan G u Q t (n + 1), F.EndsIn Y ∧ F.Avoids Z ∧
      ∀ h a, ∃ p ∈ P, Fin.tail p = F.tail h a := by
  obtain ⟨B⟩ := PathBroom28.exists_brooms_add_two G D n Q t hD ht u P
    hstart hwalk hsimple hlarge
  let F := ofBroom B ht
  have hwitness : ∀ h a, ∃ p ∈ P, Fin.tail p = F.tail h a := ofBroom_witness B ht
  refine ⟨F, ?_, ?_, hwitness⟩
  · intro h a
    obtain ⟨p, hp, he⟩ := hwitness h a
    rw [← he]
    exact hend p hp
  · apply F.avoids_of_tail ht
    intro h a i
    obtain ⟨p, hp, he⟩ := hwitness h a
    rw [← he]
    exact havoid p hp i.succ

/-- Zero-tail-length extraction, retaining the original one-edge witnesses. -/
theorem exists_tailFan_zero (G : SimpleGraph V) (Q t : ℕ)
    (u : V) (Y Z : Set V) (P : Finset (Fin 2 → V))
    (hstart : ∀ p ∈ P, p 0 = u)
    (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (hend : ∀ p ∈ P, p 1 ∈ Y)
    (havoid : ∀ p ∈ P, ∀ i, p i ∉ Z)
    (hcard : Q ≤ P.card) :
    ∃ F : TailFan G u Q t 0, F.EndsIn Y ∧ F.Avoids Z ∧
      ∀ h a, ∃ p ∈ P, Fin.tail p = F.tail h a := by
  obtain ⟨c, hc, hy, hz, hw⟩ :=
    StarPath28.exists_star_to_avoiding G u P Q Y Z hstart hwalk hend havoid hcard
  let F := ofStar t c hc
  refine ⟨F, ?_, ?_, ?_⟩
  · exact fun h _ => hy h
  · intro v hv
    rcases (F.mem_usedVertices v).mp hv with ⟨h, rfl⟩ | ⟨_, _, i, _⟩
    · exact hz h
    · exact Fin.elim0 i
  · intro h a
    obtain ⟨p, hp, _, he⟩ := hw h
    refine ⟨p, hp, ?_⟩
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    exact he

/-- A common coefficient for both genuine brooms and zero-length tail stars. -/
def fanCoefficient (Q t r : ℕ) : ℕ :=
  Q * t * (r + 1) ^ 2 + (r + 1) * (t - 1) * r + Q

lemma broomThreshold_le_fanCoefficient (D Q t r : ℕ) :
    PathBroom28.broomThreshold (r + 1) D Q t ≤ fanCoefficient Q t r * D ^ r := by
  simp only [PathBroom28.broomThreshold, Nat.add_sub_cancel, fanCoefficient]
  exact Nat.mul_le_mul_right (D ^ r) (Nat.le_add_right _ _)

/-- Unified extraction for every remainder `r ≥ 0`. The only large-family
hypothesis has the required degree scale `D^r`; all support counts and
avoidance properties are conclusions of the indexed record. -/
theorem exists_tailFan [Fintype V] (G : SimpleGraph V)
    (D Q t r : ℕ) (hD : ∀ v, G.degree v ≤ D) (ht : 0 < t)
    (u : V) (Y Z : Set V) (P : Finset (Fin (r + 2) → V))
    (hstart : ∀ p ∈ P, p 0 = u)
    (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (hsimple : ∀ p ∈ P, Function.Injective p)
    (hend : ∀ p ∈ P, p (Fin.last (r + 1)) ∈ Y)
    (havoid : ∀ p ∈ P, ∀ i, p i ∉ Z)
    (hlarge : fanCoefficient Q t r * D ^ r < P.card) :
    ∃ F : TailFan G u Q t r, F.EndsIn Y ∧ F.Avoids Z ∧
      ∀ h a, ∃ p ∈ P, Fin.tail p = F.tail h a := by
  cases r with
  | zero =>
    apply exists_tailFan_zero G Q t u Y Z P hstart hwalk hend havoid
    have hcoef : Q ≤ fanCoefficient Q t 0 := by simp [fanCoefficient]
    simp only [pow_zero, Nat.mul_one] at hlarge
    exact hcoef.trans hlarge.le
  | succ n =>
    apply exists_tailFan_pos G D n Q t hD ht u Y Z P hstart hwalk hsimple hend havoid
    exact (broomThreshold_le_fanCoefficient D Q t (n + 1)).trans_lt hlarge


end Erdos571.TailFan28
