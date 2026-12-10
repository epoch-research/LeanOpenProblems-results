import Submission.CorridorDefs
import Submission.HookCore

/-!
# Extracting a corridor core

First synchronize the vertex roles and the ordered pair of hubs. In that fiber,
paths with the same central edge inject into one pinned slice family; paths
with the same vertex in a specified middle position inject into a product of
two pinned slice families. A maximal conflict-free family covers the hub fiber
by its closed conflict neighborhoods. All estimates are over `ℕ`.
-/

namespace Erdos571.Corridor

open Finset Function

variable {V : Type*} {k M : ℕ}

/-- Division-free loss, apart from the square of the host order. -/
def extractLoss (k M : ℕ) : ℕ := (k+3)^(k+3) * (1 + M + (k-1)*M^2)

theorem extractLoss_pos (k M : ℕ) : 0 < extractLoss k M := by
  unfold extractLoss
  positivity

/-- Evaluate equal slices at an ambient index in their common interval. -/
private theorem agree_on_slice {l a b : ℕ} {h : a+b ≤ l} {p q : Seq V l}
    (he : slice p a b h = slice q a b h) (t : Fin (l+1))
    (hlo : a ≤ t.val) (hhi : t.val ≤ a+b) : p t = q t := by
  let j : Fin (b+1) := ⟨t.val-a, by omega⟩
  have ht : (⟨a+j.val, by have := j.isLt; omega⟩ : Fin (l+1)) = t := by
    apply Fin.ext
    dsimp [j]
    omega
  simpa only [slice, ht] using congrFun he j

section Fibers

variable [Fintype V] {Ω S : Finset (Seq V (k+2))} {u v : V}

open scoped Classical in
/-- With both hubs fixed, the central slice determines the entire path. -/
private theorem edgeFiber_le (hS : S ⊆ Ω)
    (hh : ∀ p ∈ S, p 0 = u ∧ p (Fin.last (k+2)) = v)
    (hk : 1 ≤ k) (hs : SliceBound Ω k M) (x z : V) :
    (S.filter (fun p => atL p = x ∧ atR p = z)).card ≤ M := by
  classical
  let f (p : Seq V (k+2)) := slice p 1 k (by omega)
  refine (card_le_card_of_injOn (t := pin (Ω.image f) x z) f ?_ ?_).trans
    (hs 1 k (by omega) hk le_rfl x z)
  · intro p hp
    obtain ⟨hp, hx, hz⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_image_of_mem f (hS hp), hx, ?_⟩
    exact (congrArg p (Fin.ext (Nat.add_comm 1 k))).trans hz
  · intro p hp q hq he
    have hp' := hh p (mem_filter.mp hp).1
    have hq' := hh q (mem_filter.mp hq).1
    funext t
    by_cases h₀ : t.val = 0
    · rw [show t = 0 from Fin.ext h₀]
      exact hp'.1.trans hq'.1.symm
    by_cases h₁ : t.val = k+2
    · rw [show t = Fin.last (k+2) from Fin.ext h₁]
      exact hp'.2.trans hq'.2.symm
    exact agree_on_slice he t (by omega) (by have := t.isLt; omega)

open scoped Classical in
/-- Both sides of a cut in `[2,k]` have between one and `k` edges. -/
private theorem middleFiber_le (hS : S ⊆ Ω)
    (hh : ∀ p ∈ S, p 0 = u ∧ p (Fin.last (k+2)) = v)
    (hs : SliceBound Ω k M) (i : Fin (k+3)) (hi : 2 ≤ i.val) (hik : i.val ≤ k) (y : V) :
    (S.filter (fun p => p i = y)).card ≤ M^2 := by
  classical
  let b := k+2-i.val
  have hab : i.val+b = k+2 := by dsimp [b]; omega
  let f (p : Seq V (k+2)) := slice p 0 i.val (by omega)
  let g (p : Seq V (k+2)) := slice p i.val b hab.le
  let A := pin (Ω.image f) u y
  let B := pin (Ω.image g) y v
  refine (card_le_card_of_injOn (t := A ×ˢ B) (fun p => (f p, g p)) ?_ ?_).trans ?_
  · intro p hp
    obtain ⟨hp, hy⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := hh p hp
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem f (hS hp), hu, ?_⟩,
      mem_filter.mpr ⟨mem_image_of_mem g (hS hp), hy, ?_⟩⟩
    · exact (congrArg p (Fin.ext (Nat.zero_add i.val))).trans hy
    · exact (congrArg p (Fin.ext hab)).trans hv
  · intro p _ q _ he
    funext t
    by_cases ht : t.val ≤ i.val
    · exact agree_on_slice (h := show 0+i.val ≤ k+2 by omega) (congrArg Prod.fst he) t (by omega) (by omega)
    · exact agree_on_slice (h := hab.le) (congrArg Prod.snd he) t (by omega) (by have := t.isLt; omega)
  · rw [card_product, sq]
    exact Nat.mul_le_mul (hs 0 i.val (by omega) (by omega) hik u y)
      (hs i.val b hab.le (by dsimp [b]; omega) (by dsimp [b]; omega) y v)

end Fibers

open scoped Classical in
/-- Closed-neighborhood packing bound. A largest independent subfamily is
maximal, hence its neighborhoods cover `S`. Reflexivity accounts for the
selected vertices themselves, without needing a separate diagonal term. -/
private theorem pack {α : Type*} (S : Finset α) (r : α → α → Prop)
    (hr : ∀ a, r a a) (hsym : ∀ a b, r a b → r b a) (B : ℕ)
    (hB : ∀ p ∈ S, (S.filter (r p)).card ≤ B) :
    ∃ P ⊆ S, (∀ p ∈ P, ∀ q ∈ P, r p q → p = q) ∧ S.card ≤ B * P.card := by
  classical
  let ok (T : Finset α) := ∀ p ∈ T, ∀ q ∈ T, r p q → p = q
  let good := S.powerset.filter ok
  obtain ⟨P, hP, hmax⟩ := good.exists_max_image Finset.card ⟨∅, by simp [good, ok]⟩
  obtain ⟨hsub, hind⟩ := mem_filter.mp hP
  have hPS := mem_powerset.mp hsub
  have hcov : S ⊆ P.biUnion (fun p => S.filter (r p)) := by
    intro q hq
    by_contra h
    have hn (p) (hp : p ∈ P) : ¬ r p q := fun hr' =>
      h (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hq, hr'⟩⟩)
    have hqP : q ∉ P := fun hq' => hn q hq' (hr q)
    have hi : ok (insert q P) := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haP <;> rcases mem_insert.mp hb with rfl | hbP
      · rfl
      · exact (hn _ hbP (hsym _ _ hab)).elim
      · exact (hn _ haP hab).elim
      · exact hind a haP b hbP hab
    have hh := hmax (insert q P) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hq hPS), hi⟩)
    rw [card_insert_of_notMem hqP] at hh
    omega
  refine ⟨P, hPS, hind, (card_le_card hcov).trans ?_⟩
  simpa only [mul_comm B] using
    card_biUnion_le_card_mul P (fun p => S.filter (r p)) B (fun p hp => hB p (hPS hp))

/-- Index the interior of the central `k`-edge slice in the whole corridor. -/
private def mid (k : ℕ) (j : Fin (k-1)) : Fin (k+3) := ⟨j.val+2, by have := j.isLt; omega⟩

/-- Two closed-neighborhood conflicts: agreement on the entire endpoint pair,
or agreement on any one specified middle coordinate. -/
private def conflict (p q : Seq V (k+2)) : Prop :=
  (atL q = atL p ∧ atR q = atR p) ∨ ∃ j : Fin (k-1), q (mid k j) = p (mid k j)

open scoped Classical in
private theorem conflictFiber_le [Fintype V] {Ω S : Finset (Seq V (k+2))} {u v : V}
    (hS : S ⊆ Ω) (hh : ∀ p ∈ S, p 0 = u ∧ p (Fin.last (k+2)) = v)
    (hk : 1 ≤ k) (hs : SliceBound Ω k M) (p : Seq V (k+2)) :
    (S.filter (conflict p)).card ≤ M + (k-1)*M^2 := by
  classical
  let E := S.filter (fun q => atL q = atL p ∧ atR q = atR p)
  let F (j : Fin (k-1)) := S.filter (fun q => q (mid k j) = p (mid k j))
  have hcov : S.filter (conflict p) ⊆ E ∪ univ.biUnion F := by
    intro q hq
    obtain ⟨hq, he | ⟨j, hj⟩⟩ := mem_filter.mp hq
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, he⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hq, hj⟩⟩)
  refine (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add
    (edgeFiber_le hS hh hk hs _ _) ?_))
  have hF (j : Fin (k-1)) : (F j).card ≤ M^2 :=
    middleFiber_le hS hh hs (mid k j) (by dsimp [mid]; omega)
      (by have := j.isLt; dsimp [mid]; omega) _
  simpa only [card_univ, Fintype.card_fin] using
    card_biUnion_le_card_mul univ F (M^2) (fun j _ => hF j)

/-- Extract a nonempty core with supporting paths from the original family.
No degree bound or decidable adjacency is needed. -/
theorem extractCore_subset [Fintype V] (G : SimpleGraph V) (hk : 1 ≤ k)
    (Ω : Finset (Seq V (k+2))) (hne : Ω.Nonempty)
    (hw : ∀ p ∈ Ω, IsWalk G p) (hi : ∀ p ∈ Ω, Injective p) (hs : SliceBound Ω k M) :
    ∃ c : Core G k, c.P ⊆ Ω ∧ c.P.Nonempty ∧
      Ω.card ≤ extractLoss k M * (Fintype.card V)^2 * c.P.card := by
  classical
  obtain ⟨c, hc⟩ := HookCore.exists_roleMap Ω hi
  let S := HookCore.inRoles Ω c
  have hrole : Ω.card ≤ (k+3)^(k+3) * S.card := by simpa only [Fintype.card_fin] using hc
  let key (p : Seq V (k+2)) := (p 0, p (Fin.last (k+2)))
  let T (uv : V × V) := S.filter fun p => key p = uv
  obtain ⟨uv, _, hmax⟩ := (univ : Finset (V × V)).exists_max_image (fun uv => (T uv).card)
    (hne.elim fun p _ => ⟨key p, mem_univ _⟩)
  have hhub : S.card ≤ (Fintype.card V)^2 * (T uv).card := by
    rw [mul_comm, sq, ← Fintype.card_prod, ← card_univ]
    exact card_le_mul_card_image_of_maps_to (fun _ _ => mem_univ _) _ hmax
  have hT {p} (hp : p ∈ T uv) : p ∈ S := (mem_filter.mp hp).1
  have hTΩ : T uv ⊆ Ω := fun _ hp => (HookCore.mem_inRoles.mp (hT hp)).1
  have hpin (p) (hp : p ∈ T uv) : p 0 = uv.1 ∧ p (Fin.last (k+2)) = uv.2 :=
    Prod.ext_iff.mp (mem_filter.mp hp).2
  have hsym (p q : Seq V (k+2)) (h : conflict p q) : conflict q p := by
    rcases h with ⟨hx, hz⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨hx.symm, hz.symm⟩
    · exact Or.inr ⟨j, hj.symm⟩
  obtain ⟨P, hPS, hind, hcard⟩ := pack (T uv) conflict (fun _ => Or.inl ⟨rfl,rfl⟩) hsym
    (M + (k-1)*M^2) (fun p _ => conflictFiber_le hTΩ hpin hk hs p)
  let C : Core G k := {
    hubL := uv.1, hubR := uv.2, role := c, P := P
    roles := fun _ hp => (HookCore.mem_inRoles.mp (hT (hPS hp))).2
    walks := fun p hp => hw p (hTΩ (hPS hp))
    hubs := fun p hp => hpin p (hPS hp)
    unique_edge := fun p hp q hq hx hz => hind p hp q hq (.inl ⟨hx.symm,hz.symm⟩)
    unique_middle := by
      intro p hp q hq i hlo hhi he
      let j : Fin (k-1) := ⟨i.val-2, by omega⟩
      have hj : mid k j = i := Fin.ext (by dsimp [mid, j]; omega)
      exact hind p hp q hq (.inr ⟨j, hj ▸ he.symm⟩) }
  have hbudget : Ω.card ≤ extractLoss k M * (Fintype.card V)^2 * P.card := calc
    Ω.card ≤ (k+3)^(k+3) * S.card := hrole
    _ ≤ (k+3)^(k+3) * ((Fintype.card V)^2 * (T uv).card) := Nat.mul_le_mul_left _ hhub
    _ ≤ (k+3)^(k+3) * ((Fintype.card V)^2 * ((1 + M + (k-1)*M^2) * P.card)) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      exact hcard.trans (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by unfold extractLoss; ac_rfl
  refine ⟨C, fun _ hp => hTΩ (hPS hp), ?_, hbudget⟩
  by_contra! he
  change P = ∅ at he
  exact hne.card_pos.not_ge (by simpa only [he, card_empty, mul_zero] using hbudget)

/-- Division-free corridor extraction, omitting the subset certificate. -/
theorem extractCore [Fintype V] (G : SimpleGraph V) (hk : 1 ≤ k)
    (Ω : Finset (Seq V (k+2))) (hne : Ω.Nonempty)
    (hw : ∀ p ∈ Ω, IsWalk G p) (hi : ∀ p ∈ Ω, Injective p) (hs : SliceBound Ω k M) :
    ∃ c : Core G k, c.P.Nonempty ∧
      Ω.card ≤ extractLoss k M * (Fintype.card V)^2 * c.P.card := by
  obtain ⟨c, _, hn, hb⟩ := extractCore_subset G hk Ω hne hw hi hs
  exact ⟨c, hn, hb⟩

end Erdos571.Corridor
