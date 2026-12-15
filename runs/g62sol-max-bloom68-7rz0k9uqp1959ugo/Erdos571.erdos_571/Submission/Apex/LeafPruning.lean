import Submission.Apex.Shrub
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Root-preserving leaf pruning of regular shrubs

`Pruning h s i` indexes the finitely many root-preserving choices of `s`
children at every node of a full `h`-ary tree of depth `i`. An incomplete
branch must not be replaced by a path of smaller depth.
-/

namespace Apex

open Finset Function SimpleGraph
open scoped BigOperators Classical

set_option autoImplicit false

variable {V : Type*} {G : SimpleGraph V}

/-- Double counting incidences of a relation on two finite sets. -/
theorem sum_card_filter_comm {U T : Type*} (X : Finset U) (Y : Finset T)
    (R : U → T → Prop) :
    (∑ x ∈ X, (Y.filter (R x)).card) = ∑ y ∈ Y, (X.filter (fun x ↦ R x y)).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Labelled pruning choices, with injective child selections at every node. -/
def Pruning (h s : ℕ) : ℕ → Type
  | 0 => PUnit
  | i+1 => (Fin s ↪ Fin h) × (Fin s → Pruning h s i)

noncomputable instance pruningFintype (h s : ℕ) : (i : ℕ) → Fintype (Pruning h s i)
  | 0 => inferInstanceAs (Fintype PUnit)
  | i+1 => by
    letI := pruningFintype h s i
    exact inferInstanceAs (Fintype ((Fin s ↪ Fin h) × (Fin s → Pruning h s i)))

namespace Pruning

variable {h s : ℕ}

/-- The map on sites corresponding to the selected branches. -/
def site : {i : ℕ} → Pruning h s i → Site s i → Site h i
  | 0, _, _ => Site.root h 0
  | i+1, c, z =>
    let c : (Fin s ↪ Fin h) × (Fin s → Pruning h s i) := c
    match (z : Option (Fin s × Site s i)) with
    | none => Site.root h (i+1)
    | some (a,u) => Site.child (c.1 a) (site (c.2 a) u)

@[simp] theorem site_root {i : ℕ} (c : Pruning h s i) :
    c.site (Site.root s i) = Site.root h i := by cases i <;> rfl

@[simp] theorem site_child {i : ℕ} (e : Fin s ↪ Fin h) (c : Fin s → Pruning h s i)
    (a : Fin s) (u : Site s i) : site (h := h) (s := s) (i := i+1) (e,c) (Site.child a u) =
      Site.child (e a) ((c a).site u) := rfl

/-- The map on threads obtained by following the chosen branch at each level. -/
def thread : {i : ℕ} → Pruning h s i → Thread s i → Thread h i
  | 0, _, _ => PUnit.unit
  | i+1, c, t =>
    let c : (Fin s ↪ Fin h) × (Fin s → Pruning h s i) := c
    let t : Fin s × Thread s i := t
    (c.1 t.1, thread (c.2 t.1) t.2)

@[simp] theorem site_leaf {i : ℕ} (c : Pruning h s i) (t : Thread s i) :
    c.site (Site.leaf s i t) = Site.leaf h i (c.thread t) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rcases c with ⟨e,c⟩
    rcases t with ⟨a,t⟩
    change Site.child (e a) ((c a).site (Site.leaf s i t)) =
      Site.child (e a) (Site.leaf h i ((c a).thread t))
    rw [ih]

theorem site_injective {i : ℕ} (c : Pruning h s i) : Injective c.site := by
  induction i with
  | zero =>
    intro a b _
    exact @Subsingleton.elim PUnit _ a b
  | succ i ih =>
    rcases c with ⟨e,c⟩
    intro u v q
    change Option (Fin s × Site s i) at u v
    rcases u with _ | ⟨a,u⟩ <;> rcases v with _ | ⟨b,v⟩
    · rfl
    · cases q
    · cases q
    · change some (e a, (c a).site u) = some (e b, (c b).site v) at q
      have ab := e.injective (congrArg Prod.fst (Option.some.inj q))
      subst b
      have uv := ih (c a) (congrArg Prod.snd (Option.some.inj q))
      subst v
      rfl

theorem edges_map {i : ℕ} (c : Pruning h s i) {f : Site h i → V}
    (hf : ShrubEdges G h i f) : ShrubEdges G s i (f ∘ c.site) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    rcases c with ⟨e,c⟩
    intro a
    obtain ⟨h₁, h₂⟩ := hf (e a)
    refine ⟨?_, ?_⟩
    · simp only [Function.comp_apply]
      rw [site_root (i := i+1) (h := h) (s := s) (e,c), site_child, site_root]
      exact h₁
    · exact ih (c a) h₂

/-- Number of marked threads. -/
noncomputable def marks {i : ℕ} (P : Thread h i → Prop) : ℕ :=
  (univ.filter P).card

theorem marks_le {i : ℕ} (P : Thread h i → Prop) : marks P ≤ h ^ i := by
  simpa only [marks, Thread.card] using card_le_univ (univ.filter P)

/-- Upper bound on the number of marked leaves in the absence of a pruning. -/
def markCap (h s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (s-1) * h^i + h * markCap h s i

theorem markCap_eq (h s i : ℕ) : markCap h s i = i * (s-1) * h^(i-1) := by
  induction i with
  | zero => simp [markCap]
  | succ i ih =>
    cases i with
    | zero => simp [markCap]
    | succ i =>
      rw [markCap, ih, Nat.succ_sub_one, Nat.succ_sub_one, pow_succ]
      ring

private theorem marks_le_sum_branch {i : ℕ} (P : Thread h (i+1) → Prop) :
    marks P ≤ ∑ a : Fin h, marks (fun t : Thread h i ↦ P (a,t)) := by
  let S (a : Fin h) := univ.filter (fun t : Thread h i ↦ P (a,t))
  let Q (a : Fin h) := (S a).image (fun t : Thread h i ↦ ((a,t) : Thread h (i+1)))
  have hin : univ.filter P ⊆ univ.biUnion Q := by
    rintro ⟨a,t⟩ ht
    exact mem_biUnion.mpr ⟨a, mem_univ _, mem_image.mpr
      ⟨t, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, rfl⟩⟩
  calc
    _ ≤ (univ.biUnion Q).card := card_le_card hin
    _ ≤ ∑ a : Fin h, (Q a).card := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun a _ ↦ card_image_le)

/-- A marked leaf set above `markCap` contains a full marked pruning at the
same root and the same depth. -/
theorem exists_of_many_marked (i : ℕ) (P : Thread h i → Prop)
    (hP : markCap h s i < marks P) : ∃ c : Pruning h s i, ∀ t, P (c.thread t) := by
  induction i with
  | zero =>
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (univ.filter P).card from hP)
    change PUnit at t
    cases t
    exact ⟨PUnit.unit, fun _ ↦ (mem_filter.mp ht).2⟩
  | succ i ih =>
    let M (a : Fin h) := marks (fun t : Thread h i ↦ P (a,t))
    let high (a : Fin h) := markCap h s i < M a
    let S := univ.filter high
    by_cases hs : s ≤ S.card
    · let e' : Fin s ↪ ↥S := (Fin.castLEEmb hs).trans S.equivFin.symm.toEmbedding
      let e : Fin s ↪ Fin h := e'.trans ⟨Subtype.val, Subtype.val_injective⟩
      have hex (a : Fin s) : ∃ c : Pruning h s i, ∀ t, P (e a,c.thread t) :=
        ih (fun t ↦ P (e a,t)) ((mem_filter.mp (e' a).property).2)
      choose c hc using hex
      exact ⟨(e,c), fun t ↦ hc t.1 t.2⟩
    · let NS := univ.filter (fun a ↦ ¬ high a)
      have hS : S.card ≤ s-1 := by omega
      have hNS : NS.card ≤ h := by simpa using card_le_univ NS
      have hhi : ∑ a ∈ S, M a ≤ (s-1) * h^i := calc
        _ ≤ ∑ _a ∈ S, h^i := sum_le_sum (fun a _ ↦ marks_le _)
        _ = S.card * h^i := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hS
      have hlo : ∑ a ∈ NS, M a ≤ h * markCap h s i := calc
        _ ≤ ∑ _a ∈ NS, markCap h s i := sum_le_sum (fun a ha ↦
          le_of_not_gt (mem_filter.mp ha).2)
        _ = NS.card * markCap h s i := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hNS
      have hm : marks P ≤ markCap h s (i+1) := calc
        _ ≤ ∑ a : Fin h, M a := marks_le_sum_branch P
        _ = (∑ a ∈ S, M a) + (∑ a ∈ NS, M a) :=
          (sum_filter_add_sum_filter_not univ high M).symm
        _ ≤ _ := Nat.add_le_add hhi hlo
      exact (not_lt_of_ge hm hP).elim

/-- Multiplicative form of the leaf-density criterion; no rounding. -/
theorem exists_of_dense {i D : ℕ} (hh : 0 < h) (hwide : D * i * (s-1) < h)
    (P : Thread h i → Prop) (hP : h^i ≤ D * marks P) :
    ∃ c : Pruning h s i, ∀ t, P (c.thread t) := by
  apply exists_of_many_marked i P
  by_contra! hb
  cases i with
  | zero => simp [markCap, le_antisymm hb (Nat.zero_le _)] at hP
  | succ i =>
    have ht : D * markCap h s (i+1) < h^(i+1) := by
      rw [markCap_eq, Nat.add_sub_cancel, pow_succ']
      calc
        _ = (D * (i+1) * (s-1)) * h^i := by ring
        _ < h * h^i := Nat.mul_lt_mul_of_pos_right hwide (Nat.pow_pos hh)
    exact (not_lt_of_ge (hP.trans (Nat.mul_le_mul_left _ hb))) ht

/-- If every leaf has many neighbours in a finite reservoir, one full pruning
has all its leaves adjacent to a common large subset of that reservoir. The
scaling factor depends on the two widths and depth, not on the reservoir. -/
theorem exists_common {U : Type*} {i D : ℕ} (hwide : (2*D) * i * (s-1) < h)
    (X : Finset U) (hX : X.Nonempty) (R : U → Thread h i → Prop)
    (hR : ∀ t, X.card ≤ D * (X.filter (fun x ↦ R x t)).card) :
    ∃ c : Pruning h s i, ∃ X' : Finset U, X' ⊆ X ∧
      X.card ≤ (2*D * Fintype.card (Pruning h s i)) * X'.card ∧
      ∀ x ∈ X', ∀ t, R x (c.thread t) := by
  let M (x : U) := marks (R x)
  let rich (x : U) := h^i ≤ (2*D) * M x
  let W := X.filter rich
  let N := X.filter (fun x ↦ ¬ rich x)
  have hh : 0 < h := Nat.zero_lt_of_lt hwide
  have hpow : 0 < h^i := Nat.pow_pos hh
  have hinc : X.card * h^i ≤ D * ∑ x ∈ X, M x := calc
    _ = ∑ _t : Thread h i, X.card := by simp [Nat.mul_comm]
    _ ≤ ∑ t : Thread h i, D * (X.filter (fun x ↦ R x t)).card := sum_le_sum fun t _ ↦ hR t
    _ = _ := by rw [← mul_sum, ← sum_card_filter_comm X univ R]; rfl
  have hupper : (2*D) * ∑ x ∈ X, M x ≤ (2*D * W.card) * h^i + X.card * h^i := calc
    _ = (∑ x ∈ W, (2*D) * M x) + (∑ x ∈ N, (2*D) * M x) := by
      rw [mul_sum]
      exact (sum_filter_add_sum_filter_not X rich _).symm
    _ ≤ (∑ _x ∈ W, (2*D)*h^i) + (∑ _x ∈ N, h^i) :=
      Nat.add_le_add
        (sum_le_sum fun x _ ↦ Nat.mul_le_mul_left _ (marks_le (R x)))
        (sum_le_sum fun x hx ↦ le_of_not_ge (mem_filter.mp hx).2)
    _ = (2*D * W.card) * h^i + N.card * h^i := by simp; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))) _
  have hsize : X.card ≤ 2*D * W.card := by
    apply Nat.le_of_mul_le_mul_right _ hpow
    have hinc2 : 2 * (X.card * h^i) ≤ (2*D * W.card) * h^i + X.card * h^i := calc
      _ ≤ 2 * (D * ∑ x ∈ X, M x) := Nat.mul_le_mul_left 2 hinc
      _ = (2*D) * ∑ x ∈ X, M x := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := hupper
    rw [show 2 * (X.card * h^i) = X.card * h^i + X.card * h^i by ring] at hinc2
    omega
  have hW : W.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have h0 : W.card = 0 := Nat.eq_zero_of_le_zero hz
    rw [h0, Nat.mul_zero] at hsize
    exact (not_le_of_gt (card_pos.mpr hX)) hsize
  have hchoose (x : ↥W) : ∃ c : Pruning h s i, ∀ t, R x (c.thread t) :=
    exists_of_dense hh hwide (R x) (mem_filter.mp x.property).2
  choose c hc using hchoose
  let B (p : Pruning h s i) := (univ : Finset ↥W).filter (fun x ↦ c x = p)
  obtain ⟨x₀, hx₀⟩ := hW
  obtain ⟨p, _, hp⟩ := exists_max_image (univ : Finset (Pruning h s i)) (fun p ↦ (B p).card)
    ⟨c ⟨x₀,hx₀⟩, mem_univ _⟩
  have hB : W.card ≤ Fintype.card (Pruning h s i) * (B p).card := calc
    _ = ∑ z : Pruning h s i, (B z).card := by
      rw [← card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ)
        (fun x _ ↦ mem_univ (c x))]
      simp
    _ ≤ ∑ _z : Pruning h s i, (B p).card := sum_le_sum hp
    _ = _ := by simp
  let X' := (B p).map ⟨Subtype.val, Subtype.val_injective⟩
  have hX' : X'.card = (B p).card := by simp [X']
  refine ⟨p, X', ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp u.property).1
  · rw [hX', Nat.mul_assoc]
    exact hsize.trans (Nat.mul_le_mul_left _ hB)
  · intro x hx t
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    have eq : c u = p := (mem_filter.mp hu).2
    change R u (p.thread t)
    simpa only [eq] using hc u t


end Pruning

namespace Shrub

variable {h s i : ℕ}

/-- Restrict the original host placement to a chosen full pruning. -/
def prune (T : Shrub G h i) (c : Pruning h s i) : Shrub G s i where
  label := (⟨c.site, c.site_injective⟩ : Site s i ↪ Site h i).trans T.label
  edges := c.edges_map T.edges

@[simp] theorem prune_top (T : Shrub G h i) (c : Pruning h s i) :
    (T.prune c).top = T.top := congrArg T.label c.site_root

@[simp] theorem prune_leaf (T : Shrub G h i) (c : Pruning h s i) (t : Thread s i) :
    (T.prune c).leaf t = T.leaf (c.thread t) := congrArg T.label (c.site_leaf t)

theorem prune_used_subset (T : Shrub G h i) (c : Pruning h s i) :
    (T.prune c).used ⊆ T.used := by
  intro v hv
  obtain ⟨z,hz⟩ := mem_used.mp hv
  exact mem_used.mpr ⟨c.site z, hz⟩

/-- Host-vertex version of `Pruning.exists_common`. -/
theorem exists_prune_common {D : ℕ} (hwide : (2*D) * i * (s-1) < h)
    (T : Shrub G h i) (X : Finset V) (hX : X.Nonempty) (R : V → V → Prop)
    (hR : ∀ t, X.card ≤ D * (X.filter (fun x ↦ R x (T.leaf t))).card) :
    ∃ S : Shrub G s i, ∃ X' : Finset V, S.top = T.top ∧ S.used ⊆ T.used ∧ X' ⊆ X ∧
      X.card ≤ (2*D * Fintype.card (Pruning h s i)) * X'.card ∧
      ∀ x ∈ X', ∀ t, R x (S.leaf t) := by
  obtain ⟨c,X',hsub,hcap,hcommon⟩ :=
    Pruning.exists_common hwide X hX (fun x t ↦ R x (T.leaf t)) hR
  refine ⟨T.prune c, X', T.prune_top c, T.prune_used_subset c, hsub, hcap, ?_⟩
  intro x hx t
  simpa only [prune_leaf] using hcommon x hx t


end Shrub

end Apex
