import Submission.ColorPartition19
import Submission.AuxiliaryPathLift21

/-! # Light anchored-path bounds from bounded local multiplicities -/

set_option maxHeartbeats 1000000

open Finset Function SimpleGraph
namespace Erdos571.LightPathBound27

variable {V A B : Type*}

/-- Remove the two outside anchors from a full path. -/
def middle {k : ℕ} (p : Fin (k + 4) → V) : Fin (k + 2) → V :=
  fun i => p ⟨i.val + 1, by omega⟩

/-- The internal vertices of the central replacement path. -/
def support [DecidableEq V] {k : ℕ} (p : Fin (k + 4) → V) : Finset V :=
  univ.image (fun i : Fin k => p ⟨i.val + 2, by omega⟩)

def key {k : ℕ} (p : Fin (k + 4) → V) : V × V :=
  (p ⟨1, by omega⟩, p ⟨k + 2, by omega⟩)

@[simp] theorem middle_zero {k : ℕ} (p : Fin (k + 4) → V) :
    middle p 0 = p ⟨1, by omega⟩ := rfl

@[simp] theorem middle_last {k : ℕ} (p : Fin (k + 4) → V) :
    middle p (Fin.last (k + 1)) = p ⟨k + 2, by omega⟩ := rfl

@[simp] theorem middle_internal {k : ℕ} (p : Fin (k + 4) → V) (i : Fin k) :
    middle p (AnchoredPaths.internalPosition i) = p ⟨i.val + 2, by omega⟩ := rfl

theorem middle_injective {k : ℕ} {p : Fin (k + 4) → V} (h : Injective p) :
    Injective (middle p) := by
  intro i j hij
  have h := congrArg Fin.val (h hij)
  apply Fin.ext
  dsimp [middle] at h
  omega

theorem support_card_le [DecidableEq V] {k : ℕ} (p : Fin (k + 4) → V) :
    (support p).card ≤ k := by
  simpa [support] using (Finset.card_image_le (s := (univ : Finset (Fin k)))
    (f := fun i : Fin k => p ⟨i.val + 2, by omega⟩))

theorem subtype_filter_card_le {I : Type*} [DecidableEq I]
    {P Q : Finset I} (hQP : Q ⊆ P) (r : I → Prop) [DecidablePred r] :
    ((univ : Finset Q).filter (fun q => r q.val)).card ≤ (P.filter r).card := by
  classical
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro q hq
    exact mem_filter.mpr ⟨hQP q.property, (mem_filter.mp hq).2⟩
  · exact Subtype.val_injective.injOn

/-- Generic fixed-anchor light-path estimate. The only analytic inputs are
bounds on internal-vertex and endpoint-pair fibers. The number `k` counts
internal vertices in the edge replacement, so full paths have length `k+3`. -/
theorem card_le_fixed_anchors
    [Fintype V] [DecidableEq V] [Nontrivial (A ⊕ B)]
    (F : SimpleGraph (A ⊕ B)) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D k M C : ℕ) (hdegree : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 4) → V)) (x y : V)
    (hinj : ∀ p ∈ P, Injective p)
    (hstep : ∀ p ∈ P, ∀ i : Fin (k + 3), G.Adj (p i.castSucc) (p i.succ))
    (hfirst : ∀ p ∈ P, p 0 = x)
    (hlast : ∀ p ∈ P, p (Fin.last (k + 3)) = y)
    (hvertex : ∀ v, (P.filter (fun p => v ∈ support p)).card ≤ M)
    (hedge : ∀ e : V × V, (P.filter (fun p => key p = e)).card ≤ C)
    (hfree : (AnchoredPaths.graph F k).Free G) :
    ∃ m ≤ 2 * D, P.card ≤ 3 ^ (k + 2) * (k * M + C) * extremalNumber m F := by
  classical
  by_cases hP : P.Nonempty
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [Finset.not_nonempty_iff_eq_empty.mp hP, card_empty, Nat.zero_le]
  have hxy : x ≠ y := by
    obtain ⟨p, hp⟩ := hP
    intro hxy
    have := congrArg Fin.val (hinj p hp ((hfirst p hp).trans (hxy.trans (hlast p hp).symm)))
    simp at this
  obtain ⟨c, Q, hQP, hsize, hcolor⟩ :=
    Erdos571.exists_three_coloring_paths k P middle (fun p hp => middle_injective (hinj p hp))
  let pool : V → Prop := fun v =>
    ((G.Adj v x ∧ c v = 0) ∨ (G.Adj v y ∧ c v = 1)) ∧ v ≠ x ∧ v ≠ y
  let U := {v // pool v}
  let j : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let L : Set U := {u | c u.val = 0}
  let R : Set U := {u | c u.val = 1}
  have hboundU : Fintype.card U ≤ 2 * D := by
    have hcard : Fintype.card U ≤ (G.neighborFinset x ∪ G.neighborFinset y).card := by
      rw [← Fintype.card_coe (G.neighborFinset x ∪ G.neighborFinset y)]
      let g : U → ↥(G.neighborFinset x ∪ G.neighborFinset y) := fun u =>
        ⟨u.val, by
          rcases u.property.1 with hu | hu
          · exact mem_union.mpr (Or.inl ((G.mem_neighborFinset _ _).mpr hu.1.symm))
          · exact mem_union.mpr (Or.inr ((G.mem_neighborFinset _ _).mpr hu.1.symm))⟩
      apply Fintype.card_le_of_injective g
      intro u v huv
      apply Subtype.ext
      exact congrArg (fun z : ↥(G.neighborFinset x ∪ G.neighborFinset y) => z.val) huv
    calc
      Fintype.card U ≤ (G.neighborFinset x ∪ G.neighborFinset y).card := hcard
      _ ≤ (G.neighborFinset x).card + (G.neighborFinset y).card := card_union_le _ _
      _ = G.degree x + G.degree y := by rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
      _ ≤ D + D := Nat.add_le_add (hdegree x) (hdegree y)
      _ = 2 * D := by omega
  have hpos (p : Fin (k + 4) → V) (hp : p ∈ P)
      (i : Fin (k + 4)) (hi0 : i ≠ 0) (hil : i ≠ Fin.last (k + 3)) :
      p i ≠ x ∧ p i ≠ y := by
    constructor
    · intro h
      exact hi0 (hinj p hp (h.trans (hfirst p hp).symm))
    · intro h
      exact hil (hinj p hp (h.trans (hlast p hp).symm))
  have hleftpool (p : Fin (k + 4) → V) (hp : p ∈ Q) : pool (p ⟨1, by omega⟩) := by
    refine ⟨Or.inl ⟨?_, (hcolor p hp).1⟩, ?_⟩
    · have hs := (hstep p (hQP hp) 0).symm
      have h0 : (Fin.succ (0 : Fin (k + 3))) = (⟨1, by omega⟩ : Fin (k + 4)) := by ext; simp
      simpa only [Fin.castSucc_zero, h0, hfirst p (hQP hp)] using hs
    · exact hpos p (hQP hp) _ (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk, Fin.val_zero] at this; omega) (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk, Fin.val_zero, Fin.val_last] at this; omega)
  have hrightpool (p : Fin (k + 4) → V) (hp : p ∈ Q) : pool (p ⟨k+2, by omega⟩) := by
    refine ⟨Or.inr ⟨?_, (hcolor p hp).2.1⟩, ?_⟩
    · have hs := hstep p (hQP hp) (Fin.last (k + 2))
      have h0 : (Fin.last (k + 2)).castSucc = (⟨k+2, by omega⟩ : Fin (k+4)) := rfl
      simpa only [h0, Fin.succ_last, hlast p (hQP hp)] using hs
    · exact hpos p (hQP hp) _ (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk, Fin.val_zero, Fin.val_last] at this; omega)
        (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk, Fin.val_zero, Fin.val_last] at this; omega)
  let left : Q → U := fun p => ⟨p.val ⟨1, by omega⟩, hleftpool p.val p.property⟩
  let right : Q → U := fun p => ⟨p.val ⟨k+2, by omega⟩, hrightpool p.val p.property⟩
  have hmidcolor (p : Q) (i : Fin k) : c (middle p.val (AnchoredPaths.internalPosition i)) = 2 := by
    apply (hcolor p.val p.property).2.2
    · intro h
      have := congrArg Fin.val h
      dsimp [AnchoredPaths.internalPosition] at this
      omega
    · intro h
      have := congrArg Fin.val h
      dsimp [AnchoredPaths.internalPosition] at this
      omega
  let q : AuxiliaryPathLift21.SupportedFamily Q G k j L R x y :=
    { family := univ
      left := left
      right := right
      support := fun p => support p.val
      path := fun p => middle p.val
      roles := fun p _ => ⟨(hcolor p.val p.property).1, (hcolor p.val p.property).2.1⟩
      start := fun _ _ => rfl
      finish := fun _ _ => rfl
      step := by
        intro p hp i
        exact hstep p.val (hQP p.property) ⟨i.val + 1, by omega⟩
      internal_injective := by
        intro p hp i d hid
        have hid := congrArg Fin.val (hinj p.val (hQP p.property) hid)
        apply Fin.ext
        dsimp [middle, AnchoredPaths.internalPosition] at hid
        omega
      mem_support := by
        intro p hp i
        exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
      old_mid := by
        intro p hp u i hui
        have hc := congrArg c hui
        rw [hmidcolor p i] at hc
        change c u.val = 2 at hc
        rcases u.property.1 with hu | hu
        · have : (0 : ZMod 3) = 2 := hu.2.symm.trans hc
          exact (by decide : (0 : ZMod 3) ≠ 2) this
        · have : (1 : ZMod 3) = 2 := hu.2.symm.trans hc
          exact (by decide : (1 : ZMod 3) ≠ 2) this
      old_anchor := by
        intro u
        exact u.property.2
      mid_anchor := by
        intro p hp i
        exact hpos p.val (hQP p.property) ⟨i.val + 2, by omega⟩
          (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk, Fin.val_zero, Fin.val_last] at this; omega)
          (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk, Fin.val_zero, Fin.val_last] at this; omega) }
  have hLR : Disjoint L R := by
    rw [Set.disjoint_left]
    intro u hu hv
    have : (0 : ZMod 3) = 1 := hu.symm.trans hv
    norm_num at this
  have hx : ∀ u ∈ L, G.Adj (j u) x := by
    intro u hu
    rcases u.property.1 with hx | hy
    · exact hx.1
    · have : (0 : ZMod 3) = 1 := hu.symm.trans hy.2
      norm_num at this
  have hy : ∀ u ∈ R, G.Adj (j u) y := by
    intro u hu
    rcases u.property.1 with hx | hy
    · have : (0 : ZMod 3) = 1 := hx.2.symm.trans hu
      norm_num at this
    · exact hy.1
  have hrank : ∀ p ∈ q.family, (q.support p).card ≤ k := by
    intro p hp
    exact support_card_le p.val
  have hv : ∀ v, (q.family.filter (fun p => v ∈ q.support p)).card ≤ M := by
    intro v
    exact (subtype_filter_card_le hQP (fun p => v ∈ support p)).trans (hvertex v)
  have he : ∀ e : U × U, (q.family.filter (fun p => (q.left p, q.right p) = e)).card ≤ C := by
    intro e
    calc
      _ ≤ ((univ : Finset Q).filter (fun p => key p.val = (e.1.val, e.2.val))).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hp, he⟩ := mem_filter.mp hp
        refine mem_filter.mpr ⟨hp, ?_⟩
        exact congrArg (fun z : U × U => (z.1.val, z.2.val)) he
      _ ≤ (P.filter (fun p => key p = (e.1.val, e.2.val))).card :=
        subtype_filter_card_le hQP (fun p => key p = (e.1.val, e.2.val))
      _ ≤ C := hedge _
  have hq := q.card_le_of_free hF hA hB hLR hxy hx hy k M C hrank
    (by intro v; convert hv v using 1; congr 1; ext p; simp)
    (by intro e; convert he e using 1; congr 1; ext p; simp) hfree
  have hQ : Q.card ≤ (k * M + C) * extremalNumber (Fintype.card U) F := by
    simpa only [q, card_univ, Fintype.card_coe] using hq
  refine ⟨Fintype.card U, hboundU, ?_⟩
  exact hsize.trans ((Nat.mul_le_mul_left (3 ^ (k + 2)) hQ).trans_eq (Nat.mul_assoc _ _ _).symm)


/-- A real-valued version, convenient for applying an extremal power bound. -/
theorem card_le_fixed_anchors_real
    [Fintype V] [DecidableEq V] [Nontrivial (A ⊕ B)]
    (F : SimpleGraph (A ⊕ B)) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D k M C : ℕ) (hdegree : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 4) → V)) (x y : V)
    (hinj : ∀ p ∈ P, Injective p)
    (hstep : ∀ p ∈ P, ∀ i : Fin (k + 3), G.Adj (p i.castSucc) (p i.succ))
    (hfirst : ∀ p ∈ P, p 0 = x)
    (hlast : ∀ p ∈ P, p (Fin.last (k + 3)) = y)
    (hvertex : ∀ v, (P.filter (fun p => v ∈ support p)).card ≤ M)
    (hedge : ∀ e : V × V, (P.filter (fun p => key p = e)).card ≤ C)
    (hfree : (AnchoredPaths.graph F k).Free G)
    (E : ℝ) (hE : ∀ m ≤ 2 * D, (extremalNumber m F : ℝ) ≤ E) :
    (P.card : ℝ) ≤ (3 : ℝ) ^ (k + 2) * (k * M + C : ℕ) * E := by
  obtain ⟨m, hm, hc⟩ := card_le_fixed_anchors F hF hA hB G D k M C hdegree
    P x y hinj hstep hfirst hlast hvertex hedge hfree
  have hc' : (P.card : ℝ) ≤ (3 : ℝ) ^ (k + 2) * (k * M + C : ℕ) *
      (extremalNumber m F : ℝ) := by exact_mod_cast hc
  exact hc'.trans (mul_le_mul_of_nonneg_left (hE m hm) (by positivity))

/-- The outside anchor pair of a full sequence. -/
def anchors {k : ℕ} (p : Fin (k + 4) → V) : V × V :=
  (p 0, p (Fin.last (k + 3)))

/-- Sum the fixed-anchor estimate. Only local multiplicities conditional on the
outside pair are needed. -/
theorem card_le_all_anchors_real
    [Fintype V] [DecidableEq V] [Nontrivial (A ⊕ B)]
    (F : SimpleGraph (A ⊕ B)) (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D k M C : ℕ) (hdegree : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (k + 4) → V))
    (hinj : ∀ p ∈ P, Injective p)
    (hstep : ∀ p ∈ P, ∀ i : Fin (k + 3), G.Adj (p i.castSucc) (p i.succ))
    (hvertex : ∀ xy : V × V, ∀ v,
      (P.filter (fun p => anchors p = xy ∧ v ∈ support p)).card ≤ M)
    (hedge : ∀ xy e : V × V,
      (P.filter (fun p => anchors p = xy ∧ key p = e)).card ≤ C)
    (hfree : (AnchoredPaths.graph F k).Free G)
    (E : ℝ) (hE : ∀ m ≤ 2 * D, (extremalNumber m F : ℝ) ≤ E) :
    (P.card : ℝ) ≤ (Fintype.card V : ℝ)^2 *
      (3 : ℝ) ^ (k + 2) * (k * M + C : ℕ) * E := by
  classical
  have hfiber (xy : V × V) :
      ((P.filter (fun p => anchors p = xy)).card : ℝ) ≤
        (3 : ℝ) ^ (k + 2) * (k * M + C : ℕ) * E := by
    apply card_le_fixed_anchors_real F hF hA hB G D k M C hdegree
      (P.filter (fun p => anchors p = xy)) xy.1 xy.2
    · exact fun p hp => hinj p (mem_filter.mp hp).1
    · exact fun p hp => hstep p (mem_filter.mp hp).1
    · intro p hp
      exact congrArg Prod.fst (mem_filter.mp hp).2
    · intro p hp
      exact congrArg Prod.snd (mem_filter.mp hp).2
    · intro v
      simpa only [Finset.filter_filter] using hvertex xy v
    · intro e
      simpa only [Finset.filter_filter] using hedge xy e
    · exact hfree
    · exact hE
  have hsum : (∑ xy : V × V, (P.filter (fun p => anchors p = xy)).card) = P.card := by
    simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using
      (Finset.sum_fiberwise P anchors (fun _ => (1 : ℕ)))
  have hs := Finset.sum_le_sum (fun xy (_ : xy ∈ (univ : Finset (V × V))) => hfiber xy)
  rw [← Nat.cast_sum, hsum] at hs
  simpa only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
    pow_two, mul_assoc] using hs

end Erdos571.LightPathBound27
