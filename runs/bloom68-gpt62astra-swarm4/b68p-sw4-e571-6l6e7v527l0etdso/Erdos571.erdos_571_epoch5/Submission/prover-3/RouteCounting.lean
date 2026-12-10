import Submission.Routes

/-! # Counting simple routes by extending their endpoints -/

namespace Erdos571.Routes

open Finset Function

open scoped Classical in
/-- All valid routes of length `l` in `G`. -/
noncomputable def valids {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ) :
    Finset (Route V l) := univ.filter (Valid G)

@[simp] theorem mem_valids {V : Type*} [Fintype V] {G : SimpleGraph V} {l : ℕ}
    {p : Route V l} : p ∈ valids G l ↔ Valid G p := by
  simp [valids]

private lemma valid_init {V : Type*} {G : SimpleGraph V} {j : ℕ} {p : Route V (j + 1)}
    (hp : Valid G p) : Valid G (Fin.init p : Route V j) :=
  ⟨hp.1.comp (Fin.castSucc_injective _), fun i ↦ hp.2 i.castSucc⟩

private lemma valid_snoc {V : Type*} {G : SimpleGraph V} {j : ℕ} {p : Route V j} {x : V}
    (hp : Valid G p) (ha : G.Adj (last p) x) (hx : x ∉ Set.range p) :
    Valid G (Fin.snoc p x : Route V (j + 1)) := by
  refine ⟨Fin.snoc_injective_of_injective hp.1 hx, ?_⟩
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last] using ha
  | cast i => simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using hp.2 i

open scoped Classical in
/-- Each shorter route can be extended by any neighbor of its last vertex other than the
vertices already visited. -/
private lemma valids_lower_step {V : Type*} [Fintype V] (G : SimpleGraph V) (d j : ℕ)
    (hmin : ∀ x, d ≤ G.degree x) :
    (d - (j + 1)) * (valids G j).card ≤ (valids G (j + 1)).card := by
  apply mul_card_image_le_card_of_maps_to (f := fun t : Route V (j + 1) ↦ (Fin.init t : Route V j))
  · exact fun p hp ↦ mem_valids.mpr (valid_init (mem_valids.mp hp))
  · intro p hp
    let visited : Finset V := univ.image p
    let choices := G.neighborFinset (last p) \ visited
    have hc : d - (j + 1) ≤ choices.card := by
      have hv : visited.card ≤ j + 1 := by simpa [visited] using (card_image_le (f := p) (s := univ))
      have hcut := card_le_card_sdiff_add_card (s := G.neighborFinset (last p)) (t := visited)
      have hdeg : d ≤ (G.neighborFinset (last p)).card := hmin _
      dsimp only [choices]
      omega
    refine hc.trans (card_le_card_of_injOn (fun x : V ↦ (Fin.snoc p x : Route V (j + 1))) ?_ ?_)
    · intro x hx
      obtain ⟨hxa, hxf⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨mem_valids.mpr (valid_snoc (mem_valids.mp hp)
        ((G.mem_neighborFinset _ _).mp hxa) ?_), Fin.init_snoc ..⟩
      rintro ⟨i, rfl⟩
      exact hxf (mem_image_of_mem _ (mem_univ i))
    · exact (Fin.snoc_right_injective (α := fun _ ↦ V) p).injOn

open scoped Classical in
/-- A minimum degree of `d` gives at least `card V * (d - L) ^ L` ordered simple routes. -/
theorem valids_lower {V : Type*} [Fintype V] (G : SimpleGraph V) (d L : ℕ)
    (hmin : ∀ x, d ≤ G.degree x) :
    Fintype.card V * (d - L) ^ L ≤ (valids G L).card := by
  suffices grow : ∀ j ≤ L, Fintype.card V * (d - L) ^ j ≤ (valids G j).card from grow L le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : valids G 0 = univ := by
      apply eq_univ_of_forall
      intro p
      exact mem_valids.mpr ⟨fun i k _ ↦ Subsingleton.elim (α := Fin 1) i k, fun i ↦ i.elim0⟩
    simp [h0, Route]
  | succ j ih =>
    intro hj
    calc
      _ = (d - L) * (Fintype.card V * (d - L) ^ j) := by rw [pow_succ]; ac_rfl
      _ ≤ (d - (j + 1)) * (valids G j).card := Nat.mul_le_mul (by omega) (ih (by omega))
      _ ≤ _ := valids_lower_step G d j hmin

private lemma valid_tail {V : Type*} {G : SimpleGraph V} {j : ℕ} {p : Route V (j + 1)}
    (hp : Valid G p) : Valid G (Fin.tail p : Route V j) :=
  ⟨hp.1.comp (Fin.succ_injective _), fun i ↦ hp.2 i.succ⟩

open scoped Classical in
/-- When the initial tuple is fixed, its extensions inject into the neighbors of its last vertex. -/
private lemma init_fiber_le {V : Type*} [Fintype V] (G : SimpleGraph V) {j : ℕ}
    (P : Finset (Route V (j + 1))) (hP : P ⊆ valids G (j + 1)) (p : Route V j) :
    (P.filter fun t ↦ (Fin.init t : Route V j) = p).card ≤ G.degree (last p) := by
  change _ ≤ (G.neighborFinset (last p)).card
  apply card_le_card_of_injOn (last (j := j + 1))
  · intro t ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    rw [← he]
    exact (G.mem_neighborFinset _ _).mpr ((mem_valids.mp (hP ht)).2 (Fin.last j))
  · intro t₁ ht₁ t₂ ht₂ hend
    have hi : Fin.init t₁ = Fin.init t₂ := (mem_filter.mp ht₁).2.trans (mem_filter.mp ht₂).2.symm
    funext i
    cases i using Fin.lastCases with
    | last => exact hend
    | cast i => exact congrFun hi i

open scoped Classical in
/-- The analogous estimate at the other end, using symmetry of adjacency. -/
private lemma tail_fiber_le {V : Type*} [Fintype V] (G : SimpleGraph V) {j : ℕ}
    (P : Finset (Route V (j + 1))) (hP : P ⊆ valids G (j + 1)) (p : Route V j) :
    (P.filter fun t ↦ (Fin.tail t : Route V j) = p).card ≤ G.degree (first p) := by
  change _ ≤ (G.neighborFinset (first p)).card
  apply card_le_card_of_injOn (first (j := j + 1))
  · intro t ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    rw [← he]
    exact (G.mem_neighborFinset _ _).mpr (((mem_valids.mp (hP ht)).2 0).symm)
  · intro t₁ ht₁ t₂ ht₂ hstart
    have hi : Fin.tail t₁ = Fin.tail t₂ := (mem_filter.mp ht₁).2.trans (mem_filter.mp ht₂).2.symm
    funext i
    cases i using Fin.cases with
    | zero => exact hstart
    | succ i => exact congrFun hi i

private lemma seg_tail {V : Type*} {j : ℕ} (p : Route V (j + 1)) (o l : ℕ) (h : o + l ≤ j) :
    seg (Fin.tail p : Route V j) o l h = seg p (o + 1) l (by omega) := by
  funext i
  apply congrArg p
  apply Fin.ext
  change o + i.val + 1 = o + 1 + i.val
  omega

open scoped Classical in
/-- Fixing a segment leaves at most `D` choices for each edge outside the segment. -/
theorem extensions_le {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hmax : ∀ x, G.degree x ≤ D) {L o l : ℕ} (h : o + l ≤ L) (q : Route V l) :
    ((valids G L).filter fun p ↦ seg p o l h = q).card ≤ D ^ (L - l) := by
  induction L using Nat.strong_induction_on generalizing o with
  | h L ih =>
    by_cases hfull : L = l
    · subst L
      obtain rfl : o = 0 := by omega
      rw [Nat.sub_self, pow_zero]
      refine (card_le_card (t := {q}) ?_).trans_eq (card_singleton q)
      intro p hp
      apply mem_singleton.mpr
      have he : seg p 0 l h = q := (mem_filter.mp hp).2
      funext i
      simpa only [seg_apply, Nat.zero_add] using congrFun he i
    cases L with
    | zero => omega
    | succ k =>
      let P := (valids G (k + 1)).filter fun p ↦ seg p o l h = q
      have hP : P ⊆ valids G (k + 1) := filter_subset _ _
      -- It suffices to peel one endpoint outside the prescribed segment, with at most
      -- `D` preimages for each shorter route.
      have step (o' : ℕ) (hb : o' + l ≤ k) (f : Route V (k + 1) → Route V k)
          (hf : ∀ t ∈ P, f t ∈ ((valids G k).filter fun p ↦ seg p o' l hb = q))
          (hc : ∀ p : Route V k, (P.filter fun t ↦ f t = p).card ≤ D) : P.card ≤ D ^ (k + 1 - l) := by
        calc
          P.card ≤ D * _ := card_le_mul_card_image_of_maps_to hf D (fun p _ ↦ hc p)
          _ ≤ D * D ^ (k - l) := Nat.mul_le_mul_left D (ih k (by omega) hb)
          _ = D ^ (k + 1 - l) := by rw [show k + 1 - l = k - l + 1 by omega, pow_succ']
      cases o with
      | zero =>
        apply step 0 (by omega) (fun t ↦ Fin.init t)
        · intro t ht
          obtain ⟨ht, he⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨mem_valids.mpr (valid_init (mem_valids.mp ht)), he⟩
        · exact fun p ↦ (init_fiber_le G P hP p).trans (hmax _)
      | succ o =>
        apply step o (by omega) (fun t ↦ Fin.tail t)
        · intro t ht
          obtain ⟨ht, he⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨mem_valids.mpr (valid_tail (mem_valids.mp ht)),
            (seg_tail t o l (by omega)).trans he⟩
        · exact fun p ↦ (tail_fiber_le G P hP p).trans (hmax _)

open scoped Classical in
/-- A fixed start is the special case of a fixed zero-edge initial segment. -/
theorem fixed_start_le {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hmax : ∀ x, G.degree x ≤ D) (L : ℕ) (x : V) :
    ((valids G L).filter fun p ↦ first p = x).card ≤ D ^ L := by
  let q : Route V 0 := fun _ ↦ x
  have hq (p : Route V L) : seg p 0 0 (by omega) = q ↔ first p = x := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; rw [Subsingleton.elim (α := Fin 1) i 0]; exact h
  simpa only [hq, Nat.sub_zero] using extensions_le G D hmax (L := L) (o := 0) (by omega) q

end Erdos571.Routes
