import Submission.PathCountingAvoidance

/-! Exact finite averaging for colour separation and path-weighted sampling. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset
attribute [local instance] Classical.propDecidable

/-- Counting the extensions of a prescribed colouring on a set of vertices. -/
theorem card_color_constraints {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (S : Finset V) (g : V → C) :
    ((univ : Finset (V → C)).filter (fun f => ∀ v ∈ S, f v = g v)).card =
      Fintype.card C ^ (Fintype.card V - S.card) := by
  let T : V → Finset C := fun v => if v ∈ S then {g v} else univ
  have heq : ((univ : Finset (V → C)).filter (fun f => ∀ v ∈ S, f v = g v)) =
      Fintype.piFinset T := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf v
      by_cases hv : v ∈ S <;> simp [T, hv, hf]
    · intro hf v hv
      simpa [T, hv] using hf v
  rw [heq, Fintype.card_piFinset]
  simp only [T, apply_ite Finset.card, card_singleton, card_univ]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hh : (univ.filter (fun v => v ∉ S) : Finset V) = univ \ S := by ext v; simp
  rw [hh, Finset.card_sdiff_of_subset (subset_univ _), card_univ]

/-- A finite averaging principle with an integer reciprocal probability.
Every label has at least `1/q` of all choices available, so some choice keeps
at least `1/q` of the labels. -/
theorem finite_averaging {A C : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (T : Finset C) (r : C → A → Prop) [∀ c a, Decidable (r c a)]
    (q : ℕ) (hT : T.Nonempty)
    (h : ∀ p ∈ P, T.card ≤ q * (T.filter (fun c => r c p)).card) :
    ∃ c ∈ T, P.card ≤ q * (P.filter (r c)).card := by
  have heq : (∑ c ∈ T, (P.filter (r c)).card) =
      ∑ p ∈ P, (T.filter (fun c => r c p)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hs : (∑ c ∈ T, P.card) ≤ ∑ c ∈ T, q * (P.filter (r c)).card := by
    calc
      (∑ c ∈ T, P.card) = ∑ _p ∈ P, T.card := by simp [mul_comm]
      _ ≤ ∑ p ∈ P, q * (T.filter (fun c => r c p)).card := Finset.sum_le_sum h
      _ = ∑ c ∈ T, q * (P.filter (r c)).card := by simp only [← Finset.mul_sum, heq]
  exact Finset.exists_le_of_sum_le hT hs

/-- Colour separation for any family of prescribed assignments on at most
`t` vertices.  It loses only a factor `|C|^t`, independently of the host size. -/
theorem exists_color_separation {V C A : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Nonempty C] [DecidableEq A]
    (P : Finset A) (S : A → Finset V) (g : A → V → C) (t : ℕ)
    (hS : ∀ p ∈ P, (S p).card ≤ t) :
    ∃ f : V → C,
      P.card ≤ Fintype.card C ^ t *
        (P.filter (fun p => ∀ v ∈ S p, f v = g p v)).card := by
  have hC : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr inferInstance
  obtain ⟨f, _, hf⟩ := finite_averaging P (univ : Finset (V → C))
    (fun f p => ∀ v ∈ S p, f v = g p v) (Fintype.card C ^ t) (by simp) (by
      intro p hp
      rw [card_univ, Fintype.card_fun, card_color_constraints]
      have hcard : (S p).card ≤ Fintype.card V := Finset.card_le_univ _
      calc
        Fintype.card C ^ Fintype.card V =
            Fintype.card C ^ (S p).card * Fintype.card C ^ (Fintype.card V - (S p).card) := by
          rw [← pow_add, Nat.add_sub_of_le hcard]
        _ ≤ Fintype.card C ^ t * Fintype.card C ^ (Fintype.card V - (S p).card) := by
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC (hS p hp)))
  exact ⟨f, hf⟩

/-- A colour pattern on an injectively labelled set of roles survives with the
expected reciprocal factor.  No probability space is needed. -/
theorem exists_color_roles {V C A : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Nonempty C] [DecidableEq A]
    (P : Finset A) (t : ℕ) (e : A → (Fin t ↪ V)) (pattern : Fin t → C) :
    ∃ f : V → C, P.card ≤ Fintype.card C ^ t *
      (P.filter (fun p => ∀ i, f (e p i) = pattern i)).card := by
  classical
  let S : A → Finset V := fun p => univ.image (e p)
  let g : A → V → C := fun p v =>
    if h : ∃ i, e p i = v then pattern h.choose else Classical.choice inferInstance
  have hg (p : A) (i : Fin t) : g p (e p i) = pattern i := by
    have hi : ∃ i', e p i' = e p i := ⟨i, rfl⟩
    simp only [g, dif_pos hi]
    congr 1
    exact (e p).injective hi.choose_spec
  obtain ⟨f, hf⟩ := exists_color_separation P S g t (by
    intro p _
    exact (Finset.card_image_le).trans_eq (Finset.card_fin t))
  refine ⟨f, hf.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hc⟩
  apply mem_filter.mpr
  refine ⟨hp, fun i => ?_⟩
  exact (hc (e p i) (mem_image_of_mem _ (mem_univ _))).trans (hg p i)

/-- Weighted common-neighbour selection. Every path label is kept according
to its final vertex, not according to whether its first vertex is selected.
This is a finite iterative version of the weighted sampling in §2.3. -/
theorem weighted_common_neighbors {V A : Type*} [DecidableEq V] [DecidableEq A]
    (X : Finset V) (P : Finset A) (R : V → A → Prop) [∀ v a, Decidable (R v a)]
    (q r : ℕ) (hP : P.Nonempty)
    (hdensity : ∀ p ∈ P, X.card ≤ q * (X.filter (fun v => R v p)).card)
    (hdegree : ∀ p ∈ P, 2 * r ≤ (X.filter (fun v => R v p)).card) :
    ∃ W ⊆ X, W.card = r ∧
      P.card ≤ (2 * q) ^ r * (P.filter (fun p => ∀ v ∈ W, R v p)).card := by
  have hstep (s : ℕ) (hs : s ≤ r) :
      ∃ W ⊆ X, W.card = s ∧
        P.card ≤ (2 * q) ^ s * (P.filter (fun p => ∀ v ∈ W, R v p)).card := by
    induction s with
    | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
    | succ s ih =>
      obtain ⟨W, hWX, hW, hmass⟩ := ih (by omega)
      let P' := P.filter (fun p => ∀ v ∈ W, R v p)
      have hP' : P'.Nonempty := by
        apply Finset.card_pos.mp
        have hpos := Finset.card_pos.mpr hP
        by_contra hh
        have hc : P'.card = 0 := by omega
        rw [show (P.filter (fun p => ∀ v ∈ W, R v p)).card = 0 from hc] at hmass
        simp only [mul_zero] at hmass
        omega
      have hXW : (X \ W).Nonempty := by
        obtain ⟨p, hp⟩ := hP
        have hc := (hdegree p hp).trans (Finset.card_filter_le _ _)
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff_of_subset hWX, hW]
        omega
      have havg : ∀ p ∈ P', (X \ W).card ≤
          (2 * q) * ((X \ W).filter (fun v => R v p)).card := by
        intro p hp
        have hp₀ := (mem_filter.mp hp).1
        have hcard := hdensity p hp₀
        have hdeg := hdegree p hp₀
        have hremove : (X.filter (fun v => R v p)).card ≤
            ((X \ W).filter (fun v => R v p)).card + W.card := by
          have hsub : X.filter (fun v => R v p) ⊆
              ((X \ W).filter (fun v => R v p)) ∪ W := by
            intro v hv
            by_cases hvW : v ∈ W
            · exact mem_union_right _ hvW
            · exact mem_union_left _ (mem_filter.mpr
                ⟨mem_sdiff.mpr ⟨(mem_filter.mp hv).1, hvW⟩, (mem_filter.mp hv).2⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
        have hhalf : (X.filter (fun v => R v p)).card ≤
            2 * ((X \ W).filter (fun v => R v p)).card := by omega
        calc
          (X \ W).card ≤ X.card := card_le_card sdiff_subset
          _ ≤ q * (X.filter (fun v => R v p)).card := hcard
          _ ≤ q * (2 * ((X \ W).filter (fun v => R v p)).card) :=
            Nat.mul_le_mul_left q hhalf
          _ = (2 * q) * ((X \ W).filter (fun v => R v p)).card := by ring
      obtain ⟨v, hv, hretain⟩ := finite_averaging P' (X \ W) R (2 * q) hXW havg
      have hvW : v ∉ W := (mem_sdiff.mp hv).2
      refine ⟨insert v W, insert_subset_iff.mpr ⟨(mem_sdiff.mp hv).1, hWX⟩,
        by simp [hvW, hW], ?_⟩
      have heq : P'.filter (R v) = P.filter (fun p => ∀ w ∈ insert v W, R w p) := by
        ext p
        simp [P', filter_filter, and_assoc, and_left_comm, and_comm]
      calc
        P.card ≤ (2 * q) ^ s * P'.card := hmass
        _ ≤ (2 * q) ^ s * ((2 * q) * (P'.filter (R v)).card) :=
          Nat.mul_le_mul_left _ hretain
        _ = (2 * q) ^ (s + 1) * (P.filter (fun p => ∀ w ∈ insert v W, R w p)).card := by
          rw [heq, pow_succ]; ring
  exact hstep r le_rfl

end Turan.PathCounting
