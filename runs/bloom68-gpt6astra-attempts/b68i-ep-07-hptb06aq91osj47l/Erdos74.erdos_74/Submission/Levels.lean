import Submission.Basic

/-! Clipped terminal distances and defect-free level collars. -/

namespace E74

open SimpleGraph
universe u
variable {V : Type u}

namespace Levels

/-- Distance to `S`, clipped at `D + 1`. Including the default in the set of
candidates assigns `D + 1` also to vertices from which `S` is unreachable. -/
noncomputable def clippedLevel (Q : SimpleGraph V) (S : Finset V) (D : ℕ) (v : V) : ℕ :=
  sInf {n | n = D + 1 ∨ ∃ t ∈ S, ∃ w : Q.Walk v t, w.length = n}

lemma clippedLevel_le (Q : SimpleGraph V) (S : Finset V) (D : ℕ) (v : V) :
    clippedLevel Q S D v ≤ D + 1 :=
  Nat.sInf_le (Or.inl rfl)

lemma clippedLevel_le_length (Q : SimpleGraph V) (S : Finset V) (D : ℕ)
    {v t : V} (ht : t ∈ S) (w : Q.Walk v t) :
    clippedLevel Q S D v ≤ w.length :=
  Nat.sInf_le (Or.inr ⟨t, ht, w, rfl⟩)

lemma clippedLevel_zero (Q : SimpleGraph V) (S : Finset V) (D : ℕ)
    {t : V} (ht : t ∈ S) : clippedLevel Q S D t = 0 :=
  Nat.eq_zero_of_le_zero (clippedLevel_le_length Q S D ht .nil)

lemma clippedLevel_walk (Q : SimpleGraph V) (S : Finset V) (D : ℕ)
    {v : V} (hv : clippedLevel Q S D v ≤ D) :
    ∃ t ∈ S, ∃ w : Q.Walk v t, w.length = clippedLevel Q S D v := by
  have hs : clippedLevel Q S D v = D + 1 ∨
      ∃ t ∈ S, ∃ w : Q.Walk v t, w.length = clippedLevel Q S D v :=
    Nat.sInf_mem (s := {n | n = D + 1 ∨ ∃ t ∈ S, ∃ w : Q.Walk v t, w.length = n})
      ⟨D + 1, Or.inl rfl⟩
  rcases hs with hs | hs
  · omega
  · exact hs

lemma clippedLevel_lipschitz (Q : SimpleGraph V) (S : Finset V) (D : ℕ)
    {x y : V} (hxy : Q.Adj x y) :
    clippedLevel Q S D x ≤ clippedLevel Q S D y + 1 := by
  by_cases hy : clippedLevel Q S D y ≤ D
  · obtain ⟨t, ht, w, hw⟩ := clippedLevel_walk Q S D hy
    calc
      clippedLevel Q S D x ≤ (w.cons hxy).length :=
        clippedLevel_le_length Q S D ht _
      _ = clippedLevel Q S D y + 1 := by simp [hw]
  · have := clippedLevel_le Q S D x
    omega

lemma clippedLevel_support_le (Q : SimpleGraph V) (S : Finset V) (D : ℕ)
    {v t : V} (ht : t ∈ S) (w : Q.Walk v t) {z : V} (hz : z ∈ w.support) :
    clippedLevel Q S D z ≤ w.length := by
  classical
  exact (clippedLevel_le_length Q S D ht (w.dropUntil z hz)).trans
    (w.length_dropUntil_le_length hz)

end Levels

/-- The clipped good-edge distance to a set containing all defect endpoints is
1-Lipschitz on the original graph. Its `D`-prefix has a terminal cover by walks
of length at most `D`, with no increase in the number of terminals. -/
theorem exists_levels [Finite V] (G : SimpleGraph V) (p : V → Bool)
    (S : Finset V) (D : ℕ)
    (hS : ∀ ⦃x y⦄, G.Adj x y → p x = p y → x ∈ S) :
    ∃ lev : V → ℕ,
      (∀ ⦃x y⦄, G.Adj x y → lev x ≤ lev y + 1) ∧
      (∀ ⦃x y⦄, G.Adj x y → p x = p y → lev x = 0) ∧
      ∃ T : Finset {v : V // lev v ≤ D},
        T.card ≤ S.card ∧
        (∀ ⦃x y : {v : V // lev v ≤ D}⦄,
          (G.induce {v | lev v ≤ D}).Adj x y →
          (p ∘ Subtype.val) x = (p ∘ Subtype.val) y → x ∈ T) ∧
        (∀ v : {v : V // lev v ≤ D}, ∃ t : {v : V // lev v ≤ D}, t ∈ T ∧
          ∃ w : (goodGraph (G.induce {v | lev v ≤ D}) (p ∘ Subtype.val)).Walk v t,
            w.length ≤ D) := by
  classical
  let Q := goodGraph G p
  let lev := Levels.clippedLevel Q S D
  have hzero {v : V} (hv : v ∈ S) : lev v = 0 :=
    Levels.clippedLevel_zero Q S D hv
  refine ⟨lev, ?_, ?_, S.subtype (fun v => lev v ≤ D), ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases he : p x = p y
    · rw [hzero (hS hxy he)]
      exact Nat.zero_le _
    · exact Levels.clippedLevel_lipschitz Q S D ⟨hxy, he⟩
  · intro x y hxy he
    exact hzero (hS hxy he)
  · rw [Finset.card_subtype]
    exact Finset.card_filter_le _ _
  · intro x y hxy he
    exact Finset.mem_subtype.mpr (hS hxy he)
  · intro v
    obtain ⟨t, ht, w, hw⟩ := Levels.clippedLevel_walk Q S D v.property
    have hsupport : ∀ z ∈ w.support, z ∈ {v | lev v ≤ D} := by
      intro z hz
      exact (Levels.clippedLevel_support_le Q S D ht w hz).trans (hw ▸ v.property)
    let t' : {v : V // lev v ≤ D} := ⟨t, by rw [hzero ht]; exact Nat.zero_le _⟩
    refine ⟨t', Finset.mem_subtype.mpr ht, w.induce {v | lev v ≤ D} hsupport, ?_⟩
    have hlen : (w.induce {v | lev v ≤ D} hsupport).length = w.length := by
      have hslen := congrArg List.length (w.support_induce hsupport)
      simpa only [Walk.length_support, List.length_attachWith, Nat.add_right_cancel_iff] using hslen
    exact hlen.trans_le (hw ▸ v.property)

/-- Fewer than `b` ordered defects in a prefix leave one of its `2 * b`
blocks of width `M + 3` free of defect endpoints. -/
theorem exists_empty_collar [Finite V] (G : SimpleGraph V) (rho : V → Bool)
    (lev : V → ℕ) (b M : ℕ)
    (hcost : cost (G.induce {v | lev v ≤ 2 * b * (M + 3)})
      (rho ∘ Subtype.val) < b) :
    ∃ a : ℕ, a + M + 2 ≤ 2 * b * (M + 3) ∧
      (∀ ⦃x y⦄, G.Adj x y → lev x ≤ 2 * b * (M + 3) →
        lev y ≤ 2 * b * (M + 3) → rho x = rho y →
        lev x < a ∨ a + M + 2 < lev x) := by
  classical
  let P := G.induce {v | lev v ≤ 2 * b * (M + 3)}
  let F := (defects P (rho ∘ Subtype.val)).toFinite.toFinset
  let I := F.image (fun e => lev e.1.val / (M + 3))
  have hF : F.card = cost P (rho ∘ Subtype.val) :=
    (Set.ncard_eq_toFinset_card _).symm
  have hI : I.card < 2 * b := by
    have hi : I.card ≤ F.card := Finset.card_image_le
    change cost P (rho ∘ Subtype.val) < b at hcost
    omega
  obtain ⟨i, hi, hiI⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := I) (t := Finset.range (2 * b)) (by simpa using hI)
  have hi' : i < 2 * b := Finset.mem_range.mp hi
  refine ⟨i * (M + 3), ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_right (M + 3) (show i + 1 ≤ 2 * b by omega)
    nlinarith
  · intro x y hxy hx hy he
    by_contra hn
    have hq : lev x / (M + 3) = i :=
      Nat.div_eq_of_lt_le (by omega) (by simp only [Nat.add_mul, one_mul]; omega)
    apply hiI
    refine Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_, hq⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨hxy, he⟩

/-- First projections of the finite set of ordered defects contain every
monochromatic endpoint. In fact their number is at most `cost G p`. -/
theorem exists_terminals [Finite V] (G : SimpleGraph V) (p : V → Bool) :
    ∃ S : Finset V, S.card ≤ 2 * cost G p ∧
      ∀ ⦃x y⦄, G.Adj x y → p x = p y → x ∈ S := by
  classical
  let F := (defects G p).toFinite.toFinset
  have hF : F.card = cost G p := (Set.ncard_eq_toFinset_card _).symm
  refine ⟨F.image Prod.fst, ?_, ?_⟩
  · calc
      (F.image Prod.fst).card ≤ F.card := Finset.card_image_le
      _ ≤ 2 * cost G p := by rw [hF]; omega
  · intro x y hxy he
    refine Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨hxy, he⟩

end E74
