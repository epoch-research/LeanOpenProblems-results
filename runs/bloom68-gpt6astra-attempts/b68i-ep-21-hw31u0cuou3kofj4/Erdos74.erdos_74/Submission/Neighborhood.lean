import Submission.Common

/-!
# Bipartiteness of a bounded neighborhood

A finite spine records a short walk of each realizable parity between each
ordered pair of centers. A binary coloring of the spine extends, by walk
parity, to the entire bounded neighborhood. The ambient vertex type need not
be finite.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- Along a walk contained in a properly two-colored set, the endpoint color
is the starting color shifted by the parity of the walk length. -/
lemma ValidOn.walk_color_parity {G : SimpleGraph V} {s : Set V} {c : V → ℕ}
    (hc : ValidOn G s 2 c) {a b : V} (p : G.Walk a b)
    (hp : ∀ v ∈ p.support, v ∈ s) :
    (c a + p.length) % 2 = c b := by
  induction p with
  | nil =>
      simpa only [Walk.length_nil, Nat.add_zero] using Nat.mod_eq_of_lt (hc.1 _)
  | @cons a b z hab p ih =>
      have ha : a ∈ s := hp a (by simp)
      have hb : b ∈ s := hp b (by simp)
      have htail : ∀ v ∈ p.support, v ∈ s :=
        fun v hv => hp v (List.mem_cons_of_mem a hv)
      have hpar := ih htail
      have hne := hc.2 ha hb hab
      have hca := hc.1 a
      have hcb := hc.1 b
      simp only [Walk.length_cons]
      omega

/-- A finite set containing the centers and a representative of each parity
of short walks between centers. There are at most `2 * D.card ^ 2`
representatives, each with at most `2 * R + 2` vertices. -/
theorem exists_parity_spine (G : SimpleGraph V) (D : Finset V) (R : ℕ) :
    ∃ S : Finset V, D ⊆ S ∧ S.card ≤ (4 * R + 4) * (D.card + 1) ^ 2 ∧
      ∀ d ∈ D, ∀ e ∈ D, ∀ p : G.Walk d e, p.length ≤ 2 * R + 1 →
        ∃ q : G.Walk d e, q.length ≤ 2 * R + 1 ∧
          q.length % 2 = p.length % 2 ∧ ∀ v ∈ q.support, v ∈ S := by
  classical
  let I := (↥D × ↥D) × Fin 2
  let P (i : I) : Prop :=
    ∃ p : G.Walk i.1.1.val i.1.2.val,
      p.length ≤ 2 * R + 1 ∧ p.length % 2 = i.2.val
  let T (i : I) : Finset V :=
    if h : P i then (Classical.choose h).support.toFinset else ∅
  let S := D ∪ Finset.univ.biUnion T
  have hT (i : I) : (T i).card ≤ 2 * R + 2 := by
    dsimp only [T]
    split_ifs with h
    · calc
        (Classical.choose h).support.toFinset.card ≤
            (Classical.choose h).support.length := List.toFinset_card_le _
        _ = (Classical.choose h).length + 1 := Walk.length_support _
        _ ≤ 2 * R + 2 := by
          have := (Classical.choose_spec h).1
          omega
    · simp
  have hI : Fintype.card I = D.card * D.card * 2 := by
    simp [I]
  have hS : S.card ≤ (4 * R + 4) * (D.card + 1) ^ 2 := by
    calc
      S.card ≤ D.card + (Finset.univ.biUnion T).card := Finset.card_union_le _ _
      _ ≤ D.card + (D.card * D.card * 2) * (2 * R + 2) := by
        have h := Finset.card_biUnion_le_card_mul Finset.univ T (2 * R + 2)
          (fun i _ => hT i)
        rw [Finset.card_univ, hI] at h
        omega
      _ ≤ (4 * R + 4) * (D.card + 1) ^ 2 := by
        nlinarith [Nat.zero_le (R * D.card)]
  refine ⟨S, Finset.subset_union_left, hS, ?_⟩
  intro d hd e he p hp
  let i : I := ((⟨d, hd⟩, ⟨e, he⟩), ⟨p.length % 2, Nat.mod_lt _ (by decide)⟩)
  have hi : P i := ⟨p, hp, rfl⟩
  refine ⟨Classical.choose hi, (Classical.choose_spec hi).1,
    (Classical.choose_spec hi).2, ?_⟩
  intro v hv
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_univ _, ?_⟩
  simpa only [T, dif_pos hi, List.mem_toFinset] using hv

/-- If every induced subgraph on at most
`(4 * R + 4) * (D.card + 1) ^ 2` vertices is bipartite, then the entire
radius-`R` neighborhood of the finite set `D` is bipartite. -/
theorem colorOn_near_of_localBip (G : SimpleGraph V) (D : Finset V) (R : ℕ)
    (hlocal : LocalBip G ((4 * R + 4) * (D.card + 1) ^ 2)) :
    ColorOn G (Near G (D : Set V) R) 2 := by
  classical
  obtain ⟨S, _hDS, hS, hrep⟩ := exists_parity_spine G D R
  obtain ⟨c, hc⟩ := hlocal S hS
  have hcenter : ∀ d ∈ D, ∀ e ∈ D, ∀ p : G.Walk d e,
      p.length ≤ 2 * R + 1 → (c d + p.length) % 2 = c e := by
    intro d hd e he p hp
    obtain ⟨q, _hq, hparity, hsupport⟩ := hrep d hd e he p hp
    have hqcolor := hc.walk_color_parity q hsupport
    omega
  have hwalk : ∀ v : Near G (D : Set V) R,
      ∃ d : ↥D, ∃ p : G.Walk d.val v.val, p.length ≤ R := by
    intro v
    obtain ⟨d, hd, p, hp⟩ := v.property
    exact ⟨⟨d, hd⟩, p, hp⟩
  choose center path hpath using hwalk
  let f (v : V) : ℕ :=
    if hv : v ∈ Near G (D : Set V) R then
      (c (center ⟨v, hv⟩).val + (path ⟨v, hv⟩).length) % 2
    else 0
  refine ⟨f, ?_, ?_⟩
  · intro v
    dsimp only [f]
    split_ifs
    · exact Nat.mod_lt _ (by decide)
    · decide
  · intro v w hv hw hadj
    dsimp only [f]
    rw [dif_pos hv, dif_pos hw]
    let v' : Near G (D : Set V) R := ⟨v, hv⟩
    let w' : Near G (D : Set V) R := ⟨w, hw⟩
    let p : G.Walk (center v').val (center w').val :=
      (path v').append (Walk.cons hadj (path w').reverse)
    have hlength : p.length = (path v').length + (path w').length + 1 := by
      simp [p, Nat.add_assoc]
    have hp : p.length ≤ 2 * R + 1 := by
      rw [hlength]
      have hvpath := hpath v'
      have hwpath := hpath w'
      omega
    have hrel := hcenter _ (center v').property _ (center w').property p hp
    rw [hlength] at hrel
    change (c (center v').val + (path v').length) % 2 ≠
      (c (center w').val + (path w').length) % 2
    omega

end Erdos74Proof
