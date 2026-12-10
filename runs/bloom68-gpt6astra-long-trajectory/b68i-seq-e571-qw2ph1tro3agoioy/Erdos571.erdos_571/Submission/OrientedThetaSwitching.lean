import Submission.OrientedThetaCounting

/-!
# Physical endpoint switching

This file is finite geometry. `Flexible` records properties of ONE actual
path family. Later modules derive those properties by counting and pruning.
The forbidden sets are sets of host vertices, never role-tagged copies.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.OrientedTheta
open SimpleGraph Finset RootedPacking StationaryTree TreeCut
variable {V : Type*} {G : SimpleGraph V}

/-- Length at least three is built into the parameter. Two-end erasure
therefore retains at least one edge and two distinct vertices. -/
structure Flexible (j W : ℕ) (C : Finset (Path G (j+3))) : Prop where
  replace : ∀ p ∈ C, ∀ U : Finset V, U.card ≤ W →
    ∃ q ∈ C, q.first = p.first ∧ q.last = p.last ∧ Disjoint q.interior U
  left : ∀ p ∈ C, ∀ U : Finset V, U.card ≤ W →
    ∃ q ∈ C, q.subpath (j+2) 1 (by omega) = p.subpath (j+2) 1 (by omega) ∧ q.first ∉ U
  right : ∀ p ∈ C, ∀ U : Finset V, U.card ≤ W →
    ∃ q ∈ C, q.subpath (j+2) 0 (by omega) = p.subpath (j+2) 0 (by omega) ∧ q.last ∉ U
  both : ∀ p ∈ C, ∀ U : Finset V, U.card ≤ W →
    ∃ q ∈ C, q.subpath (j+1) 1 (by omega) = p.subpath (j+1) 1 (by omega) ∧
      q.first ∉ U ∧ q.last ∉ U

namespace Path

theorem left_eq_at {j : ℕ} {p q : Path G (j+3)}
    (he : p.subpath (j+2) 1 (by omega) = q.subpath (j+2) 1 (by omega))
    (i : Fin (j+4)) (hi : 0 < i.val) : p i = q i := by
  have hh := congrArg (fun r : Path G (j+2) => r ⟨i.val-1,by have := i.isLt; omega⟩) he
  have hidx : 1+(i.val-1) = i.val := by omega
  simpa only [subpath_apply,hidx] using hh

theorem right_eq_at {j : ℕ} {p q : Path G (j+3)}
    (he : p.subpath (j+2) 0 (by omega) = q.subpath (j+2) 0 (by omega))
    (i : Fin (j+4)) (hi : i.val < j+3) : p i = q i := by
  have hh := congrArg (fun r : Path G (j+2) => r ⟨i.val,by omega⟩) he
  simpa only [subpath_apply,Nat.zero_add] using hh

theorem both_eq_at {j : ℕ} {p q : Path G (j+3)}
    (he : p.subpath (j+1) 1 (by omega) = q.subpath (j+1) 1 (by omega))
    (i : Fin (j+4)) (hi0 : 0 < i.val) (hi1 : i.val < j+3) : p i = q i := by
  have hh := congrArg (fun r : Path G (j+1) => r ⟨i.val-1,by omega⟩) he
  have hidx : 1+(i.val-1) = i.val := by omega
  simpa only [subpath_apply,hidx] using hh

theorem interior_avoids_support {n : ℕ} {p : Path G n} {Z : Finset V}
    (h : Disjoint p.interior Z) (h0 : p.first ∉ Z) (h1 : p.last ∉ Z) :
    Disjoint p.support Z := by
  apply Finset.disjoint_left.mpr
  intro v hv hvZ
  by_cases hv0 : v = p.first
  · exact h0 (hv0 ▸ hvZ)
  by_cases hv1 : v = p.last
  · exact h1 (hv1 ▸ hvZ)
  exact Finset.disjoint_left.mp h ((mem_interior p v).mpr
    ⟨(mem_support p v).mp hv,hv0,hv1⟩) hvZ

theorem not_mem_of_support_disjoint {n : ℕ} {p : Path G n} {Z : Finset V}
    (h : Disjoint p.support Z) {v : V} (hv : v ∈ Z) : v ∉ p.support :=
  fun hp => Finset.disjoint_left.mp h hp hv

end Path

namespace Flexible
variable {j W : ℕ} {C : Finset (Path G (j+3))}

/-- Each switch adds two ACTUAL edges at the first endpoint. The recursive
forbidden set retains both newly pinned chain vertices, across all roles.
Discarded work paths are not treated as target vertices. -/
theorem pump (h : Flexible j W C) (E : ℕ) (p : Path G (j+3)) (hp : p ∈ C)
    (Z : Finset V) (h0 : p.first ∉ Z) (h1 : p.last ∉ Z)
    (hbudget : Z.card+(j+4)+2*E ≤ W) :
    ∃ q : Path G (j+3+2*E), q.first = p.first ∧ q.last = p.last ∧ Disjoint q.support Z := by
  induction E generalizing p Z with
  | zero =>
    obtain ⟨q,hq,hq0,hq1,hqZ⟩ := h.replace p hp Z (by omega)
    refine ⟨q,hq0,hq1,Path.interior_avoids_support hqZ ?_ ?_⟩
    · simpa only [hq0] using h0
    · simpa only [hq1] using h1
  | succ E ih =>
    obtain ⟨T,hT,hT0,hT1,hTZ⟩ := h.replace p hp Z (by omega)
    let u := T ⟨1,by omega⟩
    have huI : u ∈ T.interior := by
      apply (Path.mem_interior T u).mpr
      refine ⟨⟨⟨1,by omega⟩,rfl⟩,?_,?_⟩
      · intro he
        have hh := congrArg Fin.val (T.injective he)
        change 1 = 0 at hh
        omega
      · intro he
        have hh := congrArg Fin.val (T.injective he)
        change 1 = j+3 at hh
        omega
    have huZ : u ∉ Z := fun hu => Finset.disjoint_left.mp hTZ huI hu
    have hu0 : u ≠ p.first := by
      have hh := (Path.mem_interior T u).mp huI
      simpa only [hT0] using hh.2.1
    have hu1 : u ≠ p.last := by
      have hh := (Path.mem_interior T u).mp huI
      simpa only [hT1] using hh.2.2
    let U := Z ∪ T.support
    have hU : U.card ≤ W := by
      have hh := card_union_le Z T.support
      rw [Path.card_support] at hh
      dsimp [U]
      omega
    obtain ⟨s,hs,hse,hs0⟩ := h.left T hT U hU
    have hs1 : s.last = p.last := (Path.left_eq_at hse (Fin.last (j+3)) (by simp)).trans hT1
    have hsu : s ⟨1,by omega⟩ = u := Path.left_eq_at hse _ (by simp)
    let Z' := insert p.first (insert u Z)
    have hz' : Z'.card ≤ Z.card+2 := by
      have hA := card_insert_le p.first (insert u Z)
      have hB := card_insert_le u Z
      dsimp [Z']
      omega
    have hsZ : s.first ∉ Z' := by
      intro hh
      simp only [Z',mem_insert] at hh
      rcases hh with he | he | hh
      · apply hs0
        apply mem_union_right
        rw [he,←hT0]
        exact T.apply_mem_support _
      · apply hs0
        apply mem_union_right
        rw [he]
        exact T.apply_mem_support _
      · exact hs0 (mem_union_left _ hh)
    have hlZ : s.last ∉ Z' := by
      rw [hs1]
      simp only [Z',mem_insert,not_or]
      exact ⟨(p.first_ne_last (by omega)).symm,hu1.symm,h1⟩
    obtain ⟨q,hq0,hq1,hqZ⟩ := ih s hs Z' hsZ hlZ (by omega)
    have huq : u ∉ q.support := Path.not_mem_of_support_disjoint hqZ (by simp [Z'])
    have hpq : p.first ∉ q.support := Path.not_mem_of_support_disjoint hqZ (by simp [Z'])
    have huadj : G.Adj u q.first := by
      rw [hq0,←hsu]
      exact (s.toHom.map_rel (show (pathGraph (j+4)).Adj 0 ⟨1,by omega⟩ by
        rw [pathGraph_adj]; exact Or.inl rfl)).symm
    have hpadj : G.Adj p.first u := by
      rw [←hT0]
      exact T.toHom.map_rel (show (pathGraph (j+4)).Adj 0 ⟨1,by omega⟩ by
        rw [pathGraph_adj]; exact Or.inl rfl)
    let q' := q.cons u huadj huq
    have hpq' : p.first ∉ q'.support := by
      simp only [q',Path.support_cons,mem_insert,not_or]
      exact ⟨hu0.symm,hpq⟩
    have he : j+3+2*(E+1) = (j+3+2*E)+1+1 := by omega
    rw [he]
    refine ⟨q'.cons p.first hpadj hpq',rfl,?_,?_⟩
    · simp only [Path.cons_last,q',hq1,hs1]
    · rw [Path.support_cons,show q'.support = insert u q.support from Path.support_cons _ _ _ _]
      apply Finset.disjoint_left.mpr
      intro v hv hvZ
      simp only [mem_insert] at hv
      rcases hv with rfl | rfl | hv
      · exact h0 hvZ
      · exact huZ hvZ
      · exact Finset.disjoint_left.mp hqZ hv (by simp [Z',hvZ])

/-- Interior avoidance allows the two current endpoints in the forbidden set. -/
theorem pumpInterior (h : Flexible j W C) (E : ℕ) (p : Path G (j+3)) (hp : p ∈ C)
    (U : Finset V) (hbudget : U.card+(j+4)+2*E ≤ W) :
    ∃ q : Path G (j+3+2*E), q.first = p.first ∧ q.last = p.last ∧ Disjoint q.interior U := by
  let Z := U \ {p.first,p.last}
  have hZ : Z.card ≤ U.card := card_le_card sdiff_subset
  obtain ⟨q,hq0,hq1,hqZ⟩ := h.pump E p hp Z (by simp [Z]) (by simp [Z]) (by omega)
  refine ⟨q,hq0,hq1,Finset.disjoint_left.mpr ?_⟩
  intro v hv hvU
  have hv' := (Path.mem_interior q v).mp hv
  apply Finset.disjoint_left.mp hqZ ((Path.mem_support q v).mpr hv'.1)
  simp only [Z,mem_sdiff,mem_insert,mem_singleton,not_or]
  exact ⟨hvU,by simpa only [hq0] using hv'.2.1,by simpa only [hq1] using hv'.2.2⟩

end Flexible

/-- The roots are actual reference-path coordinates, before any petal is built. -/
def leftRoot {j : ℕ} (p : Path G (j+3)) (a : Bool) : V :=
  if a then p ⟨1,by omega⟩ else p.first

def rightRoot {j : ℕ} (p : Path G (j+3)) (b : Bool) : V :=
  if b then p ⟨j+2,by omega⟩ else p.last

theorem roots_distinct {j : ℕ} (p : Path G (j+3)) (a b : Bool) :
    leftRoot p a ≠ rightRoot p b := by
  cases a <;> cases b
  · exact p.first_ne_last (by omega)
  · intro he
    have hh := congrArg Fin.val (p.injective he)
    change 0 = j+2 at hh
    omega
  · intro he
    have hh := congrArg Fin.val (p.injective he)
    change 1 = j+3 at hh
    omega
  · intro he
    have hh := congrArg Fin.val (p.injective he)
    change 1 = j+2 at hh
    omega

theorem leftRoot_mem {j : ℕ} (p : Path G (j+3)) (a : Bool) : leftRoot p a ∈ p.support := by
  cases a <;> exact p.apply_mem_support _

theorem rightRoot_mem {j : ℕ} (p : Path G (j+3)) (b : Bool) : rightRoot p b ∈ p.support := by
  cases b <;> exact p.apply_mem_support _

namespace Path
/-- Attach zero or one edge at each end, with full physical freshness. -/
theorem attach {n : ℕ} (p : Path G n) (x y : V) (a b : Bool)
    (hx : if a then G.Adj x p.first ∧ x ∉ p.support else p.first = x)
    (hy : if b then G.Adj p.last y ∧ y ∉ p.support else p.last = y)
    (hxy : x ≠ y) :
    ∃ q : Path G (n+a.toNat+b.toNat), q.first = x ∧ q.last = y ∧
      q.support ⊆ p.support ∪ {x,y} := by
  cases a <;> cases b
  · exact ⟨p,hx,hy,subset_union_left⟩
  · refine ⟨p.snoc y hy.1 hy.2,by simpa using hx,by simp,?_⟩
    simp only [support_snoc]
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · simp
    · exact mem_union_left _ hv
  · refine ⟨p.cons x hx.1 hx.2,by simp,by simpa using hy,?_⟩
    simp only [support_cons]
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · simp
    · exact mem_union_left _ hv
  · let q := p.cons x hx.1 hx.2
    have hyq : y ∉ q.support := by
      simp only [q,support_cons,mem_insert,not_or]
      exact ⟨hxy.symm,hy.2⟩
    refine ⟨q.snoc y hy.1 hyq,by simp [q],by simp,?_⟩
    simp only [q,support_snoc,support_cons]
    intro v hv
    simp only [mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · simp
    · simp
    · exact mem_union_left _ hv

end Path

namespace Flexible
variable {j W : ℕ} {C : Finset (Path G (j+3))}

/-- Joint initial extension of precisely the chosen retained middle path. -/
theorem initial (h : Flexible j W C) (p : Path G (j+3)) (hp : p ∈ C)
    (a b : Bool) (U : Finset V) (hU : U.card ≤ W) :
    ∃ s ∈ C,
      (if a then G.Adj (leftRoot p a) s.first ∧ s.first ∉ U else s.first = leftRoot p a) ∧
      (if b then G.Adj s.last (rightRoot p b) ∧ s.last ∉ U else s.last = rightRoot p b) := by
  cases a <;> cases b
  · exact ⟨p,hp,rfl,rfl⟩
  · obtain ⟨s,hs,he,hn⟩ := h.right p hp U hU
    refine ⟨s,hs,Path.right_eq_at he 0 (by simp),?_,hn⟩
    have hh := Path.right_eq_at he ⟨j+2,by omega⟩ (by simp)
    change G.Adj s.last (p ⟨j+2,by omega⟩)
    rw [←hh]
    exact (s.toHom.map_rel (show (pathGraph (j+4)).Adj ⟨j+2,by omega⟩ (Fin.last (j+3)) by
      rw [pathGraph_adj]; exact Or.inl rfl)).symm
  · obtain ⟨s,hs,he,hn⟩ := h.left p hp U hU
    refine ⟨s,hs,⟨?_,hn⟩,Path.left_eq_at he (Fin.last (j+3)) (by simp)⟩
    have hh := Path.left_eq_at he ⟨1,by omega⟩ (by simp)
    change G.Adj (p ⟨1,by omega⟩) s.first
    rw [←hh]
    exact (s.toHom.map_rel (show (pathGraph (j+4)).Adj 0 ⟨1,by omega⟩ by
      rw [pathGraph_adj]; exact Or.inl rfl)).symm
  · obtain ⟨s,hs,he,hn0,hn1⟩ := h.both p hp U hU
    refine ⟨s,hs,⟨?_,hn0⟩,⟨?_,hn1⟩⟩
    · have hh := Path.both_eq_at he ⟨1,by omega⟩ (by simp) (by simp)
      change G.Adj (p ⟨1,by omega⟩) s.first
      rw [←hh]
      exact (s.toHom.map_rel (show (pathGraph (j+4)).Adj 0 ⟨1,by omega⟩ by
        rw [pathGraph_adj]; exact Or.inl rfl)).symm
    · have hh := Path.both_eq_at he ⟨j+2,by omega⟩ (by simp) (by simp)
      change G.Adj s.last (p ⟨j+2,by omega⟩)
      rw [←hh]
      exact (s.toHom.map_rel (show (pathGraph (j+4)).Adj ⟨j+2,by omega⟩ (Fin.last (j+3)) by
        rw [pathGraph_adj]; exact Or.inl rfl)).symm

/-- A fresh path of the target length at the SAME reference roots. The middle
reference may meet Z; only its endpoints are pinned in the final path. -/
theorem connect (h : Flexible j W C) (p : Path G (j+3)) (hp : p ∈ C)
    (a b : Bool) (E : ℕ) (Z : Finset V)
    (hx : leftRoot p a ∉ Z) (hy : rightRoot p b ∉ Z)
    (hbudget : Z.card+2*(j+4)+2*E ≤ W) :
    ∃ q : Path G (j+3+2*E+a.toNat+b.toNat),
      q.first = leftRoot p a ∧ q.last = rightRoot p b ∧ Disjoint q.support Z := by
  let U := Z ∪ p.support
  have hu : U.card ≤ Z.card+(j+4) := by
    simpa only [Path.card_support] using card_union_le Z p.support
  have hxU : leftRoot p a ∈ U := mem_union_right _ (leftRoot_mem p a)
  have hyU : rightRoot p b ∈ U := mem_union_right _ (rightRoot_mem p b)
  have hxy := roots_distinct p a b
  obtain ⟨s,hs,hsx,hsy⟩ := h.initial p hp a b U (by omega)
  obtain ⟨q,hq0,hq1,hqU⟩ := h.pumpInterior E s hs U (by omega)
  have hqZ : Disjoint q.support Z := by
    apply Path.interior_avoids_support (hqU.mono_right subset_union_left)
    · rw [hq0]
      cases a
      · change s.first = leftRoot p false at hsx
        rwa [hsx]
      · exact fun hz => hsx.2 (mem_union_left _ hz)
    · rw [hq1]
      cases b
      · change s.last = rightRoot p false at hsy
        rwa [hsy]
      · exact fun hz => hsy.2 (mem_union_left _ hz)
  have hleft : if a then G.Adj (leftRoot p a) q.first ∧ leftRoot p a ∉ q.support
      else q.first = leftRoot p a := by
    cases a
    · exact hq0.trans hsx
    · refine ⟨by simpa only [hq0] using hsx.1,?_⟩
      intro hv
      have hn0 : leftRoot p true ≠ q.first := by
        intro he
        exact hsx.2 (hq0 ▸ he ▸ hxU)
      have hn1 : leftRoot p true ≠ q.last := by
        rw [hq1]
        cases b
        · change s.last = rightRoot p false at hsy
          rwa [hsy]
        · intro he
          exact hsy.2 (he ▸ hxU)
      exact Finset.disjoint_left.mp hqU ((Path.mem_interior q _).mpr
        ⟨(Path.mem_support q _).mp hv,hn0,hn1⟩) hxU
  have hright : if b then G.Adj q.last (rightRoot p b) ∧ rightRoot p b ∉ q.support
      else q.last = rightRoot p b := by
    cases b
    · exact hq1.trans hsy
    · refine ⟨by simpa only [hq1] using hsy.1,?_⟩
      intro hv
      have hn0 : rightRoot p true ≠ q.first := by
        rw [hq0]
        cases a
        · change s.first = leftRoot p false at hsx
          rw [hsx]
          exact hxy.symm
        · intro he
          exact hsx.2 (he ▸ hyU)
      have hn1 : rightRoot p true ≠ q.last := by
        intro he
        exact hsy.2 (hq1 ▸ he ▸ hyU)
      exact Finset.disjoint_left.mp hqU ((Path.mem_interior q _).mpr
        ⟨(Path.mem_support q _).mp hv,hn0,hn1⟩) hyU
  obtain ⟨r,hr0,hr1,hr⟩ := q.attach _ _ a b hleft hright hxy
  refine ⟨r,hr0,hr1,Finset.disjoint_left.mpr ?_⟩
  intro v hv hvZ
  rcases mem_union.mp (hr hv) with hv | hv
  · exact Finset.disjoint_left.mp hqZ hv hvZ
  · simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hx hvZ
    · exact hy hvZ

end Flexible
end Erdos571.OrientedTheta
