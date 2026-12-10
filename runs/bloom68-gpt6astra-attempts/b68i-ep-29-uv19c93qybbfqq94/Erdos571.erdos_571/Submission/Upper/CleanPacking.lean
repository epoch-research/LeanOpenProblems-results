import Submission.Upper.CleanColoring

/-! Clean endpoint-family collisions, role separation, and middle-path packing. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
open Finset Function
open scoped Classical
namespace FPath
variable {V : Type*} {G : SimpleGraph V} {ell : ℕ}

/-- The core-edge path in `u-x-...-y-v`. -/
def middle (p : FPath G (ell+2)) : FPath G ell := p.segment 1 ell (by omega)
def leftBranch (p : FPath G (ell+2)) : V := p.middle.val.start
def rightBranch (p : FPath G (ell+2)) : V := p.middle.val.finish

@[simp] theorem leftBranch_vertex (p : FPath G (ell+2)) :
    p.leftBranch = p.vertex ⟨1, by omega⟩ := rfl
@[simp] theorem rightBranch_vertex (p : FPath G (ell+2)) :
    p.rightBranch = p.vertex ⟨ell+1, by omega⟩ := by
  simp [rightBranch, middle, segment, FWalk.finish_segment, vertex, Nat.add_comm]

theorem start_adj_leftBranch (p : FPath G (ell+2)) : G.Adj p.val.start p.leftBranch :=
  p.val.property 0

theorem rightBranch_adj_finish (p : FPath G (ell+2)) : G.Adj p.rightBranch p.val.finish := by
  simpa [rightBranch_vertex, vertex, FWalk.finish, Fin.last] using
    p.val.property (⟨ell+1, by omega⟩ : Fin (ell+2))

theorem eq_of_middle (p q : FPath G (ell+2)) (h₀ : p.val.start = q.val.start)
    (h₁ : p.val.finish = q.val.finish) (hm : p.middle = q.middle) : p = q := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hzero : i.val = 0
  · simpa [FWalk.start, show i = 0 from Fin.ext hzero] using h₀
  by_cases hlast : i.val = ell+2
  · simpa [FWalk.finish, show i = Fin.last (ell+2) from Fin.ext hlast] using h₁
  · have hi := i.isLt
    have he := congrArg (fun r : FPath G ell => r.vertex ⟨i.val-1, by omega⟩) hm
    simpa [middle, segment, FWalk.segment, vertex, Nat.add_sub_of_le (by omega : 1 ≤ i.val)] using he

/-- Goodness of the middle bounds the multiplicity of each branch pair. -/
theorem clean_key_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : ℕ → ℕ) (hell : 1 ≤ ell) (u v x y : V) (s : Finset (FPath G (ell+2)))
    (hs : ∀ p ∈ s, Clean C ell p ∧ p.val.start = u ∧ p.val.finish = v ∧
      p.leftBranch = x ∧ p.rightBranch = y) : s.card ≤ C ell := by
  by_cases hne : s.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hgood (p : FPath G (ell+2)) (hp : p ∈ s) : Good C ell p.middle :=
      (hs p hp).1 1 ell (by omega) (by omega) le_rfl
    have hm (p : FPath G (ell+2)) (hp : p ∈ s) :
        p.middle ∈ admissiblePaths (G := G) C ell x y :=
      (mem_admissiblePaths _ _ _ _ _).mpr ⟨(hgood p hp).admissible, (hs p hp).2.2.2.1, (hs p hp).2.2.2.2⟩
    have hb : (admissiblePaths (G := G) C ell x y).card ≤ C ell := by
      have he := (mem_admissiblePaths _ _ _ _ _).mp (hm p₀ hp₀)
      simpa only [he.2.1, he.2.2] using (hgood p₀ hp₀).count_le
    apply le_trans _ hb
    apply card_le_card_of_injOn middle hm
    intro p hp q hq he
    exact eq_of_middle p q ((hs p hp).2.1.trans (hs q hq).2.1.symm)
      ((hs p hp).2.2.1.trans (hs q hq).2.2.1.symm) he
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Splitting at a middle-interior position gives two good, short pieces. -/
theorem clean_position_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : ℕ → ℕ) (i : ℕ) (hi : 2 ≤ i) (hie : i ≤ ell) (u v w : V)
    (s : Finset (FPath G (ell+2)))
    (hs : ∀ p ∈ s, Clean C ell p ∧ p.val.start = u ∧ p.val.finish = v ∧
      p.vertex ⟨i, by omega⟩ = w) : s.card ≤ C i * C (ell+2-i) := by
  by_cases hne : s.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    let A := admissiblePaths (G := G) C i u w
    let B := admissiblePaths (G := G) C (ell+2-i) w v
    have hpre (p : FPath G (ell+2)) (hp : p ∈ s) :
        Good C i (p.segment 0 i (by omega)) := (hs p hp).1 0 i (by omega) (by omega) hie
    have hsuf (p : FPath G (ell+2)) (hp : p ∈ s) :
        Good C (ell+2-i) (p.segment i (ell+2-i) (by omega)) :=
      (hs p hp).1 i (ell+2-i) (by omega) (by omega) (by omega)
    have hA (p : FPath G (ell+2)) (hp : p ∈ s) : p.segment 0 i (by omega) ∈ A := by
      exact (mem_admissiblePaths _ _ _ _ _).mpr ⟨(hpre p hp).admissible, (hs p hp).2.1,
        by simpa [segment, FWalk.finish_segment, vertex] using (hs p hp).2.2.2⟩
    have hB (p : FPath G (ell+2)) (hp : p ∈ s) :
        p.segment i (ell+2-i) (by omega) ∈ B := by
      exact (mem_admissiblePaths _ _ _ _ _).mpr ⟨(hsuf p hp).admissible, (hs p hp).2.2.2,
        by simpa [segment, FWalk.segment, FWalk.finish, Fin.last, Nat.add_sub_of_le (by omega : i ≤ ell+2)]
          using (hs p hp).2.2.1⟩
    have hAc : A.card ≤ C i := by
      have he := (mem_admissiblePaths _ _ _ _ _).mp (hA p₀ hp₀)
      simpa only [he.2.1, he.2.2] using (hpre p₀ hp₀).count_le
    have hBc : B.card ≤ C (ell+2-i) := by
      have he := (mem_admissiblePaths _ _ _ _ _).mp (hB p₀ hp₀)
      simpa only [he.2.1, he.2.2] using (hsuf p₀ hp₀).count_le
    exact (card_le_mul_of_segments s i (by omega) A B hA hB).trans (Nat.mul_le_mul hAc hBc)
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Only the true middle interior is charged; branch vertices are deliberately
excluded. This constant is zero when `ell = 1`. -/
def middleCollision (C : ℕ → ℕ) (ell : ℕ) : ℕ :=
  ∑ i ∈ Icc 2 ell, C i * C (ell+2-i)

@[simp] theorem middleCollision_one (C : ℕ → ℕ) : middleCollision C 1 = 0 := by
  simp [middleCollision]

theorem clean_middle_vertex_bound [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : ℕ → ℕ) (u v w : V) (s : Finset (FPath G (ell+2)))
    (hs : ∀ p ∈ s, Clean C ell p ∧ p.val.start = u ∧ p.val.finish = v) :
    (s.filter (fun p => w ∈ p.middle.interior)).card ≤ middleCollision C ell := by
  let E (i : ℕ) : Finset (FPath G (ell+2)) :=
    if h : i < ell+3 then s.filter (fun p => p.vertex ⟨i, h⟩ = w) else ∅
  calc
    _ ≤ ((Icc 2 ell).biUnion E).card := by
      apply card_le_card
      intro p hp
      obtain ⟨i, hi0, hie, hiw⟩ := (mem_interior_iff _ _).mp (mem_filter.mp hp).2
      refine mem_biUnion.mpr ⟨1+i.val, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp only [E, dif_pos (by omega : 1+i.val < ell+3), mem_filter]
      exact ⟨(mem_filter.mp hp).1, hiw⟩
    _ ≤ ∑ i ∈ Icc 2 ell, (E i).card := card_biUnion_le
    _ ≤ ∑ i ∈ Icc 2 ell, C i * C (ell+2-i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi, hie⟩ := mem_Icc.mp hi
      dsimp [E]
      rw [dif_pos (by omega : i < ell+3)]
      apply clean_position_bound C i hi hie u v w
      intro p hp
      exact ⟨(hs p (mem_filter.mp hp).1).1, (hs p (mem_filter.mp hp).1).2.1,
        (hs p (mem_filter.mp hp).1).2.2, (mem_filter.mp hp).2⟩
    _ = _ := rfl

/-- Three distinct roles enforce global branch/interior separation. -/
def Rainbow (c : V → Fin 3) (p : FPath G (ell+2)) : Prop :=
  c p.leftBranch = 0 ∧ c p.rightBranch = 1 ∧ ∀ w ∈ p.middle.interior, c w = 2

/-- The finite role-colouring step, with its exact constant. -/
theorem exists_rainbow [Fintype V] [DecidableEq V]
    (hell : 1 ≤ ell) (s : Finset (FPath G (ell+2))) :
    ∃ c : V → Fin 3, s.card ≤ 3^(ell+1) * (s.filter (Rainbow c)).card := by
  let ix (p : FPath G (ell+2)) : Fin (ell+1) ↪ V := {
    toFun := fun i => p.vertex ⟨i.val+1, by omega⟩
    inj' := by intro i j he; have hh := congrArg Fin.val (p.property he); exact Fin.ext (by dsimp at hh; omega) }
  let label : Fin (ell+1) → Fin 3 := fun i => if i.val = 0 then 0 else if i.val = ell then 1 else 2
  obtain ⟨c, hc⟩ := exists_many_prescribed_colors s 3 (ell+1) (by decide) ix label
  refine ⟨c, hc.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro p hp
  refine mem_filter.mpr ⟨(mem_filter.mp hp).1, ?_⟩
  have hpat := (mem_filter.mp hp).2
  refine ⟨?_, ?_, ?_⟩
  · simpa [ix, label, leftBranch_vertex] using hpat ⟨0, by omega⟩
  · simpa [ix, label, rightBranch_vertex, Nat.ne_of_gt hell] using hpat ⟨ell, by omega⟩
  · intro w hw
    obtain ⟨i, hi0, hie, rfl⟩ := (mem_interior_iff _ _).mp hw
    have hh := hpat ⟨i.val, by omega⟩
    dsimp only [ix, label] at hh
    rw [if_neg (by omega : i.val ≠ 0), if_neg (by omega : i.val ≠ ell)] at hh
    simpa [middle, segment, FWalk.segment, vertex, Nat.add_comm] using hh

/-- Complete fixed-endpoint packing: unique branch pairs, disjoint middles,
and a common role colouring. No colouring or packing premise is assumed. -/
theorem clean_endpoint_packing [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : ℕ → ℕ) (hell : 1 ≤ ell) (u v : V) (s : Finset (FPath G (ell+2)))
    (hs : ∀ p ∈ s, Clean C ell p ∧ p.val.start = u ∧ p.val.finish = v) :
    ∃ (c : V → Fin 3) (t : Finset (FPath G (ell+2))), t ⊆ s ∧
      (∀ p ∈ t, Rainbow c p) ∧
      (t : Set (FPath G (ell+2))).Pairwise (fun p q =>
        (p.leftBranch, p.rightBranch) ≠ (q.leftBranch, q.rightBranch) ∧
          Disjoint p.middle.interior q.middle.interior) ∧
      s.card ≤ (3^(ell+1) * (C ell + (ell-1)*middleCollision C ell)) * t.card := by
  obtain ⟨c, hc⟩ := exists_rainbow hell s
  let r := s.filter (Rainbow c)
  have hkey (p : FPath G (ell+2)) (_hp : p ∈ r) :
      (r.filter (fun q => (q.leftBranch, q.rightBranch) = (p.leftBranch, p.rightBranch))).card ≤ C ell := by
    apply clean_key_bound C hell u v p.leftBranch p.rightBranch
    intro q hq
    have hqr := (mem_filter.mp hq).1
    have hqs := (mem_filter.mp hqr).1
    exact ⟨(hs q hqs).1, (hs q hqs).2.1, (hs q hqs).2.2,
      congrArg Prod.fst (mem_filter.mp hq).2, congrArg Prod.snd (mem_filter.mp hq).2⟩
  have hM (w : V) : (r.filter (fun p => w ∈ p.middle.interior)).card ≤ middleCollision C ell := by
    apply clean_middle_vertex_bound C u v w r
    intro p hp
    exact hs p (mem_filter.mp hp).1
  obtain ⟨t, htr, hpair, hcard⟩ := keyed_support_packing r
    (fun p => (p.leftBranch, p.rightBranch)) (fun p => p.middle.interior)
    (C ell) (ell-1) (middleCollision C ell) hkey
    (fun p _ => le_of_eq p.middle.card_interior) hM
  refine ⟨c, t, fun p hp => (mem_filter.mp (htr hp)).1,
    fun p hp => (mem_filter.mp (htr hp)).2, hpair, ?_⟩
  exact hc.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left (3^(ell+1)) hcard)

end FPath
end Erdos571.Upper
