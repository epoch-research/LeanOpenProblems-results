import Submission.Erdos571.DualLargePoles

/-! Read the pole stars from mutually compatible halves. Two auxiliary
roles ensure that the argument also works for empty or singleton frames. -/
namespace E571Work.Dual.Large
open Function Finset
noncomputable section
open scoped Classical
variable {U E V M : Type} {s h : ℕ}

lemma side_along (H : Host V M) {k : ℕ} (p : Route V k) (hp : adjRoute H p) (i : Fin (k+1)) :
    H.side (p i) = if i.val%2=0 then H.side (p 0) else !(H.side (p 0)) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Bool.eq_not_of_ne (H.proper (hp i)).symm, ih]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases he : i.val%2=0
    · have ho : (i.val+1)%2 ≠ 0 := by omega
      simp [he, ho]
    · have ho : (i.val+1)%2 = 0 := by omega
      simp [he, ho]

variable [Fintype V]
lemma route_spec {H : Host V M} {k : ℕ} {p : Route V k} {x y : V} (hp : p ∈ routes H k x y) :
    adjRoute H p ∧ p 0 = x ∧ p (Fin.last k) = y := (mem_filter.mp hp).2

/-- All assertions about the reserved vertices and pole edges. The only
information retained about an unbuilt central edge is its rich supply. -/
structure Skeleton (F : Frame U E) (s : ℕ) (H : Host V M) (h : ℕ) where
  v : U ⊕ Bool → V
  inj : Injective v
  side : ∀ z, H.side (v z) = sideD F s (.inl z)
  adj : ∀ u, H.G.Adj (v (.inr (F.side u))) (v (.inl u))
  clean : Pairwise (fun u w ↦ Disjoint (H.marks (v (.inr (F.side u))) (v (.inl u)))
    (H.marks (v (.inr (F.side w))) (v (.inl w))))
  rich : ∀ e, Rich H (s+1) h (v (.inl (F.src e))) (v (.inl (F.dst e)))

lemma skeleton_of_halves (F : Frame U E) (H : Host V M) (hs : 1 ≤ s)
    {P Q : V} (p : U ⊕ Bool → Route V (s+1)) (hP : H.side P = true)
    (hm : ∀ i, p i ∈ routes H (s+1) P Q)
    (pw : Pairwise (fun i j ↦ compatible H (p i) (p j) ∧ Rich H (s+1) h (first (p i)) (penult (p j)))) :
    Nonempty (Skeleton F s H h) := by
  let pos (u : U) : Fin (s+2) := if F.side u then (Fin.last s).castSucc else 1
  let edge (u : U) : Fin (s+1) := if F.side u then Fin.last s else 0
  let old (u : U) := p (.inl u) (pos u)
  let pole (b : Bool) := if b then Q else P
  let v := Sum.elim old pole
  let : Nontrivial (U ⊕ Bool) := ⟨⟨.inr false, .inr true, by simp⟩⟩
  have good (i : U ⊕ Bool) : goodRoute H (p i) := by
    obtain ⟨j,hj⟩ := exists_ne i; exact (pw hj.symm).1.1
  have start (i : U ⊕ Bool) := (route_spec (hm i)).2.1
  have stop (i : U ⊕ Bool) := (route_spec (hm i)).2.2
  have inside (u : U) : pos u ≠ 0 ∧ pos u ≠ Fin.last (s+1) := by
    cases hu : F.side u <;> simp [pos, hu, Fin.ext_iff] <;> omega
  have oldInj : Injective old := by
    intro u w he; by_contra hn
    have hc := (pw (Sum.inl_injective.ne hn)).1
    rcases hc.2.2.1 (pos u) (pos w) he with h|h
    · exact (inside u).1 h.1
    · exact (inside u).2 h.1
  have hPQ : P ≠ Q := by
    let i : U ⊕ Bool := .inr false
    intro he; have e := (good i).2.1 ((start i).trans (he.trans (stop i).symm))
    have := congrArg Fin.val e; simp at this
  have hi : Injective v := by
    apply Sum.elim_injective.mpr; refine ⟨oldInj, ?_, ?_⟩
    · rintro (_|_) (_|_) he <;> simp_all [pole]
    · intro u b he; cases b
      · exact (inside u).1 ((good (.inl u)).2.1 (he.trans (start (.inl u)).symm))
      · exact (inside u).2 ((good (.inl u)).2.1 (he.trans (stop (.inl u)).symm))
  have color (i : U ⊕ Bool) (j : Fin (s+2)) : H.side (p i j) = decide (j.val%2=0) := by
    rw [side_along H _ (good i).1, start, hP]; split <;> simp_all
  have hQ : H.side Q = !decide (s%2=0) := by
    rw [← stop (.inr false), color, Fin.val_last]
    by_cases he : s%2=0
    · have ho : (s+1)%2 ≠ 0 := by omega
      simp [he, ho]
    · have ho : (s+1)%2 = 0 := by omega
      simp [he, ho]
  have labEq (u : U) : H.marks (pole (F.side u)) (old u) = lab H (p (.inl u)) (edge u) := by
    cases hu : F.side u <;> simp [lab, edge, pole, old, pos, hu, start, stop]
    apply H.symm
  refine ⟨⟨v, hi, ?_, ?_, ?_, ?_⟩⟩
  · rintro (u|b)
    · change H.side (p (.inl u) (pos u)) = (F.side u && decide (s%2=0))
      rw [color]; cases hu : F.side u <;> simp [pos, hu]
    · cases b <;> simp [v, pole, sideD, hP, hQ]
  · intro u; have ha := (good (.inl u)).1 (edge u)
    cases hu : F.side u
    · simpa [v, old, pole, pos, edge, hu, start] using ha
    · simpa [v, old, pole, pos, edge, hu, stop] using ha.symm
  · intro u w huw
    change Disjoint (H.marks (pole _) (old u)) (H.marks (pole _) (old w))
    rw [labEq, labEq]; exact (pw (Sum.inl_injective.ne huw)).1.2.2.2 _ _
  · intro e; have hne : F.src e ≠ F.dst e := by
      intro he; have := F.src_side e; rw [he, F.dst_side] at this; contradiction
    simpa [v, old, pos, F.src_side, F.dst_side] using (pw (Sum.inl_injective.ne hne)).2

end
end E571Work.Dual.Large
