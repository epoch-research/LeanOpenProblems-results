import Submission.Proof.HamTuckerCut

/-! # The starting coordinate hemispheres avoid the origin

Up to length `d`, every initial tuple in `ℝ^d` has a common strict positive
linear functional. Homogeneous cuts preserve precisely this certificate.
-/
namespace HamPartition
open Chain
noncomputable section
variable {d n : ℕ}

private def axis (d k : ℕ) : V d := fun i => if i.val = k then 1 else 0

def axesFlag (d : ℕ) : Flag (V d) Neg.neg := hemisphereFlag Neg.neg neg_neg (axis d)

private def Good (s : Tup (V d) n) := Sep s ∧ ∀ i (j : Fin d), n ≤ j.val → s i j = 0

private theorem good_neg (s : Tup (V d) n) (h : Good s) : Good (Neg.neg ∘ s) := by
  obtain ⟨⟨g,hg⟩,hz⟩ := h
  exact ⟨⟨-g, fun i => by simpa using hg i⟩, fun i j hj => by simp [hz i j hj]⟩

private theorem good_cone (s : Tup (V d) n) (h : Good s) (hn : n < d) :
    Good (Fin.cons (axis d n) s) := by
  obtain ⟨⟨g,hg⟩,hz⟩ := h
  let k : Fin d := ⟨n,hn⟩
  let g' : Form d := g + (1 - g (axis d n)) • LinearMap.proj k
  constructor
  · refine ⟨g', Fin.cases ?_ (fun i => ?_)⟩
    · simp [g', axis, k]
    · change 0 < g' (s i)
      simpa [g', hz i k (le_refl n)] using hg i
  · refine Fin.cases ?_ (fun i j hj => hz i j (by omega))
    intro j hj
    have : j.val ≠ n := by omega
    simp [axis, this]

theorem axesFlag_sep (hn : n ≤ d) : Carr Sep ((axesFlag d).chain n) := by
  suffices h : Carr Good (hemisphere Neg.neg (axis d) n) from h.mono (fun _ hg => hg.1)
  induction n with
  | zero => exact carr_gen ⟨⟨0,fun i => i.elim0⟩,fun i => i.elim0⟩
  | succ n ih =>
    have hold := ih (by omega)
    have push (c : C (V d) n) (hc : Carr Good c) : Carr Good (cone (axis d n) c) :=
      carr_map _ hc (fun s hs => by rw [extend_gen]; exact carr_gen (good_cone s hs (by omega)))
    cases n with
    | zero => exact push _ hold
    | succ n => exact push _ (carr_add hold (carr_map (vert Neg.neg _) hold (fun s hs => by
        rw [extend_gen]; exact carr_gen (good_neg s hs))))

end
end HamPartition
