import Submission.Frame

/-! Four equidistant heads at each label of an exact frame. The finite checks
below concern only labels; all distance equalities follow from the frame equations. -/

namespace Polygon97

noncomputable section
namespace StarProof

/- Similarities in the `(1, i√3)` basis. -/

private theorem cmul_comm (a b : Pt) : cmul a b = cmul b a := by
  apply Prod.ext <;> dsimp [cmul] <;> ring

private theorem cmul_one (a : Pt) : cmul a (1, 0) = a := by
  apply Prod.ext <;> simp [cmul]

private theorem norm2_cmul (s a : Pt) : norm2 (cmul s a) = norm2 s * norm2 a := by
  dsimp [norm2, cmul]
  ring

private theorem d2_cmul (s a b : Pt) : d2 (cmul s a) (cmul s b) = norm2 s * d2 a b := by
  dsimp [d2, cmul, norm2]
  ring

private theorem rot_cmul (r : Fin 3) (s a : Pt) : rot r (cmul s a) = cmul s (rot r a) := by
  fin_cases r <;> apply Prod.ext <;> norm_num [rot, cmul, Fin.ext_iff] <;> ring

private theorem d2_rot_cmul (s a b : Pt) (r : Fin 3) :
    d2 (cmul s a) (rot r (cmul s b)) = norm2 s * d2 a (rot r b) := by
  rw [rot_cmul, d2_cmul]

private theorem scale_eq (s : Pt) {a b c : Pt} {r t : Fin 3}
    (h : d2 a (rot r b) = d2 a (rot t c)) :
    d2 (cmul s a) (rot r (cmul s b)) = d2 (cmul s a) (rot t (cmul s c)) := by
  rw [d2_rot_cmul, d2_rot_cmul, h]

private theorem scale_hit (s : Pt) {a b : Pt} {r : Fin 3}
    (h : d2 a (rot r b) = 3 * norm2 a) :
    d2 (cmul s a) (rot r (cmul s b)) = 3 * norm2 (cmul s a) := by
  rw [d2_rot_cmul, h, norm2_cmul]
  ring

private theorem d2_mate (p : Pt) (r : Fin 3) (hr : r ≠ 0) : d2 p (rot r p) = 3 * norm2 p := by
  fin_cases r <;> norm_num [rot, d2, norm2, Fin.ext_iff] at * <;> ring

/-- The cross-wing brace can equally be read from the opposite pin. -/
private theorem brace_swap (p u : Pt) : d2 p (rot 2 (cj u)) = d2 u (rot 2 (cj p)) := by
  norm_num [rot, cj, d2, Fin.ext_iff]
  ring

private theorem d2_rot (r : Fin 3) (a b : Pt) : d2 (rot r a) (rot r b) = d2 a b := by
  fin_cases r <;> norm_num [rot, d2, Fin.ext_iff] <;> ring

private theorem d2_cj (a b : Pt) : d2 (cj a) (cj b) = d2 a b := by
  dsimp [cj, d2]
  ring

private theorem rot_comp (r t : Fin 3) (p : Pt) : rot r (rot t p) = rot (r + t) p := by
  fin_cases r <;> fin_cases t <;> apply Prod.ext <;> norm_num [rot, Fin.add_def, Fin.ext_iff] <;> ring

private theorem cj_rot (t : Fin 3) (p : Pt) : cj (rot t p) = rot (-t) (cj p) := by
  fin_cases t <;> apply Prod.ext <;> norm_num [cj, rot, Fin.neg_def, Fin.ext_iff] <;> ring

/- Stars in the unrotated, unreflected wing. -/

private def base (j : Fin 7) (i : Fin 8) : Label := (j, i, false, 0)

private def Star (g : Fin 8 → Pt) (q : Fin 7 → Pt) (a : Label) : Prop :=
  ∃ f : Fin 4 → Label, Function.Injective f ∧ (∀ k, f k ≠ a) ∧
    ∀ k, d2 (site g q a) (site g q (f k)) = d2 (site g q a) (site g q (f 0))

private def GoodHeads (a : Label) (f : Fin 4 → Label) : Prop :=
  Function.Injective f ∧ ∀ k, f k ≠ a

private def rootIdx (h : Fin 2) : Fin 8 := ⟨h.val, by omega⟩

private def child (h : Fin 2) (k : Fin 3) : Fin 6 := ⟨3 * h.val + k.val, by omega⟩

private theorem child_info : ∀ (h : Fin 2) (k : Fin 3),
    parent (child h k) = rootIdx h ∧ other (child h k) = other (child h 0) := by decide +kernel

/-- At a root: the other root and the three children, in their prescribed turns. -/
private def rootHeads (j : Fin 7) (h : Fin 2) : Fin 4 → Label :=
  Fin.cases (j, other (child h 0), false, 1) fun k =>
    (j, leafIdx (child h k), false, turn (child h k))

private theorem root_labels : ∀ (j : Fin 7) (h : Fin 2),
    GoodHeads (base j (rootIdx h)) (rootHeads j h) := by
  unfold GoodHeads Function.Injective
  decide +kernel

private theorem root_star (g : Fin 8 → Pt) (q : Fin 7 → Pt) (he : Exact g q)
    (j : Fin 7) (h : Fin 2) : Star g q (base j (rootIdx h)) := by
  refine ⟨rootHeads j h, (root_labels j h).1, (root_labels j h).2, ?_⟩
  intro k
  cases k using Fin.cases with
  | zero => rfl
  | succ k =>
    have e := he.root (child h k)
    rw [(child_info h k).1, (child_info h k).2] at e
    exact scale_eq (q j) e

/-- At a leaf: its two triangle mates, its block parent, and a frame-dependent head. -/
private def leafHeads (j : Fin 7) (l : Fin 6) (last : Label) : Fin 4 → Label :=
  ![(j, leafIdx l, false, 1), (j, leafIdx l, false, 2), (j, parent l, false, 1), last]

private def prevHead (t l : Fin 6) : Label := (t.castSucc, leafIdx l, false, 1)
private def braceHead (t : Fin 6) : Label := (t.succ, 0, true, 2)

private theorem prev_labels : ∀ t l : Fin 6,
    GoodHeads (base t.succ (leafIdx l)) (leafHeads t.succ l (prevHead t l)) := by
  unfold GoodHeads Function.Injective
  decide +kernel

private theorem brace_labels : ∀ t : Fin 6,
    GoodHeads (base 0 (leafIdx (word t))) (leafHeads 0 (word t) (braceHead t)) := by
  unfold GoodHeads Function.Injective
  decide +kernel

private theorem leaf_star (g : Fin 8 → Pt) (q : Fin 7 → Pt) (he : Exact g q)
    (j : Fin 7) (l : Fin 6) (last : Label)
    (hl : GoodHeads (base j (leafIdx l)) (leafHeads j l last))
    (hd : d2 (site g q (base j (leafIdx l))) (site g q last) =
      3 * norm2 (cmul (q j) (g (leafIdx l)))) : Star g q (base j (leafIdx l)) := by
  have hs : ∀ k, d2 (site g q (base j (leafIdx l))) (site g q (leafHeads j l last k)) =
      3 * norm2 (cmul (q j) (g (leafIdx l))) := by
    intro k
    fin_cases k
    · exact d2_mate _ 1 (by decide)
    · exact d2_mate _ 2 (by decide)
    · exact scale_hit (q j) (he.leaf l)
    · exact hd
  exact ⟨leafHeads j l last, hl.1, hl.2, fun k => (hs k).trans (hs 0).symm⟩

private theorem prev_star (g : Fin 8 → Pt) (q : Fin 7 → Pt) (he : Exact g q)
    (t l : Fin 6) : Star g q (base t.succ (leafIdx l)) := by
  apply leaf_star g q he t.succ l (prevHead t l) (prev_labels t l)
  have h := scale_hit (g (leafIdx l)) (he.prev t)
  rw [cmul_comm (g (leafIdx l)) (q t.succ), cmul_comm (g (leafIdx l)) (q t.castSucc)] at h
  exact h

private theorem brace_star (g : Fin 8 → Pt) (q : Fin 7 → Pt) (he : Exact g q)
    (t : Fin 6) : Star g q (base 0 (leafIdx (word t))) := by
  apply leaf_star g q he 0 (word t) (braceHead t) (brace_labels t)
  let p := cmul (q 0) (g (leafIdx (word t)))
  change d2 p (rot 2 (cj (cmul (q t.succ) (g 0)))) = 3 * norm2 p
  rw [he.gzero, cmul_one]
  exact (brace_swap p (q t.succ)).trans (he.brace t)

private theorem index_cover : ∀ i : Fin 8,
    (∃ h : Fin 2, i = rootIdx h) ∨ ∃ t : Fin 6, i = leafIdx (word t) := by decide +kernel

private theorem direct_star (g : Fin 8 → Pt) (q : Fin 7 → Pt) (he : Exact g q)
    (j : Fin 7) (i : Fin 8) : Star g q (base j i) := by
  rcases index_cover i with ⟨h, rfl⟩ | ⟨t, rfl⟩
  · exact root_star g q he j h
  · cases j using Fin.cases with
    | zero => exact brace_star g q he t
    | succ k => exact prev_star g q he k (word t)

/- Rotate/reflect a whole star. Only the six orientation tags change; the
frame and block indices are untouched. -/

private def motion (c : Bool) (r : Fin 3) (p : Pt) : Pt := rot r (if c then cj p else p)

private theorem motion_dist (c : Bool) (r : Fin 3) (a b : Pt) :
    d2 (motion c r a) (motion c r b) = d2 a b := by
  cases c <;> simp [motion, d2_rot, d2_cj]

private def composeDir (c : Bool) (r : Fin 3) (s : Bool × Fin 3) : Bool × Fin 3 :=
  (c.xor s.1, if c then r - s.2 else r + s.2)

private def lift (c : Bool) (r : Fin 3) (a : Label) : Label := (a.1, a.2.1, composeDir c r a.2.2)

private theorem dir_injective : ∀ (c : Bool) (r : Fin 3), Function.Injective (composeDir c r) := by
  unfold Function.Injective
  decide +kernel

private theorem lift_injective (c : Bool) (r : Fin 3) : Function.Injective (lift c r) := by
  rintro ⟨j, i, d⟩ ⟨k, l, t⟩ h
  simp only [lift, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1, dir_injective c r h.2.2⟩

private theorem lift_base (j : Fin 7) (i : Fin 8) (c : Bool) (r : Fin 3) :
    lift c r (base j i) = (j, i, c, r) := by
  cases c <;> simp [lift, base, composeDir]

private theorem lifted_site (g : Fin 8 → Pt) (q : Fin 7 → Pt) (c : Bool) (r : Fin 3) (b : Label) :
    site g q (lift c r b) = motion c r (site g q b) := by
  have cc (p : Pt) : cj (cj p) = p := by simp [cj]
  rcases b with ⟨j, i, d, t⟩
  cases c <;> cases d <;> simp [lift, composeDir, site, motion, rot_comp, cj_rot, cc, sub_eq_add_neg]

private theorem lift_star (g : Fin 8 → Pt) (q : Fin 7 → Pt) (c : Bool) (r : Fin 3) {a : Label}
    (ha : Star g q a) : Star g q (lift c r a) := by
  obtain ⟨f, hf, hne, hd⟩ := ha
  refine ⟨lift c r ∘ f, (lift_injective c r).comp hf, fun k h => hne k (lift_injective c r h), ?_⟩
  intro k
  simpa only [Function.comp_apply, lifted_site, motion_dist] using hd k

end StarProof

open StarProof in
/-- Every frame label has four distinct other labels at the same squared distance. -/
theorem frameStars (g : Fin 8 → Pt) (q : Fin 7 → Pt) (he : Exact g q) (a : Label) :
    ∃ f : Fin 4 → Label, Function.Injective f ∧ (∀ k, f k ≠ a) ∧
      ∀ k, d2 (site g q a) (site g q (f k)) = d2 (site g q a) (site g q (f 0)) := by
  rcases a with ⟨j, i, c, r⟩
  change Star g q (j, i, c, r)
  simpa only [lift_base] using lift_star g q c r (direct_star g q he j i)

end
end Polygon97
