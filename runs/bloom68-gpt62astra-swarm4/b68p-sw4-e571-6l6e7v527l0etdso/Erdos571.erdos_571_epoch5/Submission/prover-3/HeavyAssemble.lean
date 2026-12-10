import Submission.HeavyPrefix

/-! # Assembling private routes and embedded prefixes into an anchored grid -/

namespace Erdos571.Heavy

open Function Finset

private theorem inside_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {x y v : V}
    (r : Route G k x y) : v ∈ r.inside ↔
      ∃ t : Fin (k + 1), t ≠ 0 ∧ t ≠ Fin.last k ∧ r.p t = v := by
  classical
  simp [Route.inside, and_assoc]

/-- Follow `r` and then run the embedded prefix backwards. The non-leaf prefix vertices
are exactly the vertices that this splice adds to the interior. -/
private theorem splice_prefix {V : Type*} {G : SimpleGraph V} {h m s j : ℕ} (hj : 1 ≤ j)
    (p : Pref h m s ↪ V) (i : Fin s) (b : Fin m) {x : V}
    (r : Route G j x (preSeq p i b (Fin.last h))) (hs : Steps G (preSeq p i b))
    (hx : ∀ a, x ≠ p a) (hr : ∀ a, p a ∉ r.inside) :
    ∃ R : Route G (j + h) x (p (.inr (.inl b))), ∀ v,
      v ∈ R.inside ↔ v ∈ r.inside ∨ ∃ l : Fin h, p (.inr (.inr (i, b, l))) = v := by
  let f : Fin (j + h + 1) → V :=
    Fin.append (m := j) (n := h + 1) (fun t => r.p t.castSucc) (fun t => preSeq p i b t.rev)
  have back (t : Fin (h + 1)) : f (Fin.natAdd j t) = preSeq p i b t.rev :=
    Fin.append_right _ _ t
  let start (t : Fin (j + 1)) : Fin (j + h + 1) := Fin.castLE (by omega) t
  -- At position j the right piece supplies exactly r's last vertex.
  have front (t : Fin (j + 1)) : f (start t) = r.p t := by
    refine Fin.lastCases ?_ (fun k => ?_) t
    · change f (Fin.natAdd j (0 : Fin (h + 1))) = r.p (Fin.last j)
      rw [back, Fin.rev_zero, r.lst]
    · exact Fin.append_left _ _ k
  have steps : Steps G f := by
    intro t
    refine Fin.addCases (m := j) (n := h) (fun a => ?_) (fun a => ?_) t
    · change G.Adj (f (start a.castSucc)) (f (start a.succ))
      rw [front, front]
      exact r.steps a
    · change G.Adj (f (Fin.natAdd j a.castSucc)) (f (Fin.natAdd j a.succ))
      rw [back, back, Fin.rev_castSucc, Fin.rev_succ]
      exact (hs a.rev).symm
  have inj : Injective f := by
    refine Fin.append_injective_iff.mpr ⟨r.inj.comp (Fin.castSucc_injective _),
      (preSeq_injective p.injective i b).comp Fin.rev_injective, fun a k => ?_⟩
    rw [preSeq_apply (⇑p) i b k.rev]
    intro he
    by_cases ha : a.castSucc = 0
    · exact hx _ (by simpa only [ha, r.fst] using he)
    · exact hr _ ((inside_iff r).2 ⟨a.castSucc, ha, a.castSucc_ne_last, he⟩)
  let R : Route G (j + h) x (p (.inr (.inl b))) :=
    { p := f
      fst := (front 0).trans r.fst
      lst := (back (Fin.last h)).trans (by simp [preSeq])
      steps := steps
      inj := inj }
  refine ⟨R, fun v => ?_⟩
  rw [inside_iff R]
  constructor
  · rintro ⟨t, h0, hlast, htv⟩
    change f t = v at htv
    cases t using Fin.addCases (m := j) (n := h + 1) with
    | left a =>
      exact Or.inl ((inside_iff r).2 ⟨a.castSucc,
        fun he => h0 (congrArg start he), a.castSucc_ne_last,
        (front a.castSucc).symm.trans htv⟩)
    | right k =>
      have hk : k.rev ≠ 0 := Fin.rev_ne_iff.mpr (by
        rw [Fin.rev_zero]; exact fun he => hlast (he ▸ Fin.natAdd_last))
      obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hk
      exact Or.inr ⟨l, by simpa only [back, ← hl, preSeq, Fin.cons_succ] using htv⟩
  · rintro (hv | ⟨l, rfl⟩)
    · obtain ⟨t, h0, hlast, htv⟩ := (inside_iff r).1 hv
      refine ⟨start t, fun he => h0 (Fin.castLE_injective _ he), ?_, (front t).trans htv⟩
      have ht : t.val ≠ j := Fin.val_ne_iff.mpr hlast
      exact Fin.ne_of_val_ne (show t.val ≠ j + h by omega)
    · refine ⟨Fin.natAdd j l.succ.rev, ?_, ?_, (back l.succ.rev).trans (by simp [preSeq])⟩
      · apply Fin.ne_of_val_ne
        simp only [Fin.val_natAdd, Fin.val_zero]
        omega
      · intro he
        have hk : l.succ.rev = Fin.last h := Fin.natAdd_injective _ _ he
        exact l.succ_ne_zero (by simpa using congrArg Fin.rev hk)

/-- Assemble the anchored grid: the left star uses `w` and the selected rows, and the
right star uses the prefix root and the selected columns. -/
theorem grid_of_routes {V : Type*} [DecidableEq V] {G : SimpleGraph V} {h m s j : ℕ}
    (hj : 1 ≤ j) (p : Pref h m s ↪ V) (w : V) (hpw : ∀ a, p a ≠ w)
    (hpstar : ∀ b, G.Adj (p (.inl ())) (p (.inr (.inl b))))
    (hpstep : ∀ i b, Steps G (preSeq p i b)) (xs : Fin s ↪ V) (cols : Fin s ↪ Fin m)
    (hxw : ∀ i, xs i ≠ w) (hxp : ∀ i a, xs i ≠ p a) (hxadj : ∀ i, G.Adj w (xs i))
    (rr : ∀ e : Fin s × Fin s, Route G j (xs e.1) (preSeq p e.1 (cols e.2) (Fin.last h)))
    (hrw : ∀ e, w ∉ (rr e).inside) (hrp : ∀ e a, p a ∉ (rr e).inside)
    (hrx : ∀ e i, xs i ∉ (rr e).inside)
    (hrsep : Pairwise fun e e' => Disjoint (rr e).inside (rr e').inside) :
    Nonempty (AnchoredGrid G (j + h) s) := by
  classical
  let label : Base s → V
    | .inl false => w
    | .inl true => p (.inl ())
    | .inr (.inl i) => xs i
    | .inr (.inr b) => p (.inr (.inl (cols b)))
  have hinj : Injective label := by
    rintro (a | i | b) (a' | i' | b') <;> (try cases a) <;> (try cases a') <;>
      simp [label, hpw, hxw, hxp, fun u => (hpw u).symm, fun k => (hxw k).symm,
        fun k u => (hxp k u).symm]
  choose path hinside using fun e : Fin s × Fin s =>
    splice_prefix hj p e.1 (cols e.2) (rr e) (hpstep _ _) (hxp _) (hrp e)
  refine ⟨{ base := ⟨label, hinj⟩
            aleft := hxadj
            aright := fun b => hpstar (cols b)
            route := path
            avoid := ?_
            separate := ?_ }⟩
  · intro e u hv
    rcases (hinside e _).1 hv with hr | ⟨l, he⟩
    · rcases u with a | i | b
      · cases a
        · exact hrw e hr
        · exact hrp e _ hr
      · exact hrx e i hr
      · exact hrp e _ hr
    · rcases u with a | i | b
      · cases a
        · exact hpw _ he
        · cases p.injective he
      · exact hxp i _ he.symm
      · cases p.injective he
  · intro e e' hne
    refine Finset.disjoint_left.mpr fun {v} hv hv' => ?_
    rcases (hinside e v).1 hv with hr | ⟨l, rfl⟩
    · rcases (hinside e' v).1 hv' with hr' | ⟨l', rfl⟩
      · exact Finset.disjoint_left.mp (hrsep hne) hr hr'
      · exact hrp e _ hr
    · rcases (hinside e' _).1 hv' with hr' | ⟨l', he⟩
      · exact hrp e' _ hr'
      · -- A private tail label determines both the row and the selected column.
        have ht := p.injective he.symm
        simp only [Sum.inr.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at ht
        exact hne (Prod.ext ht.1 ht.2.1)

end Erdos571.Heavy
