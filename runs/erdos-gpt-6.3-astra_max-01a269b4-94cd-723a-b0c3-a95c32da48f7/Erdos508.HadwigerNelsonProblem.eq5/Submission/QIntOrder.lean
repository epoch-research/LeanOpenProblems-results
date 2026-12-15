import Submission.QIntCore

/-!
# Arranging the two bands

The complement of each band has length at least one. If a band were shorter
than one (possibly empty), there would be an open interval all of whose
integer translates miss the band. Part of a translate must then be a gap
between the bands. The edge rule excludes `E` on two intervals one unit
apart. The other band must be dense in each, contradicting the lock rule.
-/

open Set Filter Topology
noncomputable section
namespace HN.Four.QInt

variable {D : System} {b : Bool} {a z c d t : ℝ}

/-- Both bands are absent throughout the indicated interval. -/
def Gap (D : System) (a z : ℝ) : Prop :=
  Run (fun u => ¬ D.X false u ∧ ¬ D.X true u) a z

lemma gap (x : Run (fun u => ¬ D.X b u) a z) (y : Run (fun u => ¬ D.X (!b) u) a z) :
    Gap D a z := by
  cases b
  · exact fun u hl hr => ⟨x u hl hr, y u hl hr⟩
  · exact fun u hl hr => ⟨y u hl hr, x u hl hr⟩

lemma Gap.next (g : Gap D a z) : Gap D (a+3) (z+3) := by
  unfold Gap at *
  apply g.shift
  intro u
  simp only [D.axis false u, D.axis true u]

lemma Gap.fill (g : Gap D a z) : Run D.E a z := by
  unfold Gap at g
  exact fun u hl hr => D.defaultE u (g.near hl hr)

private lemma open_band (h : D.X b t) : ∀ᶠ u in 𝓝 t, D.X b u := by
  obtain ⟨l, p, _, _, hb⟩ := D.band b
  obtain ⟨n, hn⟩ := (hb t).mp h
  filter_upwards [isOpen_Ioo.mem_nhds hn] with u hu
  exact (hb u).mpr ⟨n, hu⟩

/-- Two intervals one unit apart cannot both avoid `E` and the same band.
In fact, any point of the other band in the first interval would exclude
that band on a neighborhood in the second, forcing `E` there. -/
private lemma no_pair (ha : a < z)
    (x : Run (fun u => ¬ D.X b u) a z) (x' : Run (fun u => ¬ D.X b u) (a+1) (z+1))
    (e : Run (fun u => ¬ D.E u) a z) (e' : Run (fun u => ¬ D.E u) (a+1) (z+1)) : False := by
  have y : Run (fun u => ¬ D.X (!b) u) a z := by
    intro t hl hr hy
    have h : ∀ᶠ u in 𝓝 (t+1), D.X (!b) (u-1) := by
      apply (show ContinuousAt (fun u : ℝ => u-1) (t+1) by fun_prop).eventually
      simpa only [add_sub_cancel_right] using open_band hy
    have hl' : a+1 < t+1 := by linarith
    have hr' : t+1 < z+1 := by linarith
    have hn : ∀ᶠ u in 𝓝 (t+1), ¬ D.X (!b) u := by
      filter_upwards [h, Ioo_mem_nhds hl' hr'] with u hu ⟨hul, hur⟩ hx
      have k := D.lock (!b) (u-1) u (.inl (by linarith)) hu hx
      exact e _ (by linarith) (by linarith) (k.1.mpr (e' u hul hur))
    refine e' (t+1) hl' hr' (D.defaultE _ ?_)
    have hn' := x'.near hl' hr'
    cases b
    · exact hn'.and hn
    · exact hn.and hn'
  obtain ⟨t, hl, hr⟩ := exists_between ha
  exact e t hl hr ((gap x y).fill t hl hr)

/-- For a short band the interval `(z,a+1)` and *all* integer translates
lie in its complement: three consecutive translates fit in `(z,a+3)`. -/
private lemma Lift.avoids (x : Lift D b a z) (n : ℤ) :
    Run (fun t => ¬ D.X b t) (z+n) (a+1+n) := by
  have h₀ : (0:ℝ) ≤ ↑(n%3) := by
    exact_mod_cast Int.emod_nonneg n (by decide : (3:ℤ) ≠ 0)
  have h₂ : (↑(n%3) : ℝ) ≤ 2 := by exact_mod_cast (show n%3 ≤ 2 by omega)
  have he : (n:ℝ) = ↑(n%3) + ↑(n/3)*3 := by exact_mod_cast (Int.emod_add_ediv_mul n 3).symm
  apply (x.outside.shift (((D.axis b).int_mul (n/3)).comp Not)).shrink <;> linarith

/-- Every band has length at least one; this also rules out empty bands. -/
lemma Lift.lower (x : Lift D b a z) (y : Lift D (!b) c d) : a+1 ≤ z := by
  by_contra! hs
  obtain ⟨n, ⟨hl, hr⟩, _⟩ :=
    existsUnique_add_zsmul_mem_Ico (show (0:ℝ) < 1 by norm_num) z d
  simp only [zsmul_eq_mul, mul_one] at hl hr
  let u : ℝ := min (a+1+n) (c+3)
  have hlt : z+n < u := lt_min (by linarith) (by linarith [y.upper])
  have hu : u ≤ a+1+n := min_le_left _ _
  have g : Gap D (z+n) u := gap ((x.avoids n).shrink le_rfl hu)
    (y.outside.shrink hl (min_le_right _ _))
  -- `E` holds in the gap and in its copy three steps later.
  refine no_pair (b := b) (show z+n+1 < u+1 by linarith) ?_ ?_ g.fill.right
    (g.next.fill.left.shrink (by linarith) (by linarith))
  · apply (x.avoids (n+1)).shrink <;> push_cast <;> linarith
  · apply (x.avoids (n+2)).shrink <;> push_cast <;> linarith

/-- The cyclic order is band `b`, middle gap, band `!b`, final gap.
The gaps are allowed to be empty. -/
structure Layout (D : System) (b : Bool) (a z c d : ℝ) : Prop where
  first : Run (D.X b) a z
  second : Run (D.X (!b)) c d
  len₁ : a+1 ≤ z
  len₂ : c+1 ≤ d
  mid : z ≤ c
  last : d ≤ a+3
  gap₁ : Gap D z c
  gap₂ : Gap D d (a+3)

lemma Layout.rotate (f : Layout D b a z c d) : Layout D (!b) c d (a+3) (z+3) := by
  refine ⟨f.second, ?_, f.len₂, ?_, f.last, ?_, f.gap₂, f.gap₁.next⟩
  · rw [Bool.not_not]
    exact f.first.next
  · linarith [f.len₁]
  · linarith [f.mid]

lemma exists_layout (D : System) : ∃ a z c d, Layout D false a z c d := by
  obtain ⟨a, z, _, x⟩ := exists_lift D false 0
  obtain ⟨c, d, ⟨hac, hca⟩, y⟩ := exists_lift D true a
  have hx := x.lower y
  have hy := y.lower x
  have hm : z ≤ c := by
    by_contra! h
    obtain ⟨u, hu, hu'⟩ := exists_between (lt_min h (show c < d by linarith))
    obtain ⟨huz, hud⟩ := lt_min_iff.mp hu'
    exact D.disjoint u (x.inside _ (hac.trans_lt hu) huz) (y.inside _ hu hud)
  have hl : d ≤ a+3 := by
    by_contra! h
    obtain ⟨u, hu, hu'⟩ := exists_between (lt_min h (show a+3 < z+3 by linarith))
    obtain ⟨hud, huz⟩ := lt_min_iff.mp hu'
    exact D.disjoint u (x.inside.next _ hu huz) (y.inside _ (hca.trans hu) hud)
  refine ⟨a, z, c, d, x.inside, y.inside, hx, hy, hm, hl, ?_, ?_⟩
  · have hprev : Run (fun u => ¬ D.X true u) (d-3) (c+3-3) :=
      y.outside.shift ((D.axis true).neg.comp Not)
    exact gap (x.outside.shrink le_rfl hca.le) (hprev.shrink (by linarith) (by linarith))
  · exact gap (x.outside.shrink (by linarith) le_rfl) (y.outside.shrink le_rfl (by linarith))

end HN.Four.QInt
