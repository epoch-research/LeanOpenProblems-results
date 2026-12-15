import Submission.QSystem

/-!
# Locking on a lifted interval

Just inside the ends of a band of length greater than one, the labels
are opposite. If one end abuts an open interval of `E`, then the other
end is forced away from `E`, even for length exactly one.
-/

open Set Filter Topology
noncomputable section
namespace HN.Four.QInt

/-- A predicate holds throughout the open interval from `a` to `z`. -/
def Run (P : ℝ → Prop) (a z : ℝ) : Prop := ∀ t, a < t → t < z → P t

/-- The alternative to `E` in band `b`. -/
def Off (D : System) (b : Bool) (t : ℝ) : Prop := D.X b t ∧ ¬ D.E t

variable {P : ℝ → Prop} {D : System} {b : Bool} {a z c d t : ℝ}

lemma Run.shrink (h : Run P a z) (l : a ≤ c) (r : d ≤ z) : Run P c d :=
  fun u hu hu' => h u (l.trans_lt hu) (hu'.trans_le r)

lemma Run.near (h : Run P a z) (l : a < t) (r : t < z) : ∀ᶠ u in 𝓝 t, P u := by
  filter_upwards [Ioo_mem_nhds l r] with u hu
  exact h u hu.1 hu.2

lemma Run.after (h : Run P a z) (ha : a < z) : ∀ᶠ u in 𝓝[>] a, P u := by
  filter_upwards [Ioo_mem_nhdsGT ha] with u hu
  exact h u hu.1 hu.2

lemma Run.before (h : Run P a z) (ha : a < z) : ∀ᶠ u in 𝓝[<] z, P u := by
  filter_upwards [Ioo_mem_nhdsLT ha] with u hu
  exact h u hu.1 hu.2

lemma Run.shift (h : Run P a z) (hp : Function.Periodic P t) : Run P (a+t) (z+t) := by
  intro u hu hu'
  rw [← hp.sub_eq u]
  exact h _ (by linarith) (by linarith)

lemma Run.next (h : Run (D.X b) a z) : Run (D.X b) (a+3) (z+3) :=
  h.shift (D.axis b)

lemma Run.prev (h : Run (D.X b) a z) : Run (D.X b) (a-3) (z-3) :=
  h.shift (D.axis b).neg

lemma Run.right (h : Run D.E a z) : Run (fun u => ¬ D.E u) (a+1) (z+1) := by
  intro u hu hu'
  exact D.edge (u-1) u (.inl (by linarith)) (h.near (by linarith) (by linarith))

lemma Run.left (h : Run D.E a z) : Run (fun u => ¬ D.E u) (a-1) (z-1) := by
  intro u hu hu'
  exact D.edge (u+1) u (.inr rfl) (h.near (by linarith) (by linarith))

/-- One lift includes the information on the complementary arc up to the next copy. -/
structure Lift (D : System) (b : Bool) (a z : ℝ) : Prop where
  inside : Run (D.X b) a z
  outside : Run (fun u => ¬ D.X b u) z (a+3)

lemma exists_lift (D : System) (b : Bool) (c : ℝ) :
    ∃ a z : ℝ, a ∈ Ico c (c+3) ∧ Lift D b a z := by
  obtain ⟨l, p, _, _, hb⟩ := D.band b
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico (show (0:ℝ) < 3 by norm_num) l c
  rw [zsmul_eq_mul] at hn
  refine ⟨l + n*3, l+p + n*3, hn, ?_, ?_⟩
  · exact fun u hu hu' => (hb u).mpr ⟨n, hu, hu'⟩
  · intro u hu hu' h
    obtain ⟨m, hm, hm'⟩ := (hb u).mp h
    rcases le_or_gt m n with hmn | hmn
    · have : (m:ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    · have : (n:ℝ) + 1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
      linarith

/-- On the interval where we can step forward within the band, the label
is locally constant and hence constant. The step reverses the label. -/
lemma locked (h : Run (D.X b) a z) (hp : a+1 < z) :
    (Run D.E a (z-1) ∧ Run (Off D b) (a+1) z) ∨
    (Run (Off D b) a (z-1) ∧ Run D.E (a+1) z) := by
  have step (u : ℝ) (hu : u ∈ Ioo a (z-1)) :
      (D.E u ↔ ¬ D.E (u+1)) ∧ (∀ᶠ v in 𝓝 u, D.E v ↔ D.E u) := by
    obtain ⟨hl, hr⟩ := hu
    exact D.lock b u (u+1) (.inl rfl) (h _ hl (by linarith)) (h _ (by linarith) (by linarith))
  have hc : IsLocallyConstant (fun u : Ioo a (z-1) => D.E u) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    exact (continuous_subtype_val.continuousAt.eventually (step u u.property).2).mono
      fun _ hv => propext hv
  have : PreconnectedSpace (Ioo a (z-1)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr (show a < z-1 by linarith)
  have first (u : ℝ) (hu : u ∈ Ioo a (z-1)) : D.E u ↔ D.E x :=
    Iff.of_eq (hc.apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨x, hx⟩)
  have last (u : ℝ) (hl : a+1 < u) (hr : u < z) : D.E x ↔ ¬ D.E u := by
    have hu : u-1 ∈ Ioo a (z-1) := ⟨by linarith, by linarith⟩
    simpa only [sub_add_cancel] using (first _ hu).symm.trans (step _ hu).1
  by_cases he : D.E x
  · exact .inl ⟨fun u hl hr => (first u ⟨hl, hr⟩).mpr he,
      fun u hl hr => ⟨h u (by linarith) hr, (last u hl hr).mp he⟩⟩
  · exact .inr ⟨fun u hl hr => ⟨h u hl (by linarith), (first u ⟨hl, hr⟩).not.mpr he⟩,
      fun u hl hr => not_not.mp ((last u hl hr).not.mp he)⟩

lemma Lift.upper (x : Lift D b a z) : z ≤ a+2 := by
  by_contra! hz
  obtain ⟨u, hu, hu'⟩ := exists_between (show a+1 < z-1 by linarith)
  rcases locked x.inside (by linarith) with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact (hr u hu (by linarith)).2 (hl u (by linarith) hu')
  · exact (hl u (by linarith) hu').2 (hr u hu (by linarith))

/-- An `E` interval on the left forces `Off` just inside the right end.
For a long band the other choice in `locked` would cause a prohibited jump. -/
lemma force_end (h : Run (D.X b) a z) (hp : a+1 ≤ z) (g : Run D.E c a) (hg : c < a) :
    ∀ᶠ u in 𝓝[<] z, Off D b u := by
  rcases hp.eq_or_lt with rfl | hp
  · exact (h.before (by linarith)).and (g.right.before (by linarith))
  rcases locked h hp with k | k
  · exact k.2.before hp
  · have j : Jump D.E (D.X b) a := .inl ⟨g.before hg, k.1.after (by linarith)⟩
    exact ((D.swap b a (a+1) (.inl rfl) j).1 (h _ (by linarith) hp)).elim

lemma force_start (h : Run (D.X b) a z) (hp : a+1 ≤ z) (g : Run D.E z d) (hg : z < d) :
    ∀ᶠ u in 𝓝[>] a, Off D b u := by
  rcases hp.eq_or_lt with rfl | hp
  · have hn : Run (fun u => ¬ D.E u) a (d-1) := by simpa only [add_sub_cancel_right] using g.left
    exact (h.after (by linarith)).and (hn.after (by linarith))
  rcases locked h hp with k | k
  · have j : Jump D.E (D.X b) z := .inr ⟨g.after hg, k.2.before hp⟩
    exact ((D.swap b z (z-1) (.inr (by linarith)) j).1 (h _ (by linarith) (by linarith))).elim
  · exact k.1.after (by linarith)

end HN.Four.QInt
