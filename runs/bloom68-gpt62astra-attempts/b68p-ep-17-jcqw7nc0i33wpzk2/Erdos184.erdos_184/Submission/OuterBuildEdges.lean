import Submission.OuterBuildPairing

/-!
# The real exterior edge ledger, before contraction

Remove the shell and the two legs of every triple. The remaining real edges
are unchanged exterior edges, exceptional crossings, and residual crossings.
-/

namespace EG184.OuterBuild
noncomputable section
variable (g : Region)

abbrev shell := between g.F g.W g.Z

theorem outside_info {b : ℕ} (hb : b ∈ g.X) : b ∈ g.S ∧ b ∉ g.W ∧ b ∉ g.Z := by
  simpa [Region.X, not_or] using hb

theorem mem_inner {x b : ℕ} : ed x b ∈ g.inner ↔ ed x b ∈ g.F ∧ x ∈ g.W ∧ b ∈ g.W := by
  simp only [Region.inner, inside, Finset.mem_filter, ed, Sym2.ball]

theorem shell_sub : shell g ⊆ g.outer := by
  classical
  intro e he
  obtain ⟨hF, _, z, hz, hze⟩ := Finset.mem_filter.mp he
  refine Finset.mem_sdiff.mpr ⟨hF, fun hin => ?_⟩
  exact (Finset.mem_sdiff.mp (g.core.Z_sub hz)).2 ((Finset.mem_filter.mp hin).2 z hze)

/-- A crossing at `x ∈ W` that doesn't go to the shell goes to `X`. -/
theorem off_shell_iff {x b : ℕ} (hx : x ∈ g.W) :
    ed x b ∈ g.outer \ shell g ↔ ed x b ∈ g.F ∧ b ∈ g.X := by
  constructor
  · intro h
    obtain ⟨hout, hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hF, hi⟩ := Finset.mem_sdiff.mp hout
    refine ⟨hF, Finset.mem_sdiff.mpr ⟨(g.valid _ hF).2 b (Sym2.mem_mk_right ..), ?_⟩⟩
    intro h
    rcases Finset.mem_union.mp h with hb | hb
    · exact hi ((mem_inner g).mpr ⟨hF, hx, hb⟩)
    · exact hn (Finset.mem_filter.mpr ⟨hF, ⟨x, hx, Sym2.mem_mk_left ..⟩, ⟨b, hb, Sym2.mem_mk_right ..⟩⟩)
  · rintro ⟨hF, hb⟩
    obtain ⟨_, hbw, hbz⟩ := outside_info g hb
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hF, fun h => hbw ((mem_inner g).mp h).2.2⟩, ?_⟩
    intro h
    obtain ⟨_, _, z, hz, hze⟩ := Finset.mem_filter.mp h
    rcases Sym2.mem_iff.mp hze with rfl | rfl
    · exact (Finset.mem_sdiff.mp (g.core.Z_sub hz)).2 hx
    · exact hbz hz

def legs (t : Trip) : Finset Edge := {ed t.x t.b, ed t.y t.b}

theorem mem_legs {t : Trip} {e : Edge} : e ∈ legs t ↔ ∃ w, Uses (t.x,t.y) w ∧ ed w t.b = e := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, (Finset.mem_singleton.mp h).symm⟩
  · rintro ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl <;> simp [legs]

theorem use_in_W {t : Trip} (ht : t ∈ triples g) {v : ℕ} (hv : Uses (t.x,t.y) v) : v ∈ g.W := by
  obtain ⟨⟨U,hU,hu⟩, _⟩ := triple_use g ht hv
  exact (Finset.mem_sdiff.mp (g.cls.class_sub hU hu)).1

/-- An edge determines its `W` end and its exterior center unambiguously. -/
theorem crossing_eq {w b v c : ℕ} (hw : w ∈ g.W) (hc : c ∉ g.W) (he : ed w b = ed v c) :
    w = v ∧ b = c := by
  rcases Sym2.eq_iff.mp he with h | ⟨rfl, _⟩
  · exact h
  · exact (hc hw).elim

theorem legs_disjoint : (triples g : Set Trip).PairwiseDisjoint legs := by
  intro t ht r hr hne
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨w, hw, rfl⟩ := mem_legs.mp he
  obtain ⟨v, hv, eq⟩ := mem_legs.mp hf
  obtain ⟨rfl, hb⟩ := crossing_eq g (use_in_W g hr hv) (outside_info g ((mem_triples g).mp ht).1).2.1 eq
  exact hne (triple_unique g ht hr hb.symm hw hv)

theorem legs_val {t : Trip} (ht : t ∈ triples g) : (legs t).val = t.edges := by
  obtain ⟨_, _, _, _, _, _, _, hxy⟩ := triple_info g ht
  have h : ed t.x t.b ∉ ({ed t.y t.b} : Finset Edge) := by
    intro he; exact hxy (Sym2.congr_left.mp (Finset.mem_singleton.mp he))
  rw [legs, Finset.insert_val_of_notMem h, show ed t.y t.b = ed t.b t.y from Sym2.eq_swap]
  rfl

def used := (triples g).biUnion legs

theorem sum_legs : (∑ t ∈ triples g, t.edges) = (used g).val := by
  rw [← Finset.sum_multiset_singleton (used g), used, Finset.sum_biUnion (legs_disjoint g)]
  exact Finset.sum_congr rfl fun t ht => (legs_val g ht).symm.trans (Finset.sum_multiset_singleton _).symm

theorem used_sub : used g ⊆ g.outer \ shell g := by
  intro e he
  obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨w, hw, rfl⟩ := mem_legs.mp he
  obtain ⟨_, hn⟩ := triple_use g ht hw
  exact (off_shell_iff g (use_in_W g ht hw)).mpr ⟨(Finset.mem_filter.mp hn).2, (Finset.mem_filter.mp hn).1⟩

/-- The actual edges from which the simple quotient is built. -/
def actual := (g.outer \ shell g) \ used g

theorem actual_sub_outer : actual g ⊆ g.outer := Finset.sdiff_subset.trans Finset.sdiff_subset

theorem actual_sub : actual g ⊆ g.F := (actual_sub_outer g).trans Finset.sdiff_subset

theorem actual_account : (actual g).val + (∑ t ∈ triples g, t.edges) + (shell g).val = g.outer.val := by
  rw [sum_legs, actual, Finset.sdiff_val, Multiset.sub_add_cancel (Finset.val_le_iff.mpr (used_sub g)),
    Finset.sdiff_val, Multiset.sub_add_cancel (Finset.val_le_iff.mpr (shell_sub g))]

theorem used_crossing {x b : ℕ} (hx : x ∈ g.W) (hb : b ∈ g.X) : ed x b ∈ used g ↔
    ∃ t ∈ triples g, t.b = b ∧ Uses (t.x,t.y) x := by
  constructor
  · intro he
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp he
    obtain ⟨v, hv, eq⟩ := mem_legs.mp h
    obtain ⟨rfl, htb⟩ := crossing_eq g (use_in_W g ht hv) (outside_info g hb).2.1 eq
    exact ⟨t, ht, htb, hv⟩
  · rintro ⟨t, ht, rfl, hx'⟩
    exact Finset.mem_biUnion.mpr ⟨t, ht, mem_legs.mpr ⟨_, hx', rfl⟩⟩

theorem used_class_iff {x b : ℕ} {U : Finset ℕ} (hU : U ∈ g.us) (hx : x ∈ U) (hb : b ∈ g.X) :
    ed x b ∈ used g ↔ ∃ q ∈ pairs (neighbors g b U), Uses q x := by
  rw [used_crossing g (Finset.mem_sdiff.mp (g.cls.class_sub hU hx)).1 hb]
  constructor
  · rintro ⟨t, ht, rfl, hv⟩
    obtain ⟨_, V, hV, hq⟩ := (mem_triples g).mp ht
    have hm := ((mem_neighbors g).mp (used_mem (neighbors_nodup g ..) hq hv)).1
    have : U = V := (g.part_eq hU hx).symm.trans (g.part_eq hV hm)
    subst V
    exact ⟨_, hq, hv⟩
  · rintro ⟨q, hq, hv⟩
    exact ⟨(q.1, b, q.2), (mem_triples g).mpr ⟨hb, U, hU, hq⟩, rfl, hv⟩

/-- At a class the remaining crossings are *exactly* the residual ports. -/
theorem actual_class_iff {x b : ℕ} {U : Finset ℕ} (hU : U ∈ g.us) (hx : x ∈ U) :
    ed x b ∈ actual g ↔ b ∈ g.X ∧ residue (neighbors g b U) = some x := by
  have hw := (Finset.mem_sdiff.mp (g.cls.class_sub hU hx)).1
  constructor
  · intro h
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hF, hb⟩ := (off_shell_iff g hw).mp he
    refine ⟨hb, (covered _ _ ((mem_neighbors g).mpr ⟨hx, ?_⟩)).resolve_right
      (fun h => hn ((used_class_iff g hU hx hb).mpr h))⟩
    rwa [show ed b x = ed x b from Sym2.eq_swap]
  · rintro ⟨hb, hr⟩
    have hF := ((mem_neighbors g).mp (residue_mem _ hr)).2
    rw [show ed b x = ed x b from Sym2.eq_swap] at hF
    refine Finset.mem_sdiff.mpr ⟨(off_shell_iff g hw).mpr ⟨hF, hb⟩, ?_⟩
    intro he
    obtain ⟨q, hq, hv⟩ := (used_class_iff g hU hx hb).mp he
    exact residue_unused _ (neighbors_nodup g ..) hr q hq hv

/-- The exceptional vertices are literal: all their crossings to `X` remain. -/
theorem actual_exception_iff {x b : ℕ} (hx : x ∈ g.T) :
    ed x b ∈ actual g ↔ ed x b ∈ g.F ∧ b ∈ g.X := by
  have hw := g.cls.T_sub hx
  constructor
  · exact fun h => (off_shell_iff g hw).mp (Finset.mem_sdiff.mp h).1
  · intro ⟨hF, hb⟩
    refine Finset.mem_sdiff.mpr ⟨(off_shell_iff g hw).mpr ⟨hF, hb⟩, ?_⟩
    intro h
    obtain ⟨t, ht, _, hv⟩ := (used_crossing g hw hb).mp h
    obtain ⟨⟨U,hU,hu⟩, _⟩ := triple_use g ht hv
    exact (Finset.mem_sdiff.mp (g.cls.class_sub hU hu)).2 hx

/-- Outside `W` not a single original edge is removed. -/
theorem actual_outside_iff {x y : ℕ} (hx : x ∉ g.W) (hy : y ∉ g.W) :
    ed x y ∈ actual g ↔ ed x y ∈ g.F := by
  refine ⟨fun he => actual_sub g he, fun he => ?_⟩
  have hnot (w : ℕ) (hw : w ∈ g.W) : w ∉ ed x y := by
    intro h; rcases Sym2.mem_iff.mp h with rfl | rfl <;> contradiction
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he, fun h => hx ((mem_inner g).mp h).2.1⟩, ?_⟩, ?_⟩
  · intro h
    obtain ⟨_, ⟨w,hw,hwe⟩, _⟩ := Finset.mem_filter.mp h
    exact hnot w hw hwe
  · intro h
    obtain ⟨t, ht, hl⟩ := Finset.mem_biUnion.mp h
    obtain ⟨w, hw, eq⟩ := mem_legs.mp hl
    exact hnot w (use_in_W g ht hw) (eq ▸ Sym2.mem_mk_left ..)

end
end EG184.OuterBuild
