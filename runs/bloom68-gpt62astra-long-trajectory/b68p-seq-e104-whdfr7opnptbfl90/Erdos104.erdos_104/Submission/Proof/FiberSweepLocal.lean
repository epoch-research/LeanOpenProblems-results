import Submission.Proof.FiberSweepOrder

/-! Public local interfaces on the displaced polynomial. Disjoint active
labels at a surgery admit a word-to-word edit at cost proportional to the
number of actual locations. At a contact the actual full contact set is a
block of an incoming tape, not just a collection of equal scalar keys. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open List Finset Set Filter MvPolynomial
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
variable {G : Type*} [Fintype G]

/-- Geometry-to-script at a seam, with unrestricted incoming order between
strands. Exactly the center's issue pool appears in the bound. -/
theorem seam_script (F : P4) (b : ℝ → ℝ×ℝ) (y : G → ℝ → ℝ×ℝ) (cb : Continuous b) (cy : ∀ i, Continuous (y i))
    (t₀ : ℝ) (inj : Function.Injective (y · t₀)) (pos : ∀ i, 0<eval (frame (b t₀) (y i t₀).1 (y i t₀).2) (pderiv 3 F))
    (roots : ∀ᶠ t in 𝓝 t₀, ∀ i, eval (frame (b t) (y i t).1 (y i t).2) F=0)
    (lo hi R : ℝ) (E : Finset Point) (cover : ∀ u v, issues F lo hi (frame (b t₀) u v) → frame (b t₀) u v ∈ E)
    (quart : ∀ u v, eval (frame (b t₀) u v) F=0 → ¬(eval (frame (b t₀) u v) (jet 1 F)=0 ∧ eval (frame (b t₀) u v) (jet 2 F)=0 ∧ eval (frame (b t₀) u v) (jet 3 F)=0))
    (box : ∀ᶠ t in 𝓝 t₀, ∀ i j, ∀ u ∈ Set.Icc (y i t).1 (y j t).1, ∀ v, eval (frame (b t) u v) F=0 → v ∈ Set.Icc (-R) R) :
    ∃ U ∈ 𝓝 t₀, ∀ t ∈ U, ∀ s ∈ U, ∀ w : List G, w.Nodup → (∀ i, i ∈ w) → arcs F (b s) (y · s) ⊆ edges w →
      ∀ m : Movie G w, ∃ (v : List G) (out : Movie G v), v.Perm w ∧ arcs F (b t) (y · t) ⊆ edges v ∧ m.states ⊆ out.states ∧
        out.stats.starts=m.stats.starts ∧ out.stats.ends=m.stats.ends ∧ out.stats.swaps=m.stats.swaps ∧
        out.stats.seams ≤ m.stats.seams+36*(E.filter fun x => (x 0,x 1)=b t₀).card := by
  obtain ⟨U,hU,bill⟩ := seam_neighbors F b y cb cy t₀ inj pos roots lo hi R E cover quart box
  have pv (i : G) := (((pderiv 3 F).continuous_eval.comp (continuous_frame.comp (cb.prodMk ((cy i).fst.prodMk (cy i).snd)))).continuousAt (x := t₀)).eventually_const_lt (pos i)
  have sep (i j : G) : ∀ᶠ t in 𝓝 t₀, i≠j → y i t≠y j t := by
    by_cases h : i=j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    · exact (((cy i).prodMk (cy j)).continuousAt.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (inj.ne h))).mono fun _ h _ => h
  let V := {t ∈ U | (∀ i, eval (frame (b t) (y i t).1 (y i t).2) F=0) ∧ (∀ i, 0<eval (frame (b t) (y i t).1 (y i t).2) (pderiv 3 F)) ∧ Function.Injective (y · t)}
  have hV : V ∈ 𝓝 t₀ := by
    filter_upwards [hU,roots,eventually_all.mpr pv,eventually_all.mpr (fun i => eventually_all.mpr (sep i))] with t h a c e
    exact ⟨h,a,c,fun i j eq => by_contra fun ne => e i j ne eq⟩
  refine ⟨V,hV,?_⟩; intro t ht s hs w nd full compat m
  obtain ⟨v,out,per,ok,st,i,j,k,lim⟩ := compile_slice F (b t) (y · t) ht.2.2.2 ht.2.1 ht.2.2.1 w nd full m
  have cmp := (Finset.card_le_card (sdiff_subset_sdiff_right (arcs F (b t) (y · t)) compat)).trans (bill t ht.1 s hs.1)
  exact ⟨v,out,per,ok,st,i,j,k,by omega⟩

/-- Around a simple marked fiber with no surgery, membership of every
undirected label-strand is unchanged. The orientation between two colliding
labels is intentionally NOT required to be unchanged. -/
theorem contact_classes (F : P4) (b : ℝ → ℝ×ℝ) (y : G → ℝ → ℝ×ℝ) (cb : Continuous b) (cy : ∀ i, Continuous (y i))
    (t₀ : ℝ) (pos : ∀ i, 0<eval (frame (b t₀) (y i t₀).1 (y i t₀).2) (pderiv 3 F))
    (roots : ∀ᶠ t in 𝓝 t₀, ∀ i, eval (frame (b t) (y i t).1 (y i t).2) F=0)
    (lo hi R : ℝ) (safe : ∀ u v, ¬issues F lo hi (frame (b t₀) u v))
    (box : ∀ᶠ t in 𝓝 t₀, ∀ i j, ∀ u ∈ Set.Icc (y i t).1 (y j t).1, ∀ v, eval (frame (b t) u v) F=0 → v ∈ Set.Icc (-R) R) :
    ∀ᶠ t in 𝓝 t₀, ∀ i j, (Linked F (b t) (y i t) (y j t) ↔ Linked F (b t₀) (y i t₀) (y j t₀)) ∧
      ((y i t₀).1<(y j t₀).1 → (y i t).1<(y j t).1) := by
  have cover (u v : ℝ) (h : issues F lo hi (frame (b t₀) u v)) : frame (b t₀) u v ∈ (∅ : Finset Point) := (safe u v h).elim
  have quart (u v : ℝ) (rt : eval (frame (b t₀) u v) F=0) : ¬(eval (frame (b t₀) u v) (jet 1 F)=0 ∧ eval (frame (b t₀) u v) (jet 2 F)=0 ∧ eval (frame (b t₀) u v) (jet 3 F)=0) :=
    fun eq => safe u v ⟨rt,eq.1,Or.inr (Or.inl eq.2.1)⟩
  let A (t : ℝ) (i j : G) := Nonempty (Link F (b t) (y i t) (y j t))
  have one (i j : G) : ∀ᶠ t in 𝓝 t₀, (A t i j ↔ A t₀ i j ∧ (y i t).1≤(y j t).1) := by
    by_cases h : A t₀ i j
    · filter_upwards [link_persists F b _ _ cb (cy i) (cy j) t₀ h.some,roots] with t h' rt
      exact ⟨fun L => ⟨h,L.some.ordered⟩,fun e => h' e.2 (rt i) (rt j)⟩
    · have B := nearby_bill F b t₀ (fun _ : Unit => y i) (fun _ => y j) cb.continuousAt (fun _ => (cy i).continuousAt) (fun _ => (cy j).continuousAt)
        (fun _ => pos i) (fun _ => pos j) lo hi R ∅ cover quart
      filter_upwards [B,box] with t bt bd; refine ⟨?_,fun e => (h e.1).elim⟩
      rintro ⟨L⟩; have cnt := bt univ (fun _ _ => h) (fun _ => L) (fun _ u => bd i j _ ⟨le_max_left ..,max_le L.ordered (min_le_left ..)⟩ _ (L.zero u))
        (fun g k _ ne => (ne (Subsingleton.elim g k)).elim); simp at cnt
  have cmp (i j : G) : ∀ᶠ t in 𝓝 t₀, (y i t₀).1<(y j t₀).1 → (y i t).1<(y j t).1 := by
    by_cases e : (y i t₀).1<(y j t₀).1
    · exact ((cy i).fst.continuousAt.eventually_lt (cy j).fst.continuousAt e).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (e h).elim
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (one i)),eventually_all.mpr (fun i => eventually_all.mpr (cmp i))] with t ok ext
  intro i j; refine ⟨⟨fun l => l.elim (fun h => Or.inl ((ok _ _).mp h).1) (fun h => Or.inr ((ok _ _).mp h).1),?_⟩,ext i j⟩
  have along (i j : G) (H : A t₀ i j) : Linked F (b t) (y i t) (y j t) := by
    by_cases ord : (y i t).1≤(y j t).1
    · exact Or.inl ((ok i j).mpr ⟨H,ord⟩)
    · have e : y i t₀=y j t₀ := (show Linked F (b t₀) (y i t₀) (y j t₀) from Or.inl H).same_height (H.some.ordered.eq_of_not_lt fun q => ord (ext i j q).le)
      have rev : A t₀ j i := by dsimp only [A] at H ⊢; rw [e] at H ⊢; exact H
      exact Or.inr ((ok j i).mpr ⟨rev,(not_le.mp ord).le⟩)
  exact fun h => h.elim (along i j) (fun k => (along j i k).symm)

/-- Any recorded incoming loose linearization contains the full genuine
collision as an intact subword. Its two specified witnesses can therefore
be chosen in their incoming order, without replacing them by bystanders. -/
theorem contact_block {F : P4} {b b₀ : ℝ×ℝ} (y z : G → ℝ×ℝ) (i : G) (inj : Function.Injective y)
    (zero : eval (frame b₀ (z i).1 (z i).2) F=0) (pos : 0<eval (frame b₀ (z i).1 (z i).2) (pderiv 3 F))
    (same : ∀ j k, Linked F b (y j) (y k) ↔ Linked F b₀ (z j) (z k)) (cmp : ∀ j k, (z j).1<(z k).1 → (y j).1<(y k).1)
    (w : List G) (nd : w.Nodup) (full : ∀ i, i ∈ w) (compat : arcs F b y ⊆ edges w) :
    ∃ u : List G, u <:+: w ∧ u.Nodup ∧ ∀ j, j ∈ u ↔ z j=z i := by
  let S := univ.filter (fun j => z j=z i)
  let u (j : G) := (y j).1
  let row := byCoord u S
  have hit (g : G) : g ∈ row ↔ z g=z i := (inRow u S g).trans (by simp [S])
  have conn (g k : G) (a : z g=z i) (c : z k=z i) : Linked F b (y g) (y k) := (same _ _).mpr (by rw [a,c]; exact linked_of_eq zero pos)
  have ri : Set.InjOn u S := fun g hg k hk eq => inj ((conn g k (mem_filter.mp hg).2 (mem_filter.mp hk).2).same_height eq)
  have dr : row.Nodup := (mergeSort_perm ..).nodup_iff.mpr S.nodup_toList
  refine ⟨row,intact nd dr (fun g _ => full g) (fun e he => compat ?_),dr,hit⟩
  obtain ⟨g,k⟩ := e; obtain ⟨hg,hk,lt,no⟩ := (sorted_test u row (sortCoord u S ri) g k).mp he
  have g₀ := (hit g).mp hg; have k₀ := (hit k).mp hk
  have L := (conn g k g₀ k₀).resolve_right (fun ⟨L⟩ => lt.not_ge L.ordered)
  refine mem_filter.mpr ⟨mem_univ _,fun e => lt.ne (congrArg u e),⟨⟨L.some,?_⟩⟩⟩
  intro j hj mid; apply no j _ mid; apply (hit j).mpr
  have zL := (same _ _).mp hj
  apply (zL.same_height ?_).symm.trans g₀
  by_contra neq; rcases lt_or_gt_of_ne neq with a|a
  · have h : (z k).1<(z j).1 := by simpa [g₀,k₀] using a
    exact mid.2.asymm (cmp k j h)
  · exact mid.1.asymm (cmp j g a)

end
end Research104.FiberSweep.Polar
