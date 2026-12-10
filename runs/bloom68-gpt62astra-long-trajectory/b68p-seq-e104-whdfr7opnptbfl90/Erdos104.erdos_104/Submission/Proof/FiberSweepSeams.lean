import Submission.Proof.FiberSweepSlab
import Submission.Proof.FiberSweepChain

/-! Two-sided actual neighbor bill at an issue slice free of label contacts
and endpoints. The exceptional list may have MANY points over other bases.
Only the locations at the center are charged. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Set Filter MvPolynomial Finset
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
variable {G : Type*} [Fintype G]

def arcs (F : P4) (b : ℝ×ℝ) (y : G → ℝ×ℝ) := (univ : Finset (G×G)).filter (fun e => e.1≠e.2 ∧ Nonempty (Neighbor F b y e.1 e.2))

omit [Fintype G] in
private theorem strict {F : P4} {b : ℝ×ℝ} {y : G → ℝ×ℝ} (inj : Function.Injective y) {i j : G} (L : Link F b (y i) (y j)) (ne : i≠j) : (y i).1<(y j).1 :=
  L.ordered.lt_of_ne fun eq => ne (inj ((show Linked F b (y i) (y j) from Or.inl ⟨L⟩).same_height eq))

private theorem arc_unique {F : P4} {b : ℝ×ℝ} {y : G → ℝ×ℝ} (inj : Function.Injective y) {i j k : G}
    (h : (i,j) ∈ arcs F b y) (g : (i,k) ∈ arcs F b y) : j=k := by
  obtain ⟨nj,⟨A⟩⟩ := (mem_filter.mp h).2; obtain ⟨nk,⟨B⟩⟩ := (mem_filter.mp g).2
  have a : Linked F b (y i) (y j) := Or.inl ⟨A.link⟩; have b' : Linked F b (y i) (y k) := Or.inl ⟨B.link⟩
  rcases lt_trichotomy (y j).1 (y k).1 with e|e|e
  · exact (B.internal j a ⟨strict inj A.link nj,e⟩).elim
  · exact inj ((a.symm.trans b').same_height e)
  · exact (A.internal k b' ⟨strict inj B.link nk,e⟩).elim

private theorem successor {F : P4} {b : ℝ×ℝ} {y : G → ℝ×ℝ} {i j : G} (L : Link F b (y i) (y j))
    (inj : Function.Injective y) (ne : i≠j) : ∃ k, (i,k) ∈ arcs F b y := by
  let T := univ.filter (fun k => Linked F b (y i) (y k) ∧ (y i).1<(y k).1)
  have hj : j ∈ T := mem_filter.mpr ⟨mem_univ _,Or.inl ⟨L⟩,strict inj L ne⟩
  obtain ⟨k,hk,minimal⟩ := exists_min_image T (fun k => (y k).1) ⟨_,hj⟩
  have ok := (mem_filter.mp hk).2
  have link : Nonempty (Link F b (y i) (y k)) := ok.1.resolve_right (fun ⟨L'⟩ => ok.2.not_ge L'.ordered)
  refine ⟨k,mem_filter.mpr ⟨mem_univ _,fun e => ok.2.ne (congrArg (fun g => (y g).1) e),⟨⟨link.some,?_⟩⟩⟩⟩
  intro s h mid; exact mid.2.not_ge (minimal s (mem_filter.mpr ⟨mem_univ _,h,mid.1⟩))

/-- If the center's links persist, its missing immediate-successor edges
can be matched injectively to fresh neighbor edges by their left endpoint. -/
private theorem missing {F : P4} {b₀ b : ℝ×ℝ} {z y : G → ℝ×ℝ} (injZ : Function.Injective z) (injY : Function.Injective y)
    (pers : ∀ i j, Nonempty (Link F b₀ (z i) (z j)) → Nonempty (Link F b (y i) (y j))) :
    (arcs F b₀ z\arcs F b y).card ≤ (arcs F b y\arcs F b₀ z).card := by
  let A := arcs F b₀ z; let B := arcs F b y
  have pick (e : (A\B : Finset (G×G))) : ∃ k, (e.val.1,k) ∈ B\A := by
    have ⟨inA,noB⟩ := Finset.mem_sdiff.mp e.property
    obtain ⟨ne,⟨L⟩⟩ := (mem_filter.mp inA).2
    obtain ⟨k,h⟩ := successor (pers _ _ ⟨L.link⟩).some injY ne
    exact ⟨k,Finset.mem_sdiff.mpr ⟨h,fun H => noB (by have eq : e.val.2=k := arc_unique injZ inA H; change (e.val.1,e.val.2) ∈ B; rw [eq]; exact h)⟩⟩
  choose k hk using pick
  have h := Fintype.card_le_of_injective (fun e : (A\B : Finset (G×G)) => (⟨(e.val.1,k e),hk e⟩ : (B\A : Finset (G×G)))) (by
    intro e f he; apply Subtype.ext; have ex : e.val.1=f.val.1 := congrArg (fun g : (B\A : Finset (G×G)) => g.val.1) he
    have ea := (Finset.mem_sdiff.mp e.property).1; have fa := (Finset.mem_sdiff.mp f.property).1
    apply Prod.ext ex; apply arc_unique injZ ea; rw [ex]; exact fa)
  simpa only [Fintype.card_coe,A,B] using h

/-- A single neighborhood for all pairs, INCLUDING false scalar ties at the
center. All sections are active in the neighborhood tested (`roots`); one
applies this separately between changes of the active roster. -/
theorem seam_neighbors (F : P4) (b : ℝ → ℝ×ℝ) (y : G → ℝ → ℝ×ℝ) (cb : Continuous b) (cy : ∀ i, Continuous (y i))
    (t₀ : ℝ) (inj : Function.Injective (fun i => y i t₀)) (pos : ∀ i, 0<eval (frame (b t₀) (y i t₀).1 (y i t₀).2) (pderiv 3 F))
    (roots : ∀ᶠ t in 𝓝 t₀, ∀ i, eval (frame (b t) (y i t).1 (y i t).2) F=0)
    (lo hi R : ℝ) (E : Finset Point) (cover : ∀ u v, issues F lo hi (frame (b t₀) u v) → frame (b t₀) u v ∈ E)
    (quart : ∀ u v, eval (frame (b t₀) u v) F=0 → ¬(eval (frame (b t₀) u v) (jet 1 F)=0 ∧ eval (frame (b t₀) u v) (jet 2 F)=0 ∧ eval (frame (b t₀) u v) (jet 3 F)=0))
    (box : ∀ᶠ t in 𝓝 t₀, ∀ i j, ∀ u ∈ Icc (y i t).1 (y j t).1, ∀ v, eval (frame (b t) u v) F=0 → v ∈ Icc (-R) R) :
    ∃ U ∈ 𝓝 t₀, ∀ t ∈ U, ∀ s ∈ U, ((arcs F (b t) (y · t))\arcs F (b s) (y · s)).card ≤ 6*(E.filter fun x => (x 0,x 1)=b t₀).card := by
  let N (t : ℝ) := arcs F (b t) (y · t)
  let C := (E.filter fun x => (x 0,x 1)=b t₀).card
  let Z (i j : G) := Nonempty (Link F (b t₀) (y i t₀) (y j t₀))
  have test := nearby_bill F b t₀ (fun e : G×G => y e.1) (fun e => y e.2) cb.continuousAt (fun e => (cy e.1).continuousAt)
    (fun e => (cy e.2).continuousAt) (fun e => pos e.1) (fun e => pos e.2) lo hi R E cover quart
  have stable (i j : G) : ∀ᶠ t in 𝓝 t₀, Z i j → Nonempty (Link F (b t) (y i t) (y j t)) := by
    by_cases H : Z i j
    · let L := H.some
      have ord : ∀ᶠ t in 𝓝 t₀, (y i t).1≤(y j t).1 := by
        by_cases same : i=j
        · subst j; exact Eventually.of_forall fun _ => le_rfl
        · exact ((cy i).fst.continuousAt.eventually_lt (cy j).fst.continuousAt (strict inj L same)).mono fun _ h => h.le
      filter_upwards [ord,roots,link_persists F b _ _ cb (cy i) (cy j) t₀ L] with t o rt per; exact fun _ => per o (rt i) (rt j)
    · exact Eventually.of_forall fun _ h => (H h).elim
  have compare (i j : G) : ∀ᶠ t in 𝓝 t₀, (y i t₀).1<(y j t₀).1 → (y i t).1<(y j t).1 := by
    by_cases e : (y i t₀).1<(y j t₀).1
    · exact ((cy i).fst.continuousAt.eventually_lt (cy j).fst.continuousAt e).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (e h).elim
  have neq (i j : G) : ∀ᶠ t in 𝓝 t₀, i≠j → y i t≠y j t := by
    by_cases e : i=j
    · exact Eventually.of_forall fun _ h => (h e).elim
    · exact ((cy i).continuousAt.prodMk (cy j).continuousAt |>.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds (show (y i t₀,y j t₀).1≠(y i t₀,y j t₀).2 from inj.ne e))).mono fun _ h _ => h
  have tags : ∀ᶠ t in 𝓝 t₀, ((N t)\N t₀).card ≤ 3*C ∧ ((N t₀)\N t).card ≤ 3*C := by
    filter_upwards [test,box,eventually_all.mpr (fun i => eventually_all.mpr (stable i)),eventually_all.mpr (fun i => eventually_all.mpr (compare i)),eventually_all.mpr (fun i => eventually_all.mpr (neq i))] with t test' bd ext cmp ne
    have inj' : Function.Injective (y · t) := fun i j e => by_contra (fun ij => ne i j ij e)
    let S := N t\N t₀
    have data (e : S) := (mem_filter.mp (Finset.mem_sdiff.mp e.property).1).2.2.some
    have absent (e : G×G) (he : e ∈ S) : ¬Z e.1 e.2 := by
      rintro ⟨L⟩; have old := Finset.mem_sdiff.mp he; apply old.2
      refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp old.1).2.1,⟨⟨L,?_⟩⟩⟩
      intro k lk mid; have lt := mid.1
      have dir : Z e.1 k := lk.resolve_right (fun ⟨m⟩ => lt.not_ge m.ordered)
      exact (data ⟨e,he⟩).internal k (Or.inl (ext _ _ dir)) ⟨cmp _ _ mid.1,cmp _ _ mid.2⟩
    have bill := test' S absent (fun e => (data e).link) (fun e u => bd _ _ _ ⟨le_max_left ..,max_le (data e).link.ordered (min_le_left ..)⟩ _ ((data e).link.zero u))
      (fun e f _ nf ha hb => neighbor_separated inj' (data e) (data f) (fun h => nf (Subtype.ext h)) ha hb)
    exact ⟨bill,(missing inj inj' ext).trans bill⟩
  refine ⟨_,tags,fun t (ht : _ ∧ _) s (hs : _ ∧ _) => ?_⟩
  have sub : N t\N s ⊆ (N t\N t₀) ∪ (N t₀\N s) := by
    intro e he; obtain ⟨inT,noS⟩ := Finset.mem_sdiff.mp he; by_cases h : e ∈ N t₀
    · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,noS⟩)
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨inT,h⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le (N t\N t₀) (N t₀\N s)).trans (by change _ ≤ 6*C; omega))

end
end Research104.FiberSweep.Polar
