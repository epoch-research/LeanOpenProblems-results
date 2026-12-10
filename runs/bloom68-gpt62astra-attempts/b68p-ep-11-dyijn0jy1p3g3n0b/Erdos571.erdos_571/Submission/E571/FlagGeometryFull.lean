import Submission.E571.FlagGeometryCore

/-! The full flag is the actual physical kernel, but its decorated frame can
be a different sampling tree. The sockets at the two true tips lie strictly
inside two different terminal bonds. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel
variable (K : Kernel) {k : ℕ} {σ : K.A → K.A}

/-- The cell graph is connected when nonempty: deleting true leaves preserves
preconnectedness. This includes kernels with just one cell. -/
theorem cellSet_region (hc : K.cellSet.Nonempty) : K.Region K.cellSet := by
  have : Nonempty ↥K.cellSet := hc.coe_sort
  refine ⟨fun x hx => (K.mem_cellSet x).mp hx, ⟨K.tree.connected.preconnected.induce_of_degree_eq_one ?_⟩⟩
  intro x hx a ha b hb
  have ht : K.D.degree x = 1 := not_not.mp (fun h => hx ((K.mem_cellSet _).mpr h))
  obtain ⟨_,_,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp ht
  exact (uniq a ha).trans (uniq b hb).symm

/-- With a cell somewhere in the connected kernel, no bond can join two
terminals: that isolated pair would be the entire component. -/
theorem cell_or_cell_of_adj (hc : K.cellSet.Nonempty) {x y : K.A} (h : K.D.Adj x y) :
    K.IsCell x ∨ K.IsCell y := by
  by_contra! hn
  obtain ⟨z,hz⟩ := hc; have cz := (K.mem_cellSet _).mp hz
  obtain ⟨_,_,ux⟩ := degree_eq_one_iff_existsUnique_adj.mp (not_not.mp hn.1 : K.D.degree x = 1)
  obtain ⟨_,_,uy⟩ := degree_eq_one_iff_existsUnique_adj.mp (not_not.mp hn.2 : K.D.degree y = 1)
  obtain ⟨p⟩ := K.tree.connected x z
  obtain ⟨⟨⟨a,b⟩,hab⟩,_,ha,hb⟩ := p.exists_boundary_dart {t | t = x ∨ t = y} (.inl rfl)
    (fun he => he.elim (fun e => hn.1 (e ▸ cz)) (fun e => hn.2 (e ▸ cz)))
  change a = x ∨ a = y at ha; apply hb
  rcases ha with rfl | rfl
  · exact Or.inr ((ux b hab).trans (ux y h).symm)
  · exact Or.inl ((uy b hab).trans (uy x h.symm).symm)

/-- In particular all terminals, not just the marked tips, occur in `around`. -/
theorem around_cellSet (hc : K.cellSet.Nonempty) : K.around K.cellSet = univ := by
  apply eq_univ_of_forall; intro x; rw [mem_around]
  by_cases hx : K.IsCell x
  · exact .inl ((K.mem_cellSet _).mpr hx)
  · obtain ⟨y,hy,_⟩ := degree_eq_one_iff_existsUnique_adj.mp (not_not.mp hx : K.D.degree x = 1)
    exact .inr ⟨y,(K.mem_cellSet _).mpr ((K.cell_or_cell_of_adj hc hy).resolve_left hx),hy.symm⟩

theorem body_cellSet (k : ℕ) (hc : K.cellSet.Nonempty) : K.body k K.cellSet = Set.univ := by
  apply Set.eq_univ_of_forall; rintro (x | c | ⟨e,j⟩)
  · change x ∈ K.around K.cellSet; rw [K.around_cellSet hc]; exact mem_univ _
  · exact (K.mem_cellSet _).mpr c.prop
  · rcases K.cell_or_cell_of_adj hc (K.bond_out_adj e) with h | h
    · exact ⟨_,(K.mem_cellSet _).mpr h,Sym2.out_fst_mem _⟩
    · exact ⟨_,(K.mem_cellSet _).mpr h,Sym2.out_snd_mem _⟩

@[simp] theorem flagPos_cellSet (k : ℕ) (x : K.A) : K.flagPos k K.cellSet x = K.anchor k x := by
  by_cases hx : K.IsCell x <;> simp [flagPos,hx]

def fullFlagIndex (hc : K.cellSet.Nonempty) : ↥(K.around K.cellSet) ≃ K.A where
  toFun := Subtype.val
  invFun x := ⟨x,by rw [K.around_cellSet hc]; exact mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fullBodyIso (k : ℕ) (hc : K.cellSet.Nonempty) : K.GraphOn k (K.body k K.cellSet) ≃g K.phys k where
  toFun := Subtype.val
  invFun x := ⟨x,by rw [K.body_cellSet k hc]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem flagAmple_cellSet_iff {V : Type*} {G : SimpleGraph V} (k m : ℕ) (hc : K.cellSet.Nonempty) (v : K.A → V) :
    K.FlagAmple k K.cellSet G m (v ∘ Subtype.val) ↔ K.FullAmple k G m v :=
  Ample.rename_iff (K.fullBodyIso k hc) (K.fullFlagIndex hc) (fun x => K.flagPos_cellSet k x.val) v

/-- Full frame, indexed by actual kernel nodes as required by `SocketScaffold`. -/
def fullFramePos (hk : 0 < k) (hc : K.cellSet.Nonempty) (hσ : K.Decoration K.cellSet σ) (x : K.A) :
    ↥(K.frame k K.cellSet σ) := K.frameRoot hk hσ ((K.fullFlagIndex hc).symm x)

@[simp] theorem fullFramePos_val (hk : 0 < k) (hc : K.cellSet.Nonempty) (hσ : K.Decoration K.cellSet σ) (x : K.A) :
    (K.fullFramePos hk hc hσ x).val = K.framePos k K.cellSet σ x := rfl

theorem flagEvent_cellSet_iff {V : Type*} {G : SimpleGraph V} (hk : 0 < k) (hc : K.cellSet.Nonempty)
    (hσ : K.Decoration K.cellSet σ) (m : ℕ) (f : ↥(K.frame k K.cellSet σ) → V) :
    K.FlagEvent k K.cellSet σ G m f ↔ K.FullAmple k G m (f ∘ K.fullFramePos hk hc hσ) :=
  (K.flagEvent_iff hk hσ m f).trans (K.flagAmple_cellSet_iff k m hc (f ∘ K.fullFramePos hk hc hσ))

private theorem fromEnd_eq_center (hk : 0 < k) {x y : K.A} (h : K.D.Adj x y) (j : Fin (k+1)) (z : K.A) :
    K.fromEnd k x y j = K.center k z ↔ (j = 0 ∧ x = z) ∨ (j = Fin.last k ∧ y = z) := by
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := K.adj_out_cases h
  · rw [fromEnd_out, K.atBond_eq_center_iff hk]
  · rw [fromEnd_out_swap, K.atBond_eq_center_iff hk]; simp only [Fin.rev_eq_iff,Fin.rev_zero,Fin.rev_last,or_comm]

/-- The unique physical neighbor at a terminal is step one into its only bond. -/
theorem terminal_center_adj_iff (hk : 0 < k) {x y : K.A} (ht : K.IsTerminal x) (h : K.D.Adj x y)
    (a : K.Role k) : (K.phys k).Adj (K.center k x) a ↔ a = K.fromEnd k x y (flagStep k) := by
  constructor
  · intro ha
    rcases (K.phys_adj_iff_spoke_or_step k _ _).mp ha with ⟨c,⟨he,_⟩ | ⟨he,_⟩⟩ | ⟨u,v,j,huv,he,rfl⟩
    · exact (c.prop ((Sum.inl.inj he) ▸ ht)).elim
    · contradiction
    · rcases (K.fromEnd_eq_center hk huv _ x).mp he.symm with ⟨hj,rfl⟩ | ⟨hj,_⟩
      · obtain ⟨_,_,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp ht
        obtain rfl : v = y := (uniq _ huv).trans (uniq _ h).symm
        have eq : j.succ = flagStep k := Fin.ext (by have : j.val = 0 := congrArg Fin.val hj; dsimp; omega)
        rw [eq]
      · exact (j.castSucc_ne_last hj).elim
  · rintro rfl
    have adj : (Path k).Adj 0 (flagStep k) := pathGraph_adj.mpr (.inl (by change 0+1 = min 1 k; omega))
    simpa only [Copy.toHom_apply,fromEndCopy_apply,K.fromEnd_zero hk h] using (K.fromEndCopy k h).toHom.map_adj adj

/-- Every full decorated frame is a valid starting scaffold. Both sockets
remain private even for `k = 2`: a projected short is on a cell--cell bond,
whereas each socket is on a terminal--cell bond. -/
def fullSocketScaffold (hk : 2 ≤ k) (hc : K.cellSet.Nonempty) (hσ : K.Decoration K.cellSet σ) :
    SocketScaffold K (K.GraphOn k (K.frame k K.cellSet σ)) (K.fullFramePos (by omega : 0 < k) hc hσ) := by
  let w (t : K.A) (ht : K.IsTerminal t) := (degree_eq_one_iff_existsUnique_adj.mp ht).choose
  have adj (t : K.A) (ht : K.IsTerminal t) : K.D.Adj t (w t ht) := (degree_eq_one_iff_existsUnique_adj.mp ht).choose_spec.1
  have cell (t : K.A) (ht : K.IsTerminal t) : K.IsCell (w t ht) :=
    (K.cell_or_cell_of_adj hc (adj t ht)).resolve_left (fun h => h ht)
  let sock (t : K.A) (ht : K.IsTerminal t) : ↥(K.frame k K.cellSet σ) := ⟨K.fromEnd k t (w t ht) (flagStep k),by
    obtain ⟨j,he⟩ := K.fromEnd_cut_middle (adj t ht) (flagStepCut hk)
    change K.fromEnd k t (w t ht) (flagStepCut hk).val ∈ _
    rw [he,middle_mem_frame]; exact ⟨_,(K.mem_cellSet _).mpr (cell t ht),Sym2.mem_mk_right ..⟩⟩
  have pos : 0 < k := by omega
  let p := K.fullFramePos pos hc hσ
  have pair (t : K.A) (ht : K.IsTerminal t) : K.carrierPair k (sock t ht).val = s(t,w t ht) :=
    K.carrierPair_fromEnd_cut (adj t ht) (flagStepCut hk)
  have leaf (t : K.A) (ht : K.IsTerminal t) (z : ↥(K.frame k K.cellSet σ)) :
      (K.GraphOn k (K.frame k K.cellSet σ)).Adj (p t) z ↔ z = sock t ht := by
    have hn : t ∉ K.cellSet := fun h => (K.mem_cellSet t).mp h ht
    change (K.phys k).Adj (K.framePos k K.cellSet σ t) z.val ↔ _
    rw [framePos,if_neg hn,K.terminal_center_adj_iff pos ht (adj t ht)]
    change z.val = (sock t ht).val ↔ _
    exact Subtype.ext_iff.symm
  have fresh (t : K.A) (ht : K.IsTerminal t) : sock t ht ∉ Set.range p := by
    rintro ⟨x,he⟩
    have eq : s(x,σ x) = s(t,w t ht) := (K.carrierPair_framePos hk hσ x).symm.trans
      ((congrArg (fun z : ↥(K.frame k K.cellSet σ) => K.carrierPair k z.val) he).trans (pair t ht))
    have hn : t ∉ K.cellSet := fun h => (K.mem_cellSet t).mp h ht
    rcases Sym2.eq_iff.mp eq with ⟨rfl,he⟩ | ⟨rfl,he⟩
    · exact (adj x ht).ne ((hσ.eq_self_of_notMem hn).symm.trans he)
    · have hx : σ (w t ht) ≠ w t ht := fun e => (adj t ht).ne (he.symm.trans e)
      exact hn (he ▸ (hσ.internal _ hx).2.1)
  refine ⟨K.frame_isTree pos (K.cellSet_region hc) σ,fun _ _ h => K.framePos_injective hk hσ (congrArg Subtype.val h),
    sock K.tip0 K.degree_tip0,sock K.tip1 K.degree_tip1,leaf _ K.degree_tip0,leaf _ K.degree_tip1,?_,fresh _ K.degree_tip0,fresh _ K.degree_tip1⟩
  intro he
  have eq := (pair K.tip0 K.degree_tip0).symm.trans ((congrArg (fun z : ↥(K.frame k K.cellSet σ) => K.carrierPair k z.val) he).trans (pair K.tip1 K.degree_tip1))
  rcases Sym2.eq_iff.mp eq with ⟨h,_⟩ | ⟨h,_⟩
  · exact K.tips_ne h
  · exact K.not_cell_tip0 (h ▸ cell K.tip1 K.degree_tip1)

/-- Transfer the full-event estimate on this very frame (one threshold, no
change of sampling law). -/
theorem flagRare_cellSet_of_rare_full {β : ℝ} (H : HostSeq β) (hk : 0 < k) (hc : K.cellSet.Nonempty)
    (hσ : K.Decoration K.cellSet σ)
    (rare : ∃ A, H.Rare (K.GraphOn k (K.frame k K.cellSet σ))
      (fun i f => K.FullAmple k (H.G i) A (f ∘ K.fullFramePos hk hc hσ))) : K.FlagRare k H K.cellSet σ := by
  obtain ⟨A,hA⟩ := rare
  exact ⟨A,H.rare_mono _ (fun _ f hf => (K.flagEvent_cellSet_iff hk hc hσ A f).mp hf) hA⟩

theorem flagRare_cellSet_of_socket {β : ℝ} (H : HostSeq β) (hk : 2 ≤ k) (hI : K.Region K.cellSet)
    (hσ : K.Decoration K.cellSet σ) (socket : ∀ {X : Type} [Finite X] {S : SimpleGraph X} {p : K.A → X},
      SocketScaffold K S p → ∃ A, H.Rare S (fun i f => K.FullAmple k (H.G i) A (f ∘ p))) :
    K.FlagRare k H K.cellSet σ :=
  K.flagRare_cellSet_of_rare_full H (by omega) hI.nonempty hσ (socket (K.fullSocketScaffold hk hI.nonempty hσ))

theorem prefix_flagRare_cellSet {β : ℝ} (H : HostSeq β) (hk : 2 ≤ k) {ds pre : List Engel.Digit}
    (hp : pre <+: ds) {N : ℕ} (avoid : ∀ i v, ¬(family ds).FullAmple k (H.G i) N v)
    (hI : (family pre).Region (family pre).cellSet) {σ : (family pre).A → (family pre).A}
    (hσ : (family pre).Decoration (family pre).cellSet σ) : (family pre).FlagRare k H (family pre).cellSet σ :=
  (family pre).flagRare_cellSet_of_socket H hk hI hσ (prefix_socket H (by omega) hp avoid)

end Erdos571.Upper.Kernel
