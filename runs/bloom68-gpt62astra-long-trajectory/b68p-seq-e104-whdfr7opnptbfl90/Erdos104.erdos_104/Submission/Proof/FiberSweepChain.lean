import Submission.Proof.FiberSweepPersist

/-! The ordered strands at a slice are obtained from actual simple-root
intervals, not a stipulated total order on the fiber. Includes disjointness
of the OPEN edges between immediate neighbors, as required by `nearby_bill`. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Set Filter MvPolynomial
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
variable {F : P4} {b p q r : ℝ×ℝ}

def linkOfGraph (v : ℝ → ℝ) (cv : Continuous v) (ord : p.1≤q.1) (left : v p.1=p.2) (right : v q.1=q.2)
    (roots : ∀ u ∈ Icc p.1 q.1, eval (frame b u (v u)) F=0 ∧ 0<eval (frame b u (v u)) (pderiv 3 F)) : Link F b p q where
  v u := v (clampU p.1 q.1 u)
  continuous := cv.comp (by unfold clampU; fun_prop)
  ordered := ord
  start := by simpa [clampU_of_mem (left_mem_Icc.mpr ord)] using left
  stop := by simpa [clampU_of_mem (right_mem_Icc.mpr ord)] using right
  zero _ := (roots _ ⟨le_max_left ..,max_le ord (min_le_left ..)⟩).1
  pos _ := (roots _ ⟨le_max_left ..,max_le ord (min_le_left ..)⟩).2

theorem Link.read (L : Link F b p q) (u : ℝ) (hu : u ∈ Icc p.1 q.1) :
    eval (frame b u (L.v u)) F=0 ∧ 0<eval (frame b u (L.v u)) (pderiv 3 F) := by simpa [clampU_of_mem hu] using And.intro (L.zero u) (L.pos u)

def Link.part (L : Link F b p q) {a c : ℝ×ℝ} (ha : p.1≤a.1) (ord : a.1≤c.1) (hc : c.1≤q.1) (ea : L.v a.1=a.2) (ec : L.v c.1=c.2) : Link F b a c :=
  linkOfGraph L.v L.continuous ord ea ec (fun u hu => L.read u ⟨ha.trans hu.1,hu.2.trans hc⟩)

def Link.join (L : Link F b p q) (M : Link F b q r) : Link F b p r := by
  let h (u : ℝ) := if u≤q.1 then L.v u else M.v u
  have ch : Continuous h := L.continuous.if_le M.continuous continuous_id continuous_const (fun x ex => ex ▸ L.stop.trans M.start.symm)
  apply linkOfGraph h ch (L.ordered.trans M.ordered) (by simp [h,L.ordered,L.start])
  · by_cases eq : r.1=q.1
    · simp only [h,eq,le_refl,if_true]; exact (L.stop.trans M.start.symm).trans (eq ▸ M.stop)
    · simp [h,not_le.mpr (M.ordered.lt_of_ne (Ne.symm eq)),M.stop]
  · intro u hu; dsimp only [h]; split_ifs with c
    · exact L.read u ⟨hu.1,c⟩
    · exact M.read u ⟨(not_le.mp c).le,hu.2⟩

/-- Two horizontal root graphs agreeing once agree throughout their overlap
when just the FIRST one is simple. In particular a third label cannot jump
from one vertical root to another unobserved inside a simple link. -/
theorem root_graph_unique (F : P4) (b : ℝ×ℝ) (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g) {I : Set ℝ} (conn : IsPreconnected I)
    (fr : ∀ u ∈ I, eval (frame b u (f u)) F=0) (gr : ∀ u ∈ I, eval (frame b u (g u)) F=0)
    (simple : ∀ u ∈ I, 0<eval (frame b u (f u)) (pderiv 3 F)) (met : ∃ u ∈ I, f u=g u) : Set.EqOn f g I := by
  let : PreconnectedSpace I := Subtype.preconnectedSpace conn
  let S := {k : I | f k=g k}
  have closed : IsClosed S := isClosed_eq (cf.comp continuous_subtype_val) (cg.comp continuous_subtype_val)
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr; intro k (hk : f k=g k)
    let x (z : ℝ×Unit) := frame b z.1 (f z.1)
    have cx : Continuous x := continuous_frame.comp (by fun_prop : Continuous (fun z : ℝ×Unit => (b,z.1,f z.1)))
    obtain ⟨v,hv,d,hd,r,_,ok⟩ := regular_band F x cx k (fun _ => fr k k.property) (fun _ => simple k k.property) (by norm_num : (0:ℝ)<1)
    have lim := ((cg.comp continuous_subtype_val).sub (cf.comp continuous_subtype_val)).tendsto k
    have z₀ : Tendsto (fun y : I => g y-f y) (𝓝 k) (𝓝 0) := by
      change Tendsto (fun y : I => g y-f y) _ (𝓝 (g k-f k)) at lim; simpa [hk] using lim
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually (Ioo_mem_nhds (sub_lt_self (k:ℝ) hd) (lt_add_of_pos_right (k:ℝ) hd)),z₀ (Ioo_mem_nhds (neg_lt_zero.mpr hv.1) hv.1)] with y hy small
    let w : Icc ((k:ℝ)-d) ((k:ℝ)+d) := ⟨y,Ioo_subset_Icc_self hy⟩
    have uniq := (ok (w,())).2.2.2
    have e := uniq 0 ⟨by linarith [hv.1],hv.1.le⟩ (by simpa [x,shift] using fr y y.property)
    have sh : shift (x (y,())) (g y-f y)=frame b y (g y) := by
      have e' : shift (x (y,())) (g y-f y)=frame b y (f y+(g y-f y)) := by funext j; fin_cases j <;> rfl
      simpa using e'
    have e' := uniq _ (Ioo_subset_Icc_self small) (sh ▸ gr y y.property); change f y=g y; linarith
  obtain ⟨u,hu,e⟩ := met; have all := IsClopen.eq_univ ⟨closed,op⟩ ⟨⟨u,hu⟩,e⟩; exact fun x hx => (show (⟨x,hx⟩ : I) ∈ S from all ▸ Set.mem_univ _)

def Linked (F : P4) (b p q : ℝ×ℝ) := Nonempty (Link F b p q) ∨ Nonempty (Link F b q p)

theorem Linked.symm (h : Linked F b p q) : Linked F b q p := Or.symm h

theorem linked_of_eq {u : ℝ×ℝ} (rt : eval (frame b u.1 u.2) F=0) (hv : 0<eval (frame b u.1 u.2) (pderiv 3 F)) : Linked F b u u := by
  left; exact ⟨linkOfGraph (fun _ => u.2) continuous_const le_rfl rfl rfl (fun t ht => (le_antisymm ht.2 ht.1) ▸ And.intro rt hv)⟩

private theorem outgoing (L : Link F b p q) (M : Link F b p r) (e : q.1≤r.1) : Nonempty (Link F b q r) := by
  have eq := root_graph_unique F b L.v M.v L.continuous M.continuous (I := Icc p.1 q.1) isPreconnected_Icc
    (fun u hu => (L.read u hu).1) (fun u hu => (M.read u ⟨hu.1,hu.2.trans e⟩).1) (fun u hu => (L.read u hu).2)
    ⟨p.1,left_mem_Icc.mpr L.ordered,L.start.trans M.start.symm⟩
  exact ⟨M.part L.ordered e le_rfl ((eq (right_mem_Icc.mpr L.ordered)).symm.trans L.stop) M.stop⟩

private theorem incoming (L : Link F b p r) (M : Link F b q r) (e : p.1≤q.1) : Nonempty (Link F b p q) := by
  have eq := root_graph_unique F b L.v M.v L.continuous M.continuous (I := Icc q.1 r.1) isPreconnected_Icc
    (fun u hu => (L.read u ⟨e.trans hu.1,hu.2⟩).1) (fun u hu => (M.read u hu).1) (fun u hu => (L.read u ⟨e.trans hu.1,hu.2⟩).2)
    ⟨r.1,right_mem_Icc.mpr M.ordered,L.stop.trans M.stop.symm⟩
  exact ⟨L.part le_rfl e M.ordered L.start ((eq (left_mem_Icc.mpr M.ordered)).trans M.start)⟩

theorem Linked.trans (h : Linked F b p q) (k : Linked F b q r) : Linked F b p r := by
  rcases h with h|h <;> obtain ⟨L⟩ := h <;> rcases k with k|k <;> obtain ⟨M⟩ := k
  · exact Or.inl ⟨L.join M⟩
  · rcases le_total p.1 r.1 with e|e; exact Or.inl (incoming L M e); exact Or.inr (incoming M L e)
  · rcases le_total p.1 r.1 with e|e; exact Or.inl (outgoing L M e); exact Or.inr (outgoing M L e)
  · exact Or.inr ⟨M.join L⟩

theorem Linked.same_height (h : Linked F b p q) (eq : p.1=q.1) : p=q := by
  apply Prod.ext eq; rcases h with h|h <;> obtain ⟨L⟩ := h
  · rw [←L.start,←L.stop,eq]
  · rw [←L.start,←L.stop,eq]

/-- A consecutive directed pair on one actual strand. -/
structure Neighbor {G : Type*} (F : P4) (b : ℝ×ℝ) (y : G → ℝ×ℝ) (i j : G) where
  link : Link F b (y i) (y j)
  internal : ∀ k, Linked F b (y i) (y k) → (y k).1 ∉ Ioo (y i).1 (y j).1

/-- Physical verification of the disjoint-open-interiors hypothesis in the
broken-link charge. Overlap of horizontal DOMAINS is allowed, even for many
neighbor pairs. -/
theorem neighbor_separated {G : Type*} {y : G → ℝ×ℝ} (inj : Function.Injective y) {i j k m : G}
    (A : Neighbor F b y i j) (B : Neighbor F b y k m) (different : (i,j)≠(k,m)) {u : ℝ}
    (ua : u ∈ Ioo (y i).1 (y j).1) (ub : u ∈ Ioo (y k).1 (y m).1) : A.link.v u ≠ B.link.v u := by
  intro eq; let x := (u,A.link.v u)
  have a : Linked F b (y i) x := Or.inl ⟨A.link.part le_rfl ua.1.le ua.2.le A.link.start rfl⟩
  have k' : Linked F b (y k) x := Or.inl ⟨B.link.part le_rfl ub.1.le ub.2.le B.link.start eq.symm⟩
  have join := a.trans k'.symm
  have leftSame : (y i).1=(y k).1 := by
    rcases lt_trichotomy (y i).1 (y k).1 with h|h|h
    · exact (A.internal k join ⟨h,ub.1.trans ua.2⟩).elim
    · exact h
    · exact (B.internal i join.symm ⟨h,ua.1.trans ub.2⟩).elim
  obtain rfl := inj (join.same_height leftSame)
  have adjA : Linked F b (y i) (y j) := Or.inl ⟨A.link⟩
  have adjB : Linked F b (y i) (y m) := Or.inl ⟨B.link⟩
  have rightSame : (y j).1=(y m).1 := by
    rcases lt_trichotomy (y j).1 (y m).1 with h|h|h
    · exact (B.internal j adjA ⟨ua.1.trans ua.2,h⟩).elim
    · exact h
    · exact (A.internal m adjB ⟨ub.1.trans ub.2,h⟩).elim
  exact different (Prod.ext rfl (inj ((adjA.symm.trans adjB).same_height rightSame)))

end
end Research104.FiberSweep.Polar
