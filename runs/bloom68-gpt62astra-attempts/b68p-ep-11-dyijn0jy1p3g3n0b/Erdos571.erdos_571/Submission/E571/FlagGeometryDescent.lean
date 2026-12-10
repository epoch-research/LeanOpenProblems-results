import Submission.E571.FlagGeometryCore

/-! A region missing the new hub is an actual child flag, *including its
scaffold decoration*, after the `copyV`/`liftRole` relabelling. The consumed
terminal, if it occurs at the boundary, is lifted as a center. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel
variable (K : Kernel) {s k : ℕ} (hs : 2 ≤ s)
local notation "P" => K.join s hs

/-- Apply kernel descent to the cell set, keeping the child's cell witnesses. -/
theorem region_away_descend {I : Finset (P).A} (hI : (P).Region I) (hh : K.hub s ∉ I) :
    ∃ (i : Fin s) (T : Finset K.A), K.Region T ∧ K.tip0 ∉ T ∧ I = K.copySet i T := by
  obtain ⟨i,T,ht,hc,rfl⟩ := K.connected_away_descend I hh hI.conn
  refine ⟨i,T,⟨?_,hc⟩,ht,rfl⟩; intro x hx
  exact ((K.isCell_copyV_iff hs i x).mp (hI.cells _ ((K.copyV_mem_copySet i x T).mpr hx))).resolve_left
    (fun he => ht (he ▸ hx))

theorem tip0_notMem_region {T : Finset K.A} (hT : K.Region T) : K.tip0 ∉ T :=
  fun ht => K.not_cell_tip0 (hT.cells _ ht)

theorem around_copySet (i : Fin s) {T : Finset K.A} (ht : K.tip0 ∉ T) :
    (P).around (K.copySet i T) = K.copySet i (K.around T) := by
  ext v; rw [(P).mem_around,K.mem_copySet i (K.around T) v]
  constructor
  · rintro (h | ⟨w,hw,h⟩)
    · obtain ⟨x,hx,rfl⟩ := (K.mem_copySet i T v).mp h
      exact ⟨x,K.mem_around.mpr (.inl hx),rfl⟩
    · obtain ⟨x,hx,rfl⟩ := (K.mem_copySet i T w).mp hw
      obtain ⟨y,hy,rfl⟩ := (K.adj_copyV_other_iff i x (fun he => ht (he ▸ hx)) v).mp h
      exact ⟨y,K.mem_around.mpr (.inr ⟨x,hx,hy⟩),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    rcases K.mem_around.mp hx with hx | ⟨y,hy,h⟩
    · exact .inl ((K.copyV_mem_copySet ..).mpr hx)
    · exact .inr ⟨K.copyV i y,(K.copyV_mem_copySet ..).mpr hy,(K.joinGraph_adj_copyV i _ _).mpr h⟩

/-- Pull the arrows back by the inverse on this row. No arbitrary values
outside the child region are needed: the decoration is the identity there. -/
def pullDecoration (i : Fin s) (σ : K.JoinVertex s → K.JoinVertex s) (x : K.A) : K.A :=
  K.origin (σ (K.copyV i x))

@[simp] theorem pullDecoration_id (i : Fin s) : K.pullDecoration i id = id := by
  funext x; exact K.origin_copyV i x

theorem copyV_pullDecoration (i : Fin s) {T : Finset K.A} {σ : (P).A → (P).A}
    (hσ : (P).Decoration (K.copySet i T) σ) (x : K.A) : K.copyV i (K.pullDecoration i σ x) = σ (K.copyV i x) := by
  by_cases he : σ (K.copyV i x) = K.copyV i x
  · simp only [pullDecoration,he,origin_copyV]
  · obtain ⟨y,_,hy⟩ := (K.mem_copySet i T _).mp (hσ.internal _ he).2.1
    simp only [pullDecoration,← hy,origin_copyV]

theorem decoration_pull (i : Fin s) {T : Finset K.A} {σ : (P).A → (P).A} (hσ : (P).Decoration (K.copySet i T) σ) :
    K.Decoration T (K.pullDecoration i σ) := by
  let τ := K.pullDecoration i σ
  have eq (x) : K.copyV i (τ x) = σ (K.copyV i x) := K.copyV_pullDecoration hs i hσ x
  have fix (x) : σ (K.copyV i x) = K.copyV i x ↔ τ x = x := by rw [← eq,(K.copyV_injective i).eq_iff]
  refine ⟨?_,?_⟩
  · intro x hn
    obtain ⟨hx,hy,h⟩ := hσ.internal _ (mt (fix x).mp hn)
    rw [← eq x] at hy h
    exact ⟨(K.copyV_mem_copySet ..).mp hx,(K.copyV_mem_copySet ..).mp hy,(K.joinGraph_adj_copyV ..).mp h⟩
  · intro x hn he
    apply hσ.no_pair _ (mt (fix x).mp hn)
    rw [← eq x,← eq (τ x),show τ (τ x) = x from he]

/-- Literal image equality, for any commuting decorations. The path part of
the equality uses `liftRole_fromEnd`, not a fixed `Sym2.out` orientation. -/
theorem image_frame_copySet (hk : 0 < k) (i : Fin s) {T : Finset K.A} (hT : K.Region T)
    {τ : K.A → K.A} {σ : (P).A → (P).A} (agree : ∀ x, K.copyV i (τ x) = σ (K.copyV i x)) :
    K.liftRole hs k i '' K.frame k T τ = (P).frame k (K.copySet i T) σ := by
  have fix (x) : σ (K.copyV i x) = K.copyV i x ↔ τ x = x := by rw [← agree,(K.copyV_injective i).eq_iff]
  ext a; constructor
  · rintro ⟨b,hb,rfl⟩; apply ((P).mem_frame_iff hk).mpr
    rcases (K.mem_frame_iff hk).mp hb with ⟨x,hx,rfl⟩ | ⟨c,hc,hf,rfl⟩ | ⟨x,hx,y,h,j,rfl⟩
    · exact .inl ⟨_,(K.copyV_mem_copySet ..).mpr hx,rfl⟩
    · let c' : (P).Cell := ⟨K.copyV i c.val,(K.isCell_copyV_iff hs i _).mpr (.inr c.prop)⟩
      exact .inr (.inl ⟨c',(K.copyV_mem_copySet ..).mpr hc,(fix c.val).mpr hf,rfl⟩)
    · exact .inr (.inr ⟨_,(K.copyV_mem_copySet ..).mpr hx,_,(K.joinGraph_adj_copyV ..).mpr h,j,
        K.liftRole_fromEnd hs hk i h j⟩)
  · intro ha
    rcases ((P).mem_frame_iff hk).mp ha with ⟨v,hv,rfl⟩ | ⟨c,hc,hf,rfl⟩ | ⟨v,hv,w,h,j,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := (K.mem_copySet ..).mp hv
      exact ⟨K.center k x,(K.center_mem_frame ..).mpr (K.mem_around.mpr (.inl hx)),rfl⟩
    · obtain ⟨x,hx,he⟩ := (K.mem_copySet ..).mp hc
      let d : K.Cell := ⟨x,hT.cells x hx⟩
      refine ⟨K.short k d,⟨hx,(fix x).mp (by rw [he]; exact hf)⟩,?_⟩
      apply congrArg ((P).short k); exact Subtype.ext he
    · obtain ⟨x,hx,rfl⟩ := (K.mem_copySet ..).mp hv
      obtain ⟨y,hy,rfl⟩ := (K.adj_copyV_other_iff i x (fun he => K.tip0_notMem_region hT (he ▸ hx)) w).mp h
      exact ⟨K.fromEnd k x y j,K.fromEnd_mem_frame hk τ hx hy j,K.liftRole_fromEnd hs hk i hy j⟩

theorem image_body_copySet (hk : 0 < k) (i : Fin s) {T : Finset K.A} (hT : K.Region T) :
    K.liftRole hs k i '' K.body k T = (P).body k (K.copySet i T) := by
  rw [← K.frame_id k T,← (P).frame_id k (K.copySet i T)]
  exact K.image_frame_copySet hs hk i hT (fun _ => rfl)

private def imageEqEquiv {X Y : Type*} (f : X → Y) (hf : Injective f) {S : Set X} {U : Set Y} (he : f '' S = U) :
    S ≃ U := Set.BijOn.equiv f (he ▸ hf.injOn.bijOn_image)

/-- The root label renaming is just `copyV`, also for a reached terminal. -/
def copyAroundEquiv (i : Fin s) {T : Finset K.A} (ht : K.tip0 ∉ T) : ↥(K.around T) ≃ ↥((P).around (K.copySet i T)) :=
  imageEqEquiv (K.copyV i) (K.copyV_injective i) (by
    ext v; change (∃ x ∈ K.around T, K.copyV i x = v) ↔ v ∈ (P).around (K.copySet i T)
    rw [K.around_copySet hs i ht,K.mem_copySet])

@[simp] theorem copyAroundEquiv_val (i : Fin s) {T : Finset K.A} (ht : K.tip0 ∉ T) (x : ↥(K.around T)) :
    (K.copyAroundEquiv hs i ht x).val = K.copyV i x.val := rfl

private def liftRoleInduceIso (hk : 0 < k) (i : Fin s) {S : Set (K.Role k)} {U : Set ((P).Role k)}
    (he : K.liftRole hs k i '' S = U) : K.GraphOn k S ≃g (P).GraphOn k U where
  toEquiv := imageEqEquiv (K.liftRole hs k i) (K.liftRoleCopy hs hk i).injective he
  map_rel_iff' := fun {x y} => TreeCount.adj_iff_of_connected_copy (K.phys_connected hk) ((P).phys_isTree hk).isAcyclic
    (K.liftRoleCopy hs hk i) (a := x.val) (b := y.val)

def copyBodyIso (hk : 0 < k) (i : Fin s) {T : Finset K.A} (hT : K.Region T) :
    K.GraphOn k (K.body k T) ≃g (P).GraphOn k ((P).body k (K.copySet i T)) :=
  K.liftRoleInduceIso hs hk i (K.image_body_copySet hs hk i hT)

def copyFrameIso (hk : 0 < k) (i : Fin s) {T : Finset K.A} (hT : K.Region T) {σ : (P).A → (P).A}
    (hσ : (P).Decoration (K.copySet i T) σ) :
    K.GraphOn k (K.frame k T (K.pullDecoration i σ)) ≃g (P).GraphOn k ((P).frame k (K.copySet i T) σ) :=
  K.liftRoleInduceIso hs hk i (K.image_frame_copySet hs hk i hT (K.copyV_pullDecoration hs i hσ))

@[simp] theorem copyBodyIso_val (hk : 0 < k) (i : Fin s) {T : Finset K.A} (hT : K.Region T) (a : K.body k T) :
    (K.copyBodyIso hs hk i hT a).val = K.liftRole hs k i a.val := rfl

@[simp] theorem copyFrameIso_val (hk : 0 < k) (i : Fin s) {T : Finset K.A} (hT : K.Region T) {σ : (P).A → (P).A}
    (hσ : (P).Decoration (K.copySet i T) σ) (a : K.frame k T (K.pullDecoration i σ)) :
    (K.copyFrameIso hs hk i hT hσ a).val = K.liftRole hs k i a.val := rfl

theorem liftRole_flagPos (k : ℕ) (i : Fin s) {T : Finset K.A} (hT : K.Region T) (x : K.A) :
    K.liftRole hs k i (K.flagPos k T x) = (P).flagPos k (K.copySet i T) (K.copyV i x) := by
  have mem : (K.copyV i x : (P).A) ∈ (K.copySet i T : Finset (P).A) ↔ x ∈ T := K.copyV_mem_copySet i x T
  simp only [flagPos,mem]
  by_cases hx : x ∈ T
  · have hc := hT.cells x hx
    simp only [if_pos hx]; rw [K.anchor_of_cell k hc,(P).anchor_of_cell k ((K.isCell_copyV_iff hs i x).mpr (.inr hc))]; rfl
  · simp only [if_neg hx]; rfl

theorem liftRole_framePos (hk : 0 < k) (i : Fin s) {T : Finset K.A} (hT : K.Region T) {σ : (P).A → (P).A}
    (hσ : (P).Decoration (K.copySet i T) σ) (x : K.A) :
    K.liftRole hs k i (K.framePos k T (K.pullDecoration i σ) x) = (P).framePos k (K.copySet i T) σ (K.copyV i x) := by
  have eq := K.copyV_pullDecoration hs i hσ x
  have fix : σ (K.copyV i x) = K.copyV i x ↔ K.pullDecoration i σ x = x := by rw [← eq,(K.copyV_injective i).eq_iff]
  have mem : (K.copyV i x : (P).A) ∈ (K.copySet i T : Finset (P).A) ↔ x ∈ T := K.copyV_mem_copySet i x T
  simp only [framePos,mem,fix]; by_cases hx : x ∈ T
  · simp only [if_pos hx]; by_cases hf : K.pullDecoration i σ x = x
    · simp only [if_pos hf]
      have hc := hT.cells x hx
      rw [K.anchor_of_cell k hc,(P).anchor_of_cell k ((K.isCell_copyV_iff hs i x).mpr (.inr hc))]; rfl
    · simp only [if_neg hf]; rw [← eq]
      exact K.liftRole_fromEnd hs hk i (((K.decoration_pull hs i hσ).internal x hf).2.2) _
  · simp only [if_neg hx]; rfl

theorem copyBodyIso_flagRoot (hk : 0 < k) (i : Fin s) {T : Finset K.A} (hT : K.Region T) (r : ↥(K.around T)) :
    K.copyBodyIso hs hk i hT (K.flagRoot k T r) = (P).flagRoot k (K.copySet i T) (K.copyAroundEquiv hs i (K.tip0_notMem_region hT) r) :=
  Subtype.ext (K.liftRole_flagPos hs k i hT r.val)

theorem copyFrameIso_frameRoot (hk : 0 < k) (i : Fin s) {T : Finset K.A} (hT : K.Region T) {σ : (P).A → (P).A}
    (hσ : (P).Decoration (K.copySet i T) σ) (r : ↥(K.around T)) :
    K.copyFrameIso hs hk i hT hσ (K.frameRoot hk (K.decoration_pull hs i hσ) r) =
    (P).frameRoot hk hσ (K.copyAroundEquiv hs i (K.tip0_notMem_region hT) r) :=
  Subtype.ext (K.liftRole_framePos hs hk i hT hσ r.val)

/-- Equivalence of the actual avoidance tests, not of tests for a decorated actual graph. -/
theorem flagAmple_copySet_iff {V : Type*} {G : SimpleGraph V} (hk : 0 < k) (i : Fin s) {T : Finset K.A}
    (hT : K.Region T) (m : ℕ) (v : ↥((P).around (K.copySet i T)) → V) :
    K.FlagAmple k T G m (v ∘ K.copyAroundEquiv hs i (K.tip0_notMem_region hT)) ↔ (P).FlagAmple k (K.copySet i T) G m v :=
  Ample.rename_iff _ _ (K.copyBodyIso_flagRoot hs hk i hT) v

/-- Exact equivalence on maps of the two *decorated* sampling frames. -/
theorem flagEvent_copySet_iff {V : Type*} {G : SimpleGraph V} (hk : 0 < k) (i : Fin s) {T : Finset K.A}
    (hT : K.Region T) {σ : (P).A → (P).A} (hσ : (P).Decoration (K.copySet i T) σ) (m : ℕ) (f : ↥((P).frame k (K.copySet i T) σ) → V) :
    (P).FlagEvent k (K.copySet i T) σ G m f ↔ K.FlagEvent k T (K.pullDecoration i σ) G m (f ∘ K.copyFrameIso hs hk i hT hσ) := by
  rw [(P).flagEvent_iff hk hσ,K.flagEvent_iff hk (K.decoration_pull hs i hσ),← K.flagAmple_copySet_iff hs hk i hT]
  apply iff_of_eq; congr 1; funext r
  exact congrArg f (K.copyFrameIso_frameRoot hs hk i hT hσ r).symm

theorem flagRare_copySet_iff {β : ℝ} (H : HostSeq β) (hk : 0 < k) (i : Fin s) {T : Finset K.A} (hT : K.Region T)
    {σ : (P).A → (P).A} (hσ : (P).Decoration (K.copySet i T) σ) :
    (P).FlagRare k H (K.copySet i T) σ ↔ K.FlagRare k H T (K.pullDecoration i σ) := by
  apply exists_congr; intro m
  let e := K.copyFrameIso hs hk i hT hσ
  have trees := K.frame_isTree hk hT (K.pullDecoration i σ)
  have treep := e.connected_iff.mp trees.connected
  have tp : ((P).GraphOn k ((P).frame k (K.copySet i T) σ)).IsTree := ⟨treep,((P).phys_isTree hk).isAcyclic.induce _⟩
  rw [← H.rare_lift_iff trees tp e.toCopy]
  apply iff_of_eq; congr 1; funext n f; exact propext (K.flagEvent_copySet_iff hs hk i hT hσ m f)

/-- Rarity in the parent from the eligible decorated child hypothesis. -/
theorem flagRare_of_hub_notMem {β : ℝ} (H : HostSeq β) (hk : 0 < k)
    (child : ∀ T, K.Region T → ∀ τ, K.Decoration T τ → K.FlagRare k H T τ)
    {I : Finset (P).A} (hI : (P).Region I) (hh : K.hub s ∉ I) {σ : (P).A → (P).A} (hσ : (P).Decoration I σ) :
    (P).FlagRare k H I σ := by
  obtain ⟨i,T,hT,_,rfl⟩ := K.region_away_descend hs hI hh
  exact (K.flagRare_copySet_iff hs H hk i hT hσ).mpr (child T hT _ (K.decoration_pull hs i hσ))

/-- For an ordinary parent flag only *ordinary* child rarity is needed. -/
theorem flagRare_id_of_hub_notMem {β : ℝ} (H : HostSeq β) (hk : 0 < k)
    (child : ∀ T, K.Region T → K.FlagRare k H T id) {I : Finset (P).A} (hI : (P).Region I) (hh : K.hub s ∉ I) :
    (P).FlagRare k H I id := by
  obtain ⟨i,T,hT,_,rfl⟩ := K.region_away_descend hs hI hh
  apply (K.flagRare_copySet_iff hs H hk i hT ((P).decoration_id _)).mpr
  rw [pullDecoration_id]; exact child T hT

end Erdos571.Upper.Kernel
