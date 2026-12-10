import Submission.Local4Orbit

/-! # The geometric inequalities before and after averaging

An eight-set's statistic is one when it cannot be tiled by two disjoint present
four-sets. A selected three-set and tiles of both remaining eight-sets would give five
actual disjoint members. These statistics never assert invariance of the families.
-/
namespace Erdos1020.Local4
open Finset
set_option linter.unnecessarySeqFocus false

theorem move_pocket (g : G) (p : Bin) : move g (pocket p) = pocket (rebin (blocks g) p) := by
  ext w; obtain ⟨v,rfl⟩ := (vert g).surjective w
  change (vert g).toEmbedding v ∈ _ ↔ _
  rw [mem_map']; simp [pocket,bin_move]
private theorem gap_eq : pocket gap = hole := by decide
private theorem cen_eq : ∀ i, pocket (cen i) = {arm i} := by decide
private theorem block_eq : ∀ i, pocket (cen i) ∪ pocket (tail i) = block i := by decide
@[simp] theorem move_hole (g : G) : move g hole = hole := by
  rw [← gap_eq,move_pocket]; rfl
@[simp] theorem vert_arm (g : G) (i : B) : vert g (arm i) = arm (blocks g i) := by
  have h := move_pocket g (cen i)
  change move g (pocket (cen i)) = pocket (cen (blocks g i)) at h
  simpa [cen_eq,move] using h
@[simp] theorem move_block (g : G) (i : B) : move g (block i) = block (blocks g i) := by
  rw [← block_eq,← block_eq,move,map_union]; change move g _ ∪ move g _ = _
  rw [move_pocket,move_pocket]; rfl
@[simp] theorem move_centers (g : G) : move g centers = centers := by
  ext w; constructor
  · rintro hw; obtain ⟨v,hv,rfl⟩ := mem_map.mp hw; obtain ⟨i,rfl⟩ := FrameLabels.mem_centers.mp hv
    exact FrameLabels.mem_centers.mpr ⟨_,(vert_arm g i).symm⟩
  · intro hw; obtain ⟨i,rfl⟩ := FrameLabels.mem_centers.mp hw
    obtain ⟨i,rfl⟩ := (blocks g).surjective i
    exact mem_map.mpr ⟨_,FrameLabels.mem_centers.mpr ⟨i,rfl⟩,vert_arm g i⟩

theorem prio_move (g : G) {x y : V} (hp : Priority y x) : Priority (vert g y) (vert g x) := by
  have hh : move g (hole ∪ centers) = hole ∪ centers := by rw [move,map_union]; exact congrArg₂ _ (move_hole g) (move_centers g)
  unfold Priority at *; rw [← hh]; exact ⟨mem_map_of_mem _ hp.1,fun h ↦ hp.2 ((Finset.mem_map' _).mp h)⟩

theorem width_move (g : G) (e : Edge) : width (move g e) = width e := by
  have he : FrameLabels.support (r:=4) (m:=4) (move g e) = (FrameLabels.support (r:=4) (m:=4) e).map (blocks g).toEmbedding := by
    ext i; obtain ⟨i,rfl⟩ := (blocks g).surjective i
    change _ ↔ (blocks g).toEmbedding i ∈ _; rw [mem_map']
    simp only [FrameLabels.support,Width.blockSupport,mem_filter,mem_univ,true_and]
    change ¬ Disjoint (move g e) (block (blocks g i)) ↔ ¬ Disjoint e (block i)
    rw [← move_block,disjoint_map]
  exact (congrArg card he).trans (card_map _)

def Tile (R : Fam) (e : Edge) : Prop := ∃ b ∈ R, ∃ c ∈ R, Disjoint b c ∧ b ∪ c = e

noncomputable def obs (A R : Fam) (e : Edge) : ℚ := by
  classical
  exact if e.card = 3 then (if e ∈ A then 1 else 0) else if e.card = 4 then
    (if e ∈ R then 0 else 1) else (if Tile R e then 0 else 1)
noncomputable abbrev score (A R : Fam) := avg (obs A R)

theorem score_congr (A R : Fam) {e d : Edge} (h : key e = key d) : score A R e = score A R d := avg_key h _

private theorem tile_parts {R : Fam} {a b c : Edge} (hf : a ∈ R) (hg : b ∈ R)
    (hd : Disjoint a b) (hu : a ∪ b = c) : Tile R c := ⟨a,hf,b,hg,hd,hu⟩

private theorem no_tiles {A R : Fam} (h : Admissible A R) {a u v : Edge} (ha : a ∈ A)
    (d₁ : Disjoint a u) (d₂ : Disjoint a v) (d₃ : Disjoint u v) (tu : Tile R u) (tv : Tile R v) : False := by
  obtain ⟨b,hb,c,hc,bc,rfl⟩ := tu; obtain ⟨d,hd,e,he,de,rfl⟩ := tv
  simp only [disjoint_union_left,disjoint_union_right] at d₁ d₂ d₃
  apply h.noFive [a,b,c,d,e] rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro _ (rfl|rfl|rfl|rfl|rfl)
    all_goals simp_all only [mem_union,true_or,or_true]
  · simp [List.pairwise_cons]; tauto

theorem score_lo (A R : Fam) (e : Edge) : 0 ≤ score A R e := by
  rw [← expect_const 0]; apply expect_mono; intro g
  classical
  unfold obs; split_ifs <;> decide
theorem score_hi (A R : Fam) (e : Edge) : score A R e ≤ 1 := by
  rw [← expect_const 1]; apply expect_mono; intro g
  classical
  unfold obs; split_ifs <;> decide

theorem splitRow (A R : Fam) {u b c : Edge}
    (hu : u.card = 8) (hb : b.card = 4) (hc : c.card = 4)
    (hd : Disjoint b c) (he : b ∪ c = u) : score A R u ≤ score A R b + score A R c := by
  rw [score,avg,avg,avg,← expect_add]; apply expect_mono; intro g; classical
  have him (h₁ : move g b ∈ R) (h₂ : move g c ∈ R) : Tile R (move g u) :=
    tile_parts h₁ h₂ ((disjoint_map _).mpr hd) (by rw [← he]; exact (map_union b c).symm)
  simp only [obs,card_map,hu,hb,hc]; split_ifs <;> norm_num at * <;> tauto

theorem matchRow {A R : Fam} (h : Admissible A R) {a u v : Edge}
    (ha : a.card = 3) (hu : u.card = 8) (hv : v.card = 8)
    (d₁ : Disjoint a u) (d₂ : Disjoint a v) (d₃ : Disjoint u v) :
    score A R a ≤ score A R u + score A R v := by
  rw [score,avg,avg,avg,← expect_add]; apply expect_mono; intro g; classical
  have hm := no_tiles h (a:=move g a) (u:=move g u) (v:=move g v) (d₁:=(disjoint_map _).mpr d₁)
    (d₂:=(disjoint_map _).mpr d₂) (d₃:=(disjoint_map _).mpr d₃)
  simp only [obs,card_map,ha,hu,hv]; split_ifs <;> norm_num at * <;> tauto

theorem holeRow {A R : Fam} (h : Admissible A R) : score A R hole = 0 := by
  classical
  unfold score avg; conv_rhs => rw [← expect_const 0]
  congr 1; funext g; rw [move_hole]; simp [obs,show hole.card = 3 by decide,h.noHole]
theorem armRow {A R : Fam} (h : Admissible A R) (i : B) : score A R (insert (arm i) hole) = 0 := by
  classical
  unfold score avg; conv_rhs => rw [← expect_const 0]
  congr 1; funext g; have hc : ∀ i : B, (insert (arm i) hole).card = 4 := by decide
  simp only [move,map_insert,Equiv.coe_toEmbedding]; change obs A R (insert (vert g _) (move g hole)) = _
  simp [vert_arm,move_hole,obs,hc,h.hasArm]
theorem blockRow {A R : Fam} (h : Admissible A R) (i : B) : score A R (block i) = 0 := by
  classical
  unfold score avg; conv_rhs => rw [← expect_const 0];
  congr 1; funext g; have hc : ∀ j : B, (block j).card = 4 := by decide
  simp [move_block,obs,hc,h.hasBlock]
theorem doubleBlockRow {A R : Fam} (h : Admissible A R) (i j : B) (hd : Disjoint (block i) (block j))
    (hc : (block i ∪ block j).card = 8) : score A R (block i ∪ block j) = 0 := by
  apply le_antisymm _ (score_lo ..)
  have hb : ∀ k : B, (block k).card = 4 := by decide
  simpa only [blockRow h,add_zero] using splitRow A R hc (hb i) (hb j) hd rfl

theorem nonarmRow {A R : Fam} (h : OneArm A R) (x : V) (hx : x ∉ hole ∪ centers)
    (hc : (insert x hole).card = 4) : score A R (insert x hole) = 1 := by
  classical
  unfold score avg; conv_rhs => rw [← expect_const 1]
  congr 1; funext g
  have hh : move g (insert x hole) = insert (vert g x) hole := by rw [move,map_insert]; exact congrArg _ (move_hole g)
  have hp := (prio_move g (x:=x) (y:=16) ⟨by decide,hx⟩).2
  have hn : move g (insert x hole) ∉ R := hh ▸ h.nonarm _ hp
  simp only [obs,card_map,hc,show ¬4=3 by decide,if_false,if_true,hn]

theorem awayRow {A R : Fam} (h : OneArm A R) (e : Edge) (dh : Disjoint e hole) (dc : Disjoint e centers)
    (hc : e.card = 3 ∨ e.card = 4) : score A R e = if e.card = 3 then 0 else 1 := by
  classical
  unfold score avg; conv_rhs => rw [← expect_const (if e.card = 3 then 0 else 1)]
  congr 1; funext g
  have hh : move g e ∉ A ∪ R := fun he ↦ h.away _ he
    (move_hole g ▸ (disjoint_map _).mpr dh) (move_centers g ▸ (disjoint_map _).mpr dc)
  simp only [mem_union,not_or] at hh; rcases hc with hc|hc <;> simp [obs,card_map,hc,hh]

theorem upRow {A R : Fam} (h : Admissible A R) (a : Edge) (x : V) (hx : x ∉ a)
    (ha : a.card = 3) : score A R a + score A R (insert x a) ≤ 1 := by
  rw [score,avg,avg,← expect_add,← expect_const 1]; apply expect_mono; intro g; classical
  have he : (insert x a).card = 4 := by simp [hx,ha]
  have hm (hp : move g a ∈ A) : move g (insert x a) ∈ R := by
    rw [move,map_insert]; apply h.shadow _ hp; exact fun h ↦ hx ((mem_map' _).mp h)
  simp only [obs,card_map,ha,he]; split_ifs <;> norm_num at * <;> tauto

private theorem tile_shift {R} (hs : Shifts R Priority) {e : Edge} {x y}
    (hx : x ∈ e) (hy : y ∉ e) (hp : Priority y x) (ht : Tile R e) : Tile R (insert y (e.erase x)) := by
  obtain ⟨b,hb,c,hc,hd,rfl⟩ := ht
  have hyb : y ∉ b := fun h ↦ hy (mem_union_left _ h)
  have hyc : y ∉ c := fun h ↦ hy (mem_union_right _ h)
  rcases mem_union.mp hx with hx|hx
  · have hxc := disjoint_left.mp hd hx
    refine ⟨_,hs b hb x hx y hyb hp,c,hc,disjoint_insert_left.mpr ⟨hyc,hd.mono_left (erase_subset ..)⟩,?_⟩
    rw [Finset.erase_union_distrib,Finset.erase_eq_of_notMem hxc,insert_union]
  · have hxb := disjoint_right.mp hd hx
    refine ⟨b,hb,_,hs c hc x hx y hyc hp,disjoint_insert_right.mpr ⟨hyb,hd.mono_right (erase_subset ..)⟩,?_⟩
    rw [Finset.erase_union_distrib,Finset.erase_eq_of_notMem hxb,union_insert]

theorem shiftRow {A R : Fam} (h : OneArm A R) (e : Edge) (x y : V) (hx : x ∈ e) (hy : y ∉ e)
    (hp : Priority y x) : let d := insert y (e.erase x)
    if e.card = 3 then score A R e ≤ score A R d else score A R d ≤ score A R e := by
  classical
  dsimp only; let d := insert y (e.erase x)
  have hdc : d.card = e.card := by simp [d,Finset.notMem_mono (erase_subset ..) hy,card_erase_of_mem hx]; have := card_pos.mpr ⟨_,hx⟩; omega
  have him (g : G) : move g d = insert (vert g y) ((move g e).erase (vert g x)) := by simp [move,d,map_erase]
  have xm (g : G) : vert g x ∈ move g e := mem_map_of_mem _ hx
  have ym (g : G) : vert g y ∉ move g e := fun h ↦ hy ((mem_map' _).mp h)
  change if e.card = 3 then score A R e ≤ score A R d else score A R d ≤ score A R e
  split_ifs with hs <;> apply expect_mono <;> intro g
  · have hm (he : move g e ∈ A) : move g d ∈ A := him g ▸ h.beforeShort _ he _ (xm g) _ (ym g) (prio_move g hp)
    simp only [obs,card_map,hdc,hs]; split_ifs <;> norm_num at * <;> tauto
  · have hm (he : move g e ∈ R) : move g d ∈ R := him g ▸ h.beforeFull _ he _ (xm g) _ (ym g) (prio_move g hp)
    have ht (he : Tile R (move g e)) : Tile R (move g d) := him g ▸ tile_shift h.beforeFull (xm g) (ym g) (prio_move g hp) he
    simp only [obs,card_map,hdc,hs,if_false]; split_ifs <;> norm_num at * <;> tauto

end Erdos1020.Local4
