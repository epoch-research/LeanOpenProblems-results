import Submission.E66IncidenceGrid

namespace E66Incidence
open E66Layout E66Calendar

private def partialPair {w d g h : ℕ} {L M : Layout} (hg : g ≤ h) (hh : h ≤ d)
    (F : Form w d L (d+g)) (H : Form w d M (d+h))
    (ef : F.mat = Matching.mix d g (hg.trans hh)) (eh : H.mat = Matching.mix d h hh)
    (sync : ∀ i, h ≤ i → i < d → (One L w i (d+i) ∧ One M w i (d+i)) ∨
      ∃ s, w = 2*s ∧ TwinAt L s i (d+i) ∧ TwinAt M s i (d+i)) : Overlay L M w where
  a := d+g
  b := d+h
  p := F.mat
  q := H.mat
  oldHalf := F.half
  newHalf := H.half
  nested := by omega
  old _ hi := F.placed hi
  new _ hi := .inl (H.placed hi)
  internal i hi hy := by
    let j := F.mat.y i
    let k := H.mat.x j
    have yr := F.mat.yr i hi
    have yb : j < 2*(d+h) := by dsimp [j]; omega
    have hk : k < d+h := H.mat.xr _ hy yb
    have inv : H.mat.y k = j := H.mat.yx _ hy yb
    change (One L w i j ∧ One M w k j) ∨ (k=i ∧ ∃ s, w=2*s ∧ TwinAt L s i j ∧ TwinAt M s i j)
    by_cases high : 2*d ≤ j
    · left
      have scalar {a : ℕ} {L : Layout} (E : Form w d L a) {i : ℕ} (hi : i<a)
          (h : 2*d ≤ E.mat.y i) : One L w i (E.mat.y i) := by
        rcases E.placement hi with he | ⟨_,_,eq⟩
        · exact he
        · omega
      exact ⟨scalar F hi high, inv ▸ scalar H hk (inv.symm ▸ high)⟩
    · have eq : j = Matching.mixY d g i := by simp [j,ef,Matching.mix]
      have tail : j=d+i ∧ h ≤ i ∧ i < d := by
        change d+h ≤ j at hy
        unfold Matching.mixY at eq; split_ifs at eq <;> omega
      have ix : k=i := by simp [k,eh,Matching.mix,Matching.mixX,tail.1,show d+i<2*d by omega]
      rw [ix,tail.1]
      rcases sync i tail.2.1 tail.2.2 with h | h
      · exact .inl h
      · exact .inr ⟨rfl,h⟩

def mergePair {w d g h : ℕ} (hg : g ≤ h) (hh : h ≤ d) : Overlay (merge w d g) (merge w d h) (2*w) :=
  partialPair hg hh (Form.ofMerge (hg.trans hh)) (Form.ofMerge hh) rfl rfl (fun i hl hi => .inr ⟨w,rfl,by
    constructor <;> intro t ht <;> apply mem_merge_links.mpr <;> right <;> right <;>
      exact ⟨2*i+t,by omega,by omega,by congr 1; omega⟩⟩)

def growPair {w d g h : ℕ} (hg : g ≤ h) (hh : h ≤ d) : Overlay (grow w d g) (grow w d h) w :=
  partialPair hg hh (Form.ofGrow (hg.trans hh)) (Form.ofGrow hh) rfl rfl (fun i hl hi => .inl
    ⟨mem_grow_links.mpr (.inr (.inr ⟨i,hg.trans hl,hi,rfl⟩)), mem_grow_links.mpr (.inr (.inr ⟨i,hl,hi,rfl⟩))⟩)

/-- Includes old sorts with arbitrarily permuted partners, even a one-slot seam. -/
def uniformIncoming {w d : ℕ} {M : Layout} (hw : 0 < w) (σ : Equiv.Perm (Fin d))
    (H : Incoming M w d) : Overlay (uniform w d σ) M w where
  a := d
  b := H.b
  p := Matching.uniform σ
  q := H.q
  oldHalf := rfl
  newHalf := H.half
  nested := H.atLeast
  old _ hi := .inl (Form.uniform_one σ hi)
  new i hi := (H.placed i hi).imp Or.inl id
  internal i hi hlow := by
    left; refine ⟨Form.uniform_one _ hi,?_⟩
    let j := (Matching.uniform σ).y i
    have yb : j < 2*d := ((Matching.uniform σ).yr i hi).2
    have hj : j < 2*H.b := by have := H.atLeast; omega
    have he := H.q.yx _ hlow hj
    rcases H.placed _ (H.q.xr _ hlow hj) with hn | ⟨_,_,ht⟩
    · rwa [he] at hn
    · rw [he] at ht; change 2*(d*w) ≤ j/2*(2*w) at ht; have hb : j / 2 < d := by omega
      have := Nat.mul_lt_mul_of_pos_right hb (by omega : 0 < 2*w)
      rw [show d*(2*w)=2*(d*w) by ring] at this
      omega

/-- Obtain the complete incoming grid from the actual right snapshot (including sorts). -/
theorem incoming (m : Mode) (w u : ℕ) : Nonempty (Incoming (m.snapshot w u) w m.input) := by
  by_cases hu : u < m.promotions
  · rw [Mode.snapshot_mix w hu.le]
    cases m with
    | merge d => exact ⟨Incoming.merge (w := w) hu.le⟩
    | grow d => exact ⟨Incoming.grow (w := w) hu.le⟩
    | single => change u<1 at hu; rw [show u=0 by omega,Mode.mix_zero]; exact ⟨Incoming.uniform ..⟩
  · rw [Mode.snapshot_sort w (by omega : m.promotions ≤ u),Mode.sortLayout]
    cases m with
    | merge d => exact ⟨Incoming.wideSort ..⟩
    | single => exact ⟨Incoming.wideSort ..⟩
    | grow d =>
      refine ⟨Incoming.same _ w d (2*d) (by omega) rfl (.uniform _) (fun _ h => Form.uniform_one _ h)⟩

theorem merge_output_form {d w u : ℕ} : ∃ a, Nonempty (Form (2*w) d ((Mode.merge d).snapshot w u) a) := by
  by_cases hu : u < (Mode.merge d).promotions
  · rw [Mode.snapshot_mix w hu.le]; exact ⟨_,⟨Form.ofMerge hu.le⟩⟩
  · rw [Mode.snapshot_sort w (by omega : (Mode.merge d).promotions ≤ u)]; exact ⟨_,⟨.sort _ rfl⟩⟩

theorem grow_output_form {d w u : ℕ} : ∃ a, Nonempty (Form w d ((Mode.grow d).snapshot w u) a) := by
  by_cases hu : u < (Mode.grow d).promotions
  · rw [Mode.snapshot_mix w hu.le]; exact ⟨_,⟨Form.ofGrow hu.le⟩⟩
  · rw [Mode.snapshot_sort w (by omega : (Mode.grow d).promotions ≤ u)]; exact ⟨_,⟨.sort _ rfl⟩⟩

inductive Geometry (L M : Layout) : Prop where
  | matched (w : ℕ) (pos : 0 < w) (D : Overlay L M w) : Geometry L M
  | above (w d : ℕ) (pos : 0 < w) (H : Incoming M w d) (sep : 2*L.half ≤ M.half) (maxOld : ∀ e ∈ L.links, e.bits ≤ w) : Geometry L M

private theorem single_zero {w u : ℕ} (hu : u < Mode.single.promotions) :
    Mode.single.snapshot w u = uniform w 1 (.refl _) := by
  change u<1 at hu; rw [show u=0 by omega,Mode.snapshot_zero]; rfl

theorem within (m : Mode) {w u v : ℕ} (hw : 0 < w) (huv : u ≤ v) :
    Geometry (m.snapshot w u) (m.snapshot w v) := by
  by_cases hv : v < m.promotions
  · have hu := huv.trans_lt hv
    cases m with
    | single => rw [single_zero hu,single_zero hv]; exact .matched _ hw (uniformIncoming hw _ (Incoming.uniform ..))
    | merge d => rw [Mode.snapshot_mix w hu.le,Mode.snapshot_mix w hv.le]; exact .matched _ (by omega) (mergePair huv hv.le)
    | grow d => rw [Mode.snapshot_mix w hu.le,Mode.snapshot_mix w hv.le]; exact .matched _ hw (growPair huv hv.le)
  · have he := Mode.snapshot_sort (m := m) w (by omega : m.promotions ≤ v)
    rw [he,Mode.sortLayout]
    cases m with
    | merge d =>
      obtain ⟨a,⟨F⟩⟩ := merge_output_form (w := w) (u := u) (d := d)
      exact .matched _ (by omega) (adjacent (by omega) F (Incoming.uniform ..))
    | grow d =>
      obtain ⟨a,⟨F⟩⟩ := grow_output_form (w := w) (u := u) (d := d)
      exact .matched _ hw (adjacent hw F (Incoming.uniform ..))
    | single =>
      by_cases hu : u < Mode.single.promotions
      · rw [single_zero hu]; exact .above _ _ hw (Incoming.wideSort ..) (by simp [Mode.outWidth,Mode.output,uniform]) (fun _ h => (uniform_width h).le)
      · rw [Mode.snapshot_sort w (by omega : Mode.single.promotions ≤ u),Mode.sortLayout]
        exact .matched (2*w) (by omega) (uniformIncoming (by omega : 0 < 2*w) _ (Incoming.uniform ..))

theorem neighbor (C : Shape) (n u v : ℕ) : Geometry (C.snapshot n u) (C.snapshot (n+1) v) := by
  obtain ⟨H⟩ := incoming (C.mode (n+1)) (C.w (n+1)) v
  change Incoming (C.snapshot (n+1) v) _ _ at H
  rw [(C.mode_axes _).1, ← (C.mode_axes n).2.1,← (C.mode_axes n).2.2] at H
  change Geometry ((C.mode n).snapshot (C.w n) u) _
  cases hm : C.mode n with
  | merge d =>
    rw [hm] at H
    obtain ⟨a,⟨F⟩⟩ := merge_output_form (d := d) (u := u) (w := C.w n)
    exact .matched _ (by have := C.w_pos n; omega) (adjacent (by have := C.w_pos n; omega) F H)
  | grow d =>
    rw [hm] at H
    obtain ⟨a,⟨F⟩⟩ := grow_output_form (d := d) (u := u) (w := C.w n)
    exact .matched _ (C.w_pos n) (adjacent (C.w_pos n) F H)
  | single =>
    rw [hm] at H
    by_cases hu : u < Mode.single.promotions
    · rw [single_zero hu]; refine .above _ _ (Mode.outWidth_pos _ (C.w_pos n)) H ?_ (by intro e he; rw [uniform_width he]; change C.w n ≤ 2*C.w n; omega)
      rw [H.half]; change 2*(1*C.w n) ≤ H.b*(2*C.w n)
      have := H.atLeast; change 1 ≤ H.b at this; nlinarith [Nat.mul_le_mul_right (2*C.w n) this]
    · rw [Mode.snapshot_sort _ (by omega : Mode.single.promotions ≤ u),Mode.sortLayout]
      exact .matched _ (Mode.outWidth_pos _ (C.w_pos n)) (uniformIncoming (Mode.outWidth_pos _ (C.w_pos n)) _ H)

theorem above_of_gap (C : Shape) {m n u v : ℕ} (h : m+2 ≤ n) : 2*(C.snapshot m u).half ≤ (C.snapshot n v).half := by
  have h1 := (C.snapshot_half_bounds m u).2
  have h2 := (C.snapshot_half_bounds n v).1
  have h3 : s (m+2) ≤ s n := Nat.pow_le_pow_right (by decide) h
  simp only [s,pow_succ] at h3 h1 h2
  omega

/-- Unrestricted ordered absolute epochs; no hypothesis on the distance between rises. -/
theorem epochs (C : Shape) {e f : ℕ} (hef : e ≤ f) : Geometry (C.layout e) (C.layout f) := by
  have ord : C.roundOf e ≤ C.roundOf f := by
    by_contra! h
    have h1 := ((C.roundOf_eq_iff f _).1 rfl).2
    have h2 := ((C.roundOf_eq_iff e _).1 rfl).1
    have h3 : C.first (C.roundOf f+1) ≤ C.first (C.roundOf e) := C.first_strictMono.monotone h
    omega
  change Geometry (C.snapshot (C.roundOf e) (C.stepOf e)) (C.snapshot (C.roundOf f) (C.stepOf f))
  rcases eq_or_lt_of_le ord with he | he
  · have h1 := (C.coordinates e).2; have h2 := (C.coordinates f).2; rw [he] at h1 ⊢
    exact within _ (C.w_pos _) (by omega)
  by_cases h : C.roundOf f = C.roundOf e+1
  · rw [h]; exact neighbor ..
  · obtain ⟨H⟩ := incoming (C.mode (C.roundOf f)) (C.w (C.roundOf f)) (C.stepOf f)
    refine .above _ _ (C.w_pos _) H (above_of_gap C (by omega)) ?_
    intro l hl; rcases C.snapshot_width hl with e | e <;> rw [e] <;> exact C.w_monotone (by omega)

end E66Incidence
