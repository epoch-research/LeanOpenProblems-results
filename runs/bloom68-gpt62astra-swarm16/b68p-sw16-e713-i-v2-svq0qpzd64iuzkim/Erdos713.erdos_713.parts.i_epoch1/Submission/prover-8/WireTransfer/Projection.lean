import Submission.WireTransfer.Frame

/-!
# Ordinary labels in the projection of an anti-Fano frame

The input is a line `r` and two points `U,V`, all with the *same* original label type.
`ProjData` only records flags of lookups that actually succeeded. In particular even at
coincident arguments no uniqueness is built into the data. We bound triples admitting
**any** footprint with a collision; undefined triples are never charged as collisions.

The genericity test exposes `U`, then `V`, then `r`. The one dependent collision in the
middle stage is between `p0 = XY ∩ UV` and a line of the `V`-star. Conditioning on a line
`l` through `U`, `p0` is fixed and is different from the label `l` by looplessness. So
there is at most one possible `V` on both `l` and the line *labelled* `p0`.
-/

namespace Erdos713.WT

variable {P : Type*} {R : P → P → Prop}

/-- A witness for the defined projection lookups. No distinctness assumptions on
`r,U,V` or on any of the stored labels. The optional index `none` is the zero track. -/
@[ext] structure ProjData (F : Frame R) (r U V : P) where
  axis : P
  ray : Fin 7 → P
  out : Fin 7 → P
  x : Option (Fin 7) → P
  p0 : P
  tip : P
  u_axis : R U axis
  v_axis : R V axis
  u_ray : ∀ i, R U (ray i)
  pt_ray : ∀ i, R (F.pt i) (ray i)
  v_out : ∀ i, R V (out i)
  pt_out : ∀ i, R (F.pt i) (out i)
  x_r : ∀ k, R (x k) r
  x_axis : R (x none) axis
  x_ray : ∀ i, R (x (some i)) (ray i)
  p0_g : R p0 (F.ln 6)
  p0_axis : R p0 axis
  tip_g : R tip (F.ln 6)
  tip_h : R tip (ray 6)

/-- Center (`none`), marked leaf (`some none`), and the seven frame leaves. -/
abbrev ProjSlot := Option (Option (Fin 7))
/-- A four-track star, with the same option convention. -/
abbrev ProjTermSlot := Option (Option (Fin 3))
/-- Both full endpoint stars, the terminal four-star, then the two detour interiors. -/
abbrev ProjRole := (Bool × ProjSlot) ⊕ (ProjTermSlot ⊕ Bool)

namespace ProjData

variable {F : Frame R} {r U V : P} (D : ProjData F r U V)

/-- Lines through `U`, including the marked axis. -/
def uLine : Option (Fin 7) → P := fun k => k.elim D.axis D.ray
/-- Output leaves: marked axis or join with a named frame point. -/
def y : Option (Fin 7) → P := fun k => k.elim D.axis D.out

def left : ProjSlot → P := fun k => k.elim r D.x
def right : ProjSlot → P := fun k => k.elim V D.y
/-- Center `XY` and leaves `p0,X,Y,tip`. -/
def terminal : ProjTermSlot → P := fun k =>
  k.elim (F.ln 6) (fun t => t.elim D.p0 (![F.pt 4, F.pt 5, D.tip] : Fin 3 → P))
/-- The fresh labels on `tip — h — Z — VZ`. -/
def pin : Bool → P
  | false => D.ray 6
  | true => F.pt 6

/-- The label of every role to reserve before requesting reroutes. `false` is the
left (input) endpoint. The two rightmost summands are the terminal star and detour. -/
def label : ProjRole → P :=
  Sum.elim (fun bk => bif bk.1 then D.right bk.2 else D.left bk.2) (Sum.elim D.terminal D.pin)

/-- One ordinary injection, not just injections on the two incidence shores. -/
def Ordinary : Prop := Function.Injective D.label

/-- The actual fixed-role embedding, suitable for disjoint-choice gluing. -/
def embedding (h : D.Ordinary) : ProjRole ↪ P := ⟨D.label, h⟩

theorem u_uLine (k) : R U (D.uLine k) := by cases k <;> first | exact D.u_axis | exact D.u_ray _
theorem x_uLine (k) : R (D.x k) (D.uLine k) := by
  cases k <;> first | exact D.x_axis | exact D.x_ray _
theorem v_y (k) : R V (D.y k) := by cases k <;> first | exact D.v_axis | exact D.v_out _

/-- Flags of the unchanged three terminal links, followed by the detour. The last
flag is oriented from `Z` to `VZ`, not through the center `V`. -/
theorem terminal_links : R D.p0 D.axis ∧ R (F.pt 4) (D.out 4) ∧ R (F.pt 5) (D.out 5) ∧
    R D.tip (D.ray 6) ∧ R (F.pt 6) (D.ray 6) ∧ R (F.pt 6) (D.out 6) :=
  ⟨D.p0_axis, D.pt_out 4, D.pt_out 5, D.tip_h, D.pt_ray 6, D.pt_out 6⟩

theorem terminal_flags (k : Option (Fin 3)) : R (D.terminal (some k)) (D.terminal none) := by
  rcases k with _ | k
  · exact D.p0_g
  · fin_cases k
    · exact F.inc 4 6 (by decide)
    · exact F.inc 5 6 (by decide)
    · exact D.tip_g

/-- Orientation of the actual three-edge replacement in an undirected host. -/
theorem detour_adj (K : SimpleGraph P) (h : R ≤ K.Adj) :
    K.Adj D.tip (D.ray 6) ∧ K.Adj (D.ray 6) (F.pt 6) ∧ K.Adj (F.pt 6) (D.out 6) :=
  ⟨h _ _ D.tip_h, (h _ _ (D.pt_ray 6)).symm, h _ _ (D.pt_out 6)⟩

/-- The original labels of all 25 reserved roles. -/
noncomputable def reserved : Finset P := by classical exact Finset.univ.image D.label

/-- The outside list for a reroute allowed to keep just `E` of the reserved roles as
its own endpoints. Its strict interiors must also avoid their own endpoints. -/
noncomputable def blockExcept (E : Finset ProjRole) : Finset P := by
  classical exact (Finset.univ \ E).image D.label

theorem card_reserved (h : D.Ordinary) : D.reserved.card = 25 := by
  classical rw [reserved, Finset.card_image_of_injective _ h, Finset.card_univ]; decide

theorem card_blockExcept (h : D.Ordinary) (E : Finset ProjRole) :
    (D.blockExcept E).card = 25 - E.card := by
  classical
  rw [blockExcept, Finset.card_image_of_injective _ h,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  rfl

theorem label_mem_blockExcept (h : D.Ordinary) (E : Finset ProjRole) (a : ProjRole) :
    D.label a ∈ D.blockExcept E ↔ a ∉ E := by
  classical simp [blockExcept, Finset.mem_image, h.eq_iff]

/-- No reserved role can be reused by a new interior label that avoids the outside
list and the local endpoints. This also applies to the rerouted terminal double step. -/
theorem notMem_reserved_of_avoid {E : Finset ProjRole} {z : P}
    (hz : z ∉ D.blockExcept E) (he : ∀ i ∈ E, z ≠ D.label i) : z ∉ D.reserved := by
  classical
  rintro hm
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
  by_cases hi : i ∈ E
  · exact he i hi rfl
  · exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)

/-- Local endpoints of the terminal `r → g` reroute: five left-star roles and the
five terminal-star roles. The right star, both detour pins, and unused left leaves
are *not* allowed endpoints of this reroute. -/
def terminalEnds : Finset ProjRole := Finset.univ.image (fun bk : Bool × ProjTermSlot =>
  bif bk.1 then Sum.inr (Sum.inl bk.2) else Sum.inl (false, bk.2.map (Option.map diag)))

theorem card_terminalEnds : terminalEnds.card = 10 := by decide

theorem card_terminal_blockers (h : D.Ordinary) : (D.blockExcept terminalEnds).card = 15 := by
  rw [D.card_blockExcept h, card_terminalEnds]

/-- Canonical readings at a generic triple. `terminal_ray` is the identification of
`UP'` with `UZ`, needed to attach the terminal fourth incoming leaf. -/
structure Lookups (join meet : P → P → P) : Prop where
  axis : join U V = D.axis
  ray : ∀ i, join U (F.pt i) = D.ray i
  out : ∀ i, join V (F.pt i) = D.out i
  x : ∀ k, meet r (D.uLine k) = D.x k
  p0 : meet (F.ln 6) D.axis = D.p0
  tip : meet (F.ln 6) (D.ray 6) = D.tip
  terminal_ray : join U D.tip = D.ray 6

end ProjData

namespace Plane

variable [Fintype P] {q : ℕ} (G : Plane P q)

noncomputable section

/-- A default is used only to describe finite exceptional *sets*. Every comparison
with an actual lookup below uses uniqueness with distinct arguments. -/
def projJoin (a b : P) : P := by
  classical
  exact if h : ∃ l, G.I a l ∧ G.I b l then h.choose else a

/-- Dual lookup, totalized only for defining exceptional sets. -/
def projMeet (l k : P) : P := by
  classical
  exact if h : ∃ p, G.I p l ∧ G.I p k then h.choose else l

theorem projJoin_eq {a b l : P} (hne : a ≠ b) (ha : G.I a l) (hb : G.I b l) :
    G.projJoin a b = l := by
  have h : ∃ k, G.I a k ∧ G.I b k := ⟨l, ha, hb⟩
  simp only [projJoin, dif_pos h]
  exact G.line_unique hne h.choose_spec.1 h.choose_spec.2 ha hb

theorem projMeet_eq {l k p : P} (hne : l ≠ k) (hl : G.I p l) (hk : G.I p k) :
    G.projMeet l k = p := by
  have h : ∃ z, G.I z l ∧ G.I z k := ⟨p, hl, hk⟩
  simp only [projMeet, dif_pos h]
  exact G.meet_unique hne h.choose_spec.1 h.choose_spec.2 hl hk

private def vals {α : Type*} [Fintype α] (f : α → P) : Finset P := by
  classical exact Finset.univ.image f

omit [Fintype P] in
private theorem in_vals {α : Type*} [Fintype α] (f : α → P) (i : α) : f i ∈ vals f := by
  classical exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

omit [Fintype P] in
private theorem card_vals {α : Type*} [Fintype α] (f : α → P) :
    (vals f).card ≤ Fintype.card α := by
  classical exact Finset.card_image_le.trans_eq Finset.card_univ

private def row (l : P) : Finset P := by classical exact Finset.univ.filter (G.I · l)
private def pencil (p : P) : Finset P := by classical exact Finset.univ.filter (G.I p)

private theorem mem_row {p l} : p ∈ G.row l ↔ G.I p l := by classical simp [row]
private theorem mem_pencil {p l} : l ∈ G.pencil p ↔ G.I p l := by classical simp [pencil]

private theorem card_row (l) : (G.row l).card ≤ q := by
  classical simpa [row, Nat.card_eq_fintype_card, Fintype.card_subtype] using G.line_cap l

private theorem card_pencil (p) : (G.pencil p).card ≤ q := by
  classical simpa [pencil, Nat.card_eq_fintype_card, Fintype.card_subtype] using G.point_cap p

/-- Ban a fixed label and its neighbors in *both* orientations. -/
private def hood (S : Finset P) : Finset P := by
  classical exact S.biUnion fun a => insert a (G.row a ∪ G.pencil a)

private theorem hood_spec {p : P} {S : Finset P} (hp : p ∉ G.hood S) {a : P} (ha : a ∈ S) :
    p ≠ a ∧ ¬ G.I p a ∧ ¬ G.I a p := by
  classical
  have h : p ∉ insert a (G.row a ∪ G.pencil a) := fun hh =>
    hp (Finset.mem_biUnion.mpr ⟨a, ha, hh⟩)
  simpa [Finset.mem_insert, Finset.mem_union, mem_row, mem_pencil, not_or] using h

private theorem card_hood (hq : 1 ≤ q) (S : Finset P) :
    (G.hood S).card ≤ S.card * (3*q) := by
  classical
  apply Finset.card_biUnion_le_card_mul
  intro a _
  exact (Finset.card_insert_le _ _).trans <| by
    have := Finset.card_union_le (G.row a) (G.pencil a)
    have := G.card_row a
    have := G.card_pencil a
    omega

/-- Objects tested by a center: the terminal line, each point label viewed in either
shore, and joins of all ordered pairs of frame points (only distinct pairs matter). -/
private def base (F : Frame G.I) : Finset P := by
  classical exact insert (F.ln 6) (vals F.pt ∪ vals
    (fun ij : Fin 7 × Fin 7 => G.projJoin (F.pt ij.1) (F.pt ij.2)))

private theorem card_base (F : Frame G.I) : (G.base F).card ≤ 57 := by
  classical
  apply (Finset.card_insert_le _ _).trans
  have a := card_vals (P := P) F.pt
  have b := card_vals (fun ij : Fin 7 × Fin 7 => G.projJoin (F.pt ij.1) (F.pt ij.2))
  have c := Finset.card_union_le (vals F.pt) (vals
    (fun ij : Fin 7 × Fin 7 => G.projJoin (F.pt ij.1) (F.pt ij.2)))
  simp only [Fintype.card_prod, Fintype.card_fin] at a b
  omega

private structure ProjCenter (F : Frame G.I) (w : P) : Prop where
  pt_ne : ∀ i, w ≠ F.pt i
  off_pt : ∀ i, ¬G.I w (F.pt i)
  g_ne : w ≠ F.ln 6
  off_g : ¬G.I w (F.ln 6)
  off_pair : ∀ i j, ¬G.I w (G.projJoin (F.pt i) (F.pt j))

private theorem center_of_hood {F : Frame G.I} {w : P} (hw : w ∉ G.hood (G.base F)) :
    G.ProjCenter F w := by
  classical
  have hp (i : Fin 7) : F.pt i ∈ G.base F :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (in_vals F.pt i))
  have hg : F.ln 6 ∈ G.base F := Finset.mem_insert_self ..
  refine ⟨fun i => (G.hood_spec hw (hp i)).1, fun i => (G.hood_spec hw (hp i)).2.1,
    (G.hood_spec hw hg).1, (G.hood_spec hw hg).2.1, fun i j => ?_⟩
  exact (G.hood_spec hw (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (in_vals (fun ij : Fin 7 × Fin 7 => G.projJoin (F.pt ij.1) (F.pt ij.2)) (i,j))))).2.1

/-- Distinct named points have distinct rays from any generic center, whether or not
other joins in the partial plane are defined. -/
private theorem rays_inj {F : Frame G.I} {w : P} (hw : G.ProjCenter F w) {f : Fin 7 → P}
    (hc : ∀ i, G.I w (f i)) (hp : ∀ i, G.I (F.pt i) (f i)) : Function.Injective f := by
  intro i j hij
  by_contra h
  exact hw.off_pair i j ((G.projJoin_eq (F.pt.injective.ne h) (hp i) (hij ▸ hp j)) ▸ hc i)

/-! ### The labels known before choosing `V` -/

/-- Six terminal labels independent of `V`: `g,X,Y,tip,h,Z`, in this order. -/
private def fixed (F : Frame G.I) (U : P) : Fin 6 → P :=
  let h := G.projJoin U (F.pt 6)
  ![F.ln 6, F.pt 4, F.pt 5, G.projMeet (F.ln 6) h, h, F.pt 6]

private def actual {F : Frame G.I} {r U V : P} (D : ProjData F r U V) : Fin 6 → P :=
  ![F.ln 6, F.pt 4, F.pt 5, D.tip, D.ray 6, F.pt 6]

private theorem eq_fixed {F : Frame G.I} {r U V : P} (hu : G.ProjCenter F U)
    (D : ProjData F r U V) : G.fixed F U = G.actual D := by
  have hg : F.ln 6 ≠ D.ray 6 := fun hh => G.false_terminal F (hh ▸ D.pt_ray 6)
  simp only [fixed, actual, G.projJoin_eq (hu.pt_ne 6) (D.u_ray 6) (D.pt_ray 6),
    G.projMeet_eq hg D.tip_g D.tip_h]

private theorem not_on_ray {F : Frame G.I} {r U V : P} (hu : G.ProjCenter F U)
    (D : ProjData F r U V) {i j : Fin 7} (hne : i ≠ j) : ¬G.I (F.pt i) (D.ray j) := by
  intro h
  exact hu.off_pair i j ((G.projJoin_eq (F.pt.injective.ne hne) h (D.pt_ray j)) ▸ D.u_ray j)

private theorem actual_inj {F : Frame G.I} {r U V : P} (hu : G.ProjCenter F U)
    (hi : ∀ p, ¬G.I p p) (D : ProjData F r U V) : Function.Injective (G.actual D) := by
  have ngX := (F.sep 4 6).symm
  have ngY := (F.sep 5 6).symm
  have ngZ := (F.sep 6 6).symm
  have nXY := F.pt.injective.ne (by decide : (4 : Fin 7) ≠ 5)
  have nXZ := F.pt.injective.ne (by decide : (4 : Fin 7) ≠ 6)
  have nYZ := F.pt.injective.ne (by decide : (5 : Fin 7) ≠ 6)
  have ngh : F.ln 6 ≠ D.ray 6 := fun hh => G.false_terminal F (hh ▸ D.pt_ray 6)
  have ngt : F.ln 6 ≠ D.tip := fun hh => hi _ (hh ▸ D.tip_g)
  have nXh : F.pt 4 ≠ D.ray 6 := fun hh => hu.off_pt 4 (hh ▸ D.u_ray 6)
  have nYh : F.pt 5 ≠ D.ray 6 := fun hh => hu.off_pt 5 (hh ▸ D.u_ray 6)
  have nhZ : D.ray 6 ≠ F.pt 6 := fun hh => hi _ (hh ▸ D.pt_ray 6)
  have nXt : F.pt 4 ≠ D.tip := fun hh => G.not_on_ray hu D (by decide : (4 : Fin 7) ≠ 6)
    (hh ▸ D.tip_h)
  have nYt : F.pt 5 ≠ D.tip := fun hh => G.not_on_ray hu D (by decide : (5 : Fin 7) ≠ 6)
    (hh ▸ D.tip_h)
  have nth : D.tip ≠ D.ray 6 := fun hh => hi _ (hh ▸ D.tip_h)
  have ntZ : D.tip ≠ F.pt 6 := fun hh => G.false_terminal F (hh ▸ D.tip_g)
  have vc {n} (a : P) (f : Fin n → P) : Function.Injective (Matrix.vecCons a f) ↔
      a ∉ Set.range f ∧ Function.Injective f := Fin.cons_injective_iff
  simpa [actual, vc, ngX, ngY, ngZ, nXY, nXZ, nYZ, ngh, ngt, nXh, nYh, nhZ, nXt, nYt,
    nth, ntZ] using (show Function.Injective (![] : Fin 0 → P) from
      fun i => Fin.elim0 i)

private theorem u_ne_fixed {F : Frame G.I} {r U V : P} (hu : G.ProjCenter F U)
    (hi : ∀ p, ¬G.I p p) (D : ProjData F r U V) (k : Fin 6) : U ≠ G.actual D k := by
  fin_cases k
  · exact hu.g_ne
  · exact hu.pt_ne 4
  · exact hu.pt_ne 5
  · exact fun h => hu.off_g (h ▸ D.tip_g)
  · change U ≠ D.ray 6
    exact fun h => hi U ((congrArg (G.I U) h).mpr (D.u_ray 6))
  · exact hu.pt_ne 6

/-! ### The exceptional choices of `V` and `r` -/

private def vSeeds (F : Frame G.I) (U : P) : Finset P := by
  classical exact insert U (G.base F ∪ vals (fun i => G.projJoin U (F.pt i)) ∪
    vals (G.fixed F U) ∪ vals (fun k => G.projJoin U (G.fixed F U k)))

private theorem card_vSeeds (F : Frame G.I) (U : P) : (G.vSeeds F U).card ≤ 77 := by
  classical
  let a := vals (fun i => G.projJoin U (F.pt i))
  let b := vals (G.fixed F U)
  let c := vals (fun k => G.projJoin U (G.fixed F U k))
  have ha : a.card ≤ 7 := by simpa [a] using card_vals (fun i => G.projJoin U (F.pt i))
  have hb : b.card ≤ 6 := by simpa [b] using card_vals (G.fixed F U)
  have hc : c.card ≤ 6 := by simpa [c] using card_vals (fun k => G.projJoin U (G.fixed F U k))
  have := G.card_base F
  have := Finset.card_union_le (G.base F) a
  have := Finset.card_union_le (G.base F ∪ a) b
  have := Finset.card_union_le (G.base F ∪ a ∪ b) c
  change (insert U (G.base F ∪ a ∪ b ∪ c)).card ≤ 77
  have := Finset.card_insert_le U (G.base F ∪ a ∪ b ∪ c)
  omega

/-- The extra `V` test for the moving label `p0`. For each axis `l` through `U`
there is just one candidate for `V`: the meet of `l` and the line labelled `g∩l`. -/
private def diagonalBad (F : Frame G.I) (U : P) : Finset P := by
  classical exact (G.pencil U).image fun l => G.projMeet l (G.projMeet (F.ln 6) l)

private def vBad (F : Frame G.I) (U : P) : Finset P := by
  classical exact G.hood (G.vSeeds F U) ∪ G.diagonalBad F U

private theorem card_vBad (hq : 1 ≤ q) (F : Frame G.I) (U : P) :
    (G.vBad F U).card ≤ 232*q := by
  classical
  have h : (G.diagonalBad F U).card ≤ q := Finset.card_image_le.trans (G.card_pencil U)
  have h' := (G.card_hood hq (G.vSeeds F U)).trans
    (Nat.mul_le_mul_right (3*q) (G.card_vSeeds F U))
  exact (Finset.card_union_le _ _).trans <| by omega

/-- All previously exposed labels (and the point `U`), in versions determined by
`F,U,V` alone. The totalized lookups need not be actual for this cardinal bound. -/
private def rSeeds (F : Frame G.I) (U V : P) : Finset P := by
  classical
  let l := G.projJoin U V
  exact insert U (insert V (insert l (insert (G.projMeet (F.ln 6) l)
    (vals (G.fixed F U) ∪ vals (fun i => G.projJoin V (F.pt i))))))

private theorem card_rSeeds (F : Frame G.I) (U V : P) : (G.rSeeds F U V).card ≤ 17 := by
  classical
  let l := G.projJoin U V
  let s := vals (G.fixed F U) ∪ vals (fun i => G.projJoin V (F.pt i))
  have a := card_vals (G.fixed F U)
  have b := card_vals (fun i => G.projJoin V (F.pt i))
  have c := Finset.card_union_le (vals (G.fixed F U)) (vals (fun i => G.projJoin V (F.pt i)))
  simp only [Fintype.card_fin] at a b
  have hs : s.card ≤ 13 := by dsimp only [s]; omega
  have := Finset.card_insert_le (G.projMeet (F.ln 6) l) s
  have := Finset.card_insert_le l (insert (G.projMeet (F.ln 6) l) s)
  have := Finset.card_insert_le V (insert l (insert (G.projMeet (F.ln 6) l) s))
  have := Finset.card_insert_le U (insert V (insert l (insert (G.projMeet (F.ln 6) l) s)))
  change (insert U (insert V (insert l (insert (G.projMeet (F.ln 6) l) s)))).card ≤ 17
  omega

private theorem hood_mono {S T : Finset P} (h : S ⊆ T) : G.hood S ⊆ G.hood T := by
  classical
  intro p hp
  obtain ⟨a, ha, hap⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨a, h ha, hap⟩

private structure Mid {F : Frame G.I} {r U V : P} (D : ProjData F r U V) : Prop where
  center : G.ProjCenter F V
  vu : V ≠ U
  off_ray : ∀ i, ¬G.I V (D.ray i)
  v_ne : ∀ k, V ≠ G.actual D k
  off_old : ∀ k, ¬G.I V (G.actual D k)
  p_ne : ∀ k, D.p0 ≠ G.actual D k
  off_p : ¬G.I V D.p0

private theorem mid_of_notMem {F : Frame G.I} {r U V : P} (hu : G.ProjCenter F U)
    (hi : ∀ p, ¬G.I p p) (hv : V ∉ G.vBad F U) (D : ProjData F r U V) : G.Mid D := by
  classical
  simp only [vBad, Finset.mem_union, not_or] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have test {a} (ha : a ∈ G.vSeeds F U) := G.hood_spec hv1 ha
  have hb : G.base F ⊆ G.vSeeds F U := fun a ha => by simp [vSeeds, ha]
  have hray (i) := G.projJoin_eq (hu.pt_ne i) (D.u_ray i) (D.pt_ray i)
  have hfix := G.eq_fixed hu D
  have hmem (k) : G.actual D k ∈ G.vSeeds F U := by
    rw [← hfix]
    simp [vSeeds, in_vals (G.fixed F U) k]
  have hb' : G.hood (G.base F) ⊆ G.hood (G.vSeeds F U) := G.hood_mono hb
  have hv0 : V ∉ G.hood (G.base F) := mt (@hb' V) hv1
  have vc : G.ProjCenter F V := G.center_of_hood hv0
  have vU : V ≠ U := (test (a := U) (by simp only [vSeeds, Finset.mem_insert_self])).1
  refine ⟨vc, vU, ?_, fun k => (test (a := G.actual D k) (hmem k)).1,
    fun k => (test (a := G.actual D k) (hmem k)).2.1, ?_, ?_⟩
  · intro i
    have ha := in_vals (fun j => G.projJoin U (F.pt j)) i
    rw [← hray i]
    exact (test (by simp [vSeeds, ha] : G.projJoin U (F.pt i) ∈ G.vSeeds F U)).2.1
  · intro k heq
    have hu' : U ≠ G.fixed F U k := hfix ▸ G.u_ne_fixed hu hi D k
    have hp : G.I (G.fixed F U k) D.axis := by rw [hfix, ← heq]; exact D.p0_axis
    have he := G.projJoin_eq hu' D.u_axis hp
    have ha := in_vals (fun j => G.projJoin U (G.fixed F U j)) k
    exact (test (by simp [vSeeds, ha] : G.projJoin U (G.fixed F U k) ∈ G.vSeeds F U)).2.1
      (he ▸ D.v_axis)
  · intro hp
    have hg : F.ln 6 ≠ D.axis := fun h => hu.off_g (h ▸ D.u_axis)
    have hl : D.axis ≠ D.p0 := fun h => hi D.p0 (h ▸ D.p0_axis)
    apply hv2
    refine Finset.mem_image.mpr ⟨D.axis, G.mem_pencil.mpr D.u_axis, ?_⟩
    rw [G.projMeet_eq hg D.p0_g D.p0_axis]
    exact G.projMeet_eq hl D.v_axis hp

/-- Add a center to an injective leaf map. -/
private theorem optInj {α β : Type*} {f : α → β} {c : β} (hf : Function.Injective f)
    (hc : ∀ i, c ≠ f i) : Function.Injective (fun k : Option α => k.elim c f)
  | none, none, _ => rfl
  | none, some j, h => (hc j h).elim
  | some i, none, h => (hc i h.symm).elim
  | some _, some _, h => congrArg some (hf h)

private def tailCode : ProjTermSlot ⊕ Bool → Option (Fin 6)
  | .inl none => some 0
  | .inl (some none) => none
  | .inl (some (some k)) => some ((![1,2,3] : Fin 3 → Fin 6) k)
  | .inr false => some 4
  | .inr true => some 5

private theorem tailCode_inj : Function.Injective tailCode := by decide

private theorem tail_formula {F : Frame G.I} {r U V : P} (D : ProjData F r U V)
    (t : ProjTermSlot ⊕ Bool) : Sum.elim D.terminal D.pin t =
      (tailCode t).elim D.p0 (G.actual D) := by
  rcases t with (_ | _ | k) | b
  · rfl
  · rfl
  · fin_cases k <;> rfl
  · cases b <;> rfl

private theorem mid_uLine_inj {F : Frame G.I} {r U V : P} {D : ProjData F r U V}
    (hu : G.ProjCenter F U) (m : G.Mid D) : Function.Injective D.uLine :=
  optInj (G.rays_inj hu D.u_ray D.pt_ray) (fun i h => m.off_ray i (h ▸ D.v_axis))

private theorem mid_y_inj {F : Frame G.I} {r U V : P} {D : ProjData F r U V}
    (hu : G.ProjCenter F U) (m : G.Mid D) : Function.Injective D.y := by
  apply optInj (G.rays_inj m.center D.v_out D.pt_out)
  intro i he
  have h := G.line_unique (hu.pt_ne i) D.u_axis (he ▸ D.pt_out i) (D.u_ray i) (D.pt_ray i)
  exact m.off_ray i (h ▸ D.v_axis)

/-- Outside the three explicit exceptional sets, all 25 original labels are distinct
for *every* witness of the lookups. -/
private theorem ordinary_of_tests {F : Frame G.I} {r U V : P} (hi : ∀ p, ¬G.I p p)
    (hus : U ∉ G.hood (G.base F)) (hvs : V ∉ G.vBad F U) (hrs : r ∉ G.hood (G.rSeeds F U V))
    (D : ProjData F r U V) : D.Ordinary := by
  classical
  have hu := G.center_of_hood hus
  have m := G.mid_of_notMem hu hi hvs D
  -- All marked/fixed labels are known before drawing `r`.
  have haxis := G.projJoin_eq m.vu.symm D.u_axis D.v_axis
  have hg : F.ln 6 ≠ D.axis := fun h => hu.off_g (h ▸ D.u_axis)
  have ho : (fun i => G.projJoin V (F.pt i)) = D.out :=
    funext (fun i => G.projJoin_eq (m.center.pt_ne i) (D.v_out i) (D.pt_out i))
  have hs : G.rSeeds F U V = insert U (insert V (insert D.axis (insert D.p0
      (vals (G.actual D) ∪ vals D.out)))) := by
    simp only [rSeeds, haxis, G.projMeet_eq hg D.p0_g D.p0_axis, ho, G.eq_fixed hu D]
  have hrU := (G.hood_spec hrs (by simp [hs] : U ∈ G.rSeeds F U V)).2.2
  -- Equal input leaves would be a second common point on distinct rays through `U`.
  have hx : Function.Injective D.x := by
    intro i j h
    by_contra hij
    have h' := G.meet_unique ((G.mid_uLine_inj hu m).ne hij) (D.u_uLine i) (D.u_uLine j)
      (D.x_uLine i) (h ▸ D.x_uLine j)
    exact hrU (h' ▸ D.x_r i)
  have hl : Function.Injective D.left := optInj hx
    (fun k h => hi r ((congrArg (G.I · r) h).mpr (D.x_r k)))
  have hr : Function.Injective D.right := optInj (G.mid_y_inj hu m)
    (fun k h => hi V ((congrArg (G.I V) h).mpr (D.v_y k)))
  have ht : Function.Injective (Sum.elim D.terminal D.pin) := by
    intro a b h
    apply tailCode_inj
    apply optInj (G.actual_inj hu hi D) m.p_ne
    simpa only [G.tail_formula D] using h
  -- An entire right-hand star misses a fixed label if its center neither equals nor
  -- lies on the line labelled by that label. This includes the moving label `p0`.
  have right_ne (k : ProjSlot) (a : P) (hne : V ≠ a) (hoff : ¬G.I V a) : D.right k ≠ a := by
    cases k with
    | none => exact hne
    | some k => exact fun h => hoff ((show D.y k = a from h) ▸ D.v_y k)
  have hrt (k : ProjSlot) (t : ProjTermSlot ⊕ Bool) : D.right k ≠ Sum.elim D.terminal D.pin t := by
    rw [G.tail_formula D]
    cases tailCode t with
    | none => exact right_ne k D.p0 (fun h => m.center.off_g (h ▸ D.p0_g)) m.off_p
    | some i => exact right_ne k _ (m.v_ne i) (m.off_old i)
  have left_ne (k : ProjSlot) {a : P} (ha : a ∈ G.rSeeds F U V) : D.left k ≠ a := by
    obtain ⟨hne, _, hoff⟩ := G.hood_spec hrs ha
    cases k with
    | none => exact hne
    | some k => exact fun h => hoff ((show D.x k = a from h) ▸ D.x_r k)
  have lr (k j : ProjSlot) : D.left k ≠ D.right j := by
    apply left_ne k
    rcases j with _ | _ | i
    · simp [ProjData.right, hs]
    · simp [ProjData.right, ProjData.y, hs]
    · simp [ProjData.right, ProjData.y, hs, in_vals D.out i]
  have lt (k : ProjSlot) (t : ProjTermSlot ⊕ Bool) : D.left k ≠ Sum.elim D.terminal D.pin t := by
    apply left_ne k
    rw [G.tail_formula D]
    cases tailCode t with
    | none => simp [hs]
    | some i => simp [hs, in_vals (G.actual D) i]
  -- Assemble the ordinary injection (both shores live in `P`).
  have ends : Function.Injective (fun bk : Bool × ProjSlot =>
      bif bk.1 then D.right bk.2 else D.left bk.2) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    cases b <;> cases c
    · exact Prod.ext rfl (hl h)
    · exact (lr i j h).elim
    · exact (lr j i h.symm).elim
    · exact Prod.ext rfl (hr h)
  apply ends.sumElim ht
  rintro ⟨b,k⟩ t
  cases b
  · exact lt k t
  · exact hrt k t

/-- A sufficient, lookup-independent genericity test. It is defined even when
lookups fail. Use `ordinary_of_projGeneric` and `lookups_of_projGeneric` with any
actual projection witness. -/
def ProjGeneric (F : Frame G.I) (r U V : P) : Prop :=
  U ∉ G.hood (G.base F) ∧ V ∉ G.vBad F U ∧ r ∉ G.hood (G.rSeeds F U V)

theorem ordinary_of_projGeneric {F : Frame G.I} {r U V : P} (hi : ∀ p, ¬G.I p p)
    (h : G.ProjGeneric F r U V) (D : ProjData F r U V) : D.Ordinary :=
  G.ordinary_of_tests hi h.1 h.2.1 h.2.2 D

theorem lookups_of_projGeneric {F : Frame G.I} {r U V : P} (hi : ∀ p, ¬G.I p p)
    (h : G.ProjGeneric F r U V) (D : ProjData F r U V) : D.Lookups G.projJoin G.projMeet := by
  classical
  have hu := G.center_of_hood h.1
  have m := G.mid_of_notMem hu hi h.2.1 D
  have hrU := (G.hood_spec h.2.2 (by simp [rSeeds] : U ∈ G.rSeeds F U V)).2.2
  refine ⟨G.projJoin_eq m.vu.symm D.u_axis D.v_axis,
    fun i => G.projJoin_eq (hu.pt_ne i) (D.u_ray i) (D.pt_ray i),
    fun i => G.projJoin_eq (m.center.pt_ne i) (D.v_out i) (D.pt_out i),
    fun k => G.projMeet_eq (fun e => hrU (e ▸ D.u_uLine k)) (D.x_r k) (D.x_uLine k),
    G.projMeet_eq (fun e => hu.off_g (e ▸ D.u_axis)) D.p0_g D.p0_axis,
    G.projMeet_eq (fun e => G.false_terminal F (e ▸ D.pt_ray 6)) D.tip_g D.tip_h,
    G.projJoin_eq (fun e => hu.off_g (e ▸ D.tip_g)) (D.u_ray 6) D.tip_h⟩

/-- On a generic input, defined flags determine a unique footprint (no projective
plane totality assumption). In particular, adjoining additional macro witnesses
cannot change any of these lookup values. -/
theorem subsingleton_projData_of_projGeneric {F : Frame G.I} {r U V : P} (hi : ∀ p, ¬G.I p p)
    (h : G.ProjGeneric F r U V) : Subsingleton (ProjData F r U V) := by
  constructor
  intro D E
  have d := G.lookups_of_projGeneric hi h D
  have e := G.lookups_of_projGeneric hi h E
  have ha := d.axis.symm.trans e.axis
  have hr : D.ray = E.ray := funext (fun i => (d.ray i).symm.trans (e.ray i))
  have hul (k : Option (Fin 7)) : D.uLine k = E.uLine k := by
    cases k with
    | none => exact ha
    | some i => exact congrFun hr i
  apply ProjData.ext ha hr (funext (fun i => (d.out i).symm.trans (e.out i)))
  · exact funext (fun k => (d.x k).symm.trans ((hul k) ▸ e.x k))
  · exact d.p0.symm.trans (ha ▸ e.p0)
  · exact d.tip.symm.trans (hr ▸ e.tip)

/-! ### Counting input triples, not choices of witnesses -/

/-- Cover triples by choosing a pair arbitrarily, then drawing the last coordinate
from a bounded fiber. The ordering in which it is inserted is supplied by `pack`. -/
private def slices {A B C : Type*} [Fintype A] (f : A → Finset B) (pack : A → B → C) :
    Finset C := by classical exact Finset.univ.biUnion fun a => (f a).image (pack a)

omit [Fintype P] in
private theorem mem_slices {A B C : Type*} [Fintype A] (f : A → Finset B) (pack : A → B → C)
    (a : A) (b : B) (h : b ∈ f a) : pack a b ∈ slices f pack := by
  classical exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨b, h, rfl⟩⟩

omit [Fintype P] in
private theorem card_slices {A B C : Type*} [Fintype A] (f : A → Finset B) (pack : A → B → C)
    (K : ℕ) (h : ∀ a, (f a).card ≤ K) : (slices f pack).card ≤ Fintype.card A * K := by
  classical
  simpa only [slices, Finset.card_univ] using Finset.card_biUnion_le_card_mul Finset.univ
    (fun a => (f a).image (pack a)) K (fun a _ => Finset.card_image_le.trans (h a))

/-- Union bound for the three sequential tests, in input order `(r,U,V)`. -/
private theorem three_tests (A : Finset P) (B : P → Finset P) (C : P → P → Finset P)
    (a b c : ℕ) (ha : A.card ≤ a) (hb : ∀ u, (B u).card ≤ b) (hc : ∀ u v, (C u v).card ≤ c) :
    Nat.card {t : P × P × P // ¬(t.2.1 ∉ A ∧ t.2.2 ∉ B t.2.1 ∧ t.1 ∉ C t.2.1 t.2.2)} ≤
      (Fintype.card P)^2 * (a+b+c) := by
  classical
  let su := fun _ : P × P => A
  let sv := fun p : P × P => B p.2
  let sr := fun p : P × P => C p.1 p.2
  let pu := fun (rv : P × P) (u : P) => (rv.1,u,rv.2)
  let pv := fun (ru : P × P) (v : P) => (ru.1,ru.2,v)
  let pr := fun (uv : P × P) (r : P) => (r,uv.1,uv.2)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    _ ≤ (slices su pu ∪ slices sv pv ∪ slices sr pr).card := by
      apply Finset.card_le_card
      rintro ⟨r,u,v⟩ hm
      have h : ¬(u ∉ A ∧ v ∉ B u ∧ r ∉ C u v) := (Finset.mem_filter.mp hm).2
      simp only [Finset.mem_union]
      by_cases hu : u ∈ A
      · exact Or.inl (Or.inl (mem_slices su pu (r,v) u hu))
      by_cases hv : v ∈ B u
      · exact Or.inl (Or.inr (mem_slices sv pv (r,u) v hv))
      by_cases hr : r ∈ C u v
      · exact Or.inr (mem_slices sr pr (u,v) r hr)
      exact (h ⟨hu,hv,hr⟩).elim
    _ ≤ (slices su pu).card + (slices sv pv).card + (slices sr pr).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ Fintype.card (P×P)*a + Fintype.card (P×P)*b + Fintype.card (P×P)*c :=
      Nat.add_le_add (Nat.add_le_add (card_slices su pu a (fun _ => ha))
        (card_slices sv pv b (fun p => hb p.2))) (card_slices sr pr c (fun p => hc p.1 p.2))
    _ = _ := by rw [Fintype.card_prod]; ring

/-- At most `454*q*|P|²` triples per frame fail the genericity test. This count
only uses the degree caps; it does not depend on lower bounds or on the number
of missing joins or meets. -/
theorem card_proj_nongeneric_le_size (F : Frame G.I) (hq : 1 ≤ q) :
    Nat.card {t : P × P × P // ¬G.ProjGeneric F t.1 t.2.1 t.2.2} ≤
      454*q*(Fintype.card P)^2 := by
  have hu : (G.hood (G.base F)).card ≤ 171*q := calc
    _ ≤ (G.base F).card * (3*q) := G.card_hood hq _
    _ ≤ 57 * (3*q) := Nat.mul_le_mul_right _ (G.card_base F)
    _ = _ := by ring
  have hr (u v) : (G.hood (G.rSeeds F u v)).card ≤ 51*q := calc
    _ ≤ (G.rSeeds F u v).card * (3*q) := G.card_hood hq _
    _ ≤ 17 * (3*q) := Nat.mul_le_mul_right _ (G.card_rSeeds F u v)
    _ = _ := by ring
  exact (three_tests (G.hood (G.base F)) (G.vBad F) (fun u v => G.hood (G.rSeeds F u v))
    (171*q) (232*q) (51*q) hu (G.card_vBad hq F) hr).trans_eq (by ring)

theorem card_proj_nongeneric_le (F : Frame G.I) (hq : 1 ≤ q) (hn : Fintype.card P ≤ q^2) :
    Nat.card {t : P × P × P // ¬G.ProjGeneric F t.1 t.2.1 t.2.2} ≤ 454*q^5 := calc
  _ ≤ 454*q*(Fintype.card P)^2 := G.card_proj_nongeneric_le_size F hq
  _ ≤ 454*q*(q^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
  _ = _ := by ring

omit [Fintype P] in
private theorem subcard_mono {A : Type*} [Fintype A] {S T : A → Prop}
    (h : ∀ a, S a → T a) : Nat.card {a // S a} ≤ Nat.card {a // T a} := by
  classical simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_mono S T h

/-- The per-frame collision bound for **defined** inputs with **actual** collisions.
Even an adversarial nonunique footprint on a degenerate triple is allowed. There
is no penalty for an undefined triple, and no symmetry of `G.I` is used. -/
theorem card_proj_collision_le (F : Frame G.I) (hi : ∀ p, ¬G.I p p) (hq : 1 ≤ q)
    (hn : Fintype.card P ≤ q^2) :
    Nat.card {t : P × P × P // ∃ D : ProjData F t.1 t.2.1 t.2.2, ¬D.Ordinary} ≤ 454*q^5 :=
  (subcard_mono (fun t (hh : ∃ D : ProjData F t.1 t.2.1 t.2.2, ¬D.Ordinary) hg =>
    hh.elim fun D h => h (G.ordinary_of_projGeneric hi hg D))).trans (G.card_proj_nongeneric_le F hq hn)

/-- Select a generic triple using any externally verified input predicate; the
predicate need not itself specify compatible projection witnesses yet. -/
theorem exists_projGeneric_of_card (F : Frame G.I) (hq : 1 ≤ q) (hn : Fintype.card P ≤ q^2)
    (Good : P → P → P → Prop)
    (mass : 454*q^5 < Nat.card {t : P × P × P // Good t.1 t.2.1 t.2.2}) :
    ∃ r U V, Good r U V ∧ G.ProjGeneric F r U V := by
  by_contra h
  apply mass.not_ge
  apply le_trans _ (G.card_proj_nongeneric_le F hq hn)
  exact subcard_mono (fun t ht hg => h ⟨t.1,t.2.1,t.2.2,ht,hg⟩)

/-- Selection against an arbitrary further good-input predicate. This is the
appropriate existence assertion for a *partial* incidence geometry: the mass
hypothesis counts input triples admitting good data, not witnesses or undefineds. -/
theorem exists_ordinary_proj_of_card (F : Frame G.I) (hi : ∀ p, ¬G.I p p) (hq : 1 ≤ q)
    (hn : Fintype.card P ≤ q^2) (Good : ∀ (r U V : P), ProjData F r U V → Prop)
    (mass : 454*q^5 < Nat.card {t : P × P × P //
      ∃ D : ProjData F t.1 t.2.1 t.2.2, Good t.1 t.2.1 t.2.2 D}) :
    ∃ (r U V : P) (D : ProjData F r U V), Good r U V D ∧ G.ProjGeneric F r U V ∧ D.Ordinary := by
  obtain ⟨r,U,V,⟨D,hD⟩,hg⟩ := G.exists_projGeneric_of_card F hq hn
    (fun r U V => ∃ D, Good r U V D) mass
  exact ⟨r,U,V,D,hD,hg,G.ordinary_of_projGeneric hi hg D⟩

/-- The host need not supply symmetry of the trimmed relation. Domination by its
simple-graph adjacency supplies precisely the looplessness used in the proof. -/
theorem card_proj_collision_le_of_le_adj (F : Frame G.I) {K : SimpleGraph P} (hK : G.I ≤ K.Adj)
    (hq : 1 ≤ q) (hn : Fintype.card P ≤ q^2) :
    Nat.card {t : P × P × P // ∃ D : ProjData F t.1 t.2.1 t.2.2, ¬D.Ordinary} ≤ 454*q^5 :=
  G.card_proj_collision_le F (fun p hp => K.loopless.irrefl p (hK p p hp)) hq hn

/-- Summed budget when the externally good samples are distributed over frames,
without any uniform hypothesis on how many good triples each frame carries. -/
theorem card_proj_nongeneric_all_le (hq : 1 ≤ q) (hn : Fintype.card P ≤ q^2) :
    Nat.card {s : Frame G.I × (P × P × P) // ¬G.ProjGeneric s.1 s.2.1 s.2.2.1 s.2.2.2} ≤
      454*q^13 := by
  classical
  let b := fun (F : Frame G.I) (t : P × P × P) => ¬G.ProjGeneric F t.1 t.2.1 t.2.2
  change Nat.card {s : Frame G.I × (P × P × P) // b s.1 s.2} ≤ _
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype b), Nat.card_sigma]
  let corners := fun (F : Frame G.I) (c : Fin 4) => F.pt (corner c)
  have inj : Function.Injective corners := fun _ _ he => G.eq_of_corners (congrFun he)
  have nf : Fintype.card (Frame G.I) ≤ (Fintype.card P)^4 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
      Nat.card_le_card_of_injective corners inj
  calc
    _ ≤ ∑ _F : Frame G.I, 454*q^5 :=
      Finset.sum_le_sum (fun F _ => G.card_proj_nongeneric_le F hq hn)
    _ = Fintype.card (Frame G.I) * (454*q^5) := by simp
    _ ≤ (q^2)^4 * (454*q^5) := Nat.mul_le_mul_right _ (nf.trans (Nat.pow_le_pow_left hn _))
    _ = _ := by ring

/-- Global selection for predicates on just the frame and triple, e.g. when
compatibility of the selected raw lookups will be proved *after* selection. -/
theorem exists_projGeneric_frame_of_card (hq : 1 ≤ q) (hn : Fintype.card P ≤ q^2)
    (Good : Frame G.I → P → P → P → Prop)
    (mass : 454*q^13 < Nat.card {s : Frame G.I × (P × P × P) // Good s.1 s.2.1 s.2.2.1 s.2.2.2}) :
    ∃ F r U V, Good F r U V ∧ G.ProjGeneric F r U V := by
  by_contra h
  apply mass.not_ge
  apply le_trans _ (G.card_proj_nongeneric_all_le hq hn)
  exact subcard_mono (fun s hs hg => h ⟨s.1,s.2.1,s.2.2.1,s.2.2.2,hs,hg⟩)

/-- Global version of selection. For instance, a lower bound of order `q^14` on
externally good defined samples beats this budget at large `q`. -/
theorem exists_ordinary_proj_frame_of_card (hi : ∀ p, ¬G.I p p) (hq : 1 ≤ q)
    (hn : Fintype.card P ≤ q^2) (Good : ∀ (F : Frame G.I) (r U V : P), ProjData F r U V → Prop)
    (mass : 454*q^13 < Nat.card {s : Frame G.I × (P × P × P) //
      ∃ D : ProjData s.1 s.2.1 s.2.2.1 s.2.2.2, Good s.1 s.2.1 s.2.2.1 s.2.2.2 D}) :
    ∃ (F : Frame G.I) (r U V : P) (D : ProjData F r U V),
      Good F r U V D ∧ G.ProjGeneric F r U V ∧ D.Ordinary := by
  obtain ⟨F,r,U,V,⟨D,hD⟩,hg⟩ := G.exists_projGeneric_frame_of_card hq hn
    (fun F r U V => ∃ D, Good F r U V D) mass
  exact ⟨F,r,U,V,D,hD,hg,G.ordinary_of_projGeneric hi hg D⟩

end

end Plane

end Erdos713.WT
