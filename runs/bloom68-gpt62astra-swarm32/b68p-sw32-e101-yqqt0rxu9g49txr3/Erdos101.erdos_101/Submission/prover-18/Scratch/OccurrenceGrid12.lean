import Mathlib

/-! # A compact equality register for separated four-events
Only occurrences (grid cell,slot) appear in the compact state. Equality and inequality of
true line names are discrete coordinates, independent of the real coefficients. -/
noncomputable section
open Set Filter Function Topology
open scoped unitInterval NNReal
namespace Erdos101.OccurrenceGrid
abbrev Plane := ℝ × ℝ
abbrev Cell := ℤ × ℤ
abbrev Occ := Cell × Fin 4
abbrev Slope (M : ℝ≥0) := Icc (-(M : ℝ)) (M : ℝ)
abbrev Row (M : ℝ≥0) := Bool × (unitInterval × unitInterval) × (Fin 4 → Slope M)
/-- Product topology: finite bit tests are clopen, and local numeric reads are continuous. -/
abbrev Book (M : ℝ≥0) := (Cell → Row M) × (Occ → Occ → Bool)
variable {M : ℝ≥0}

def tile (h : ℝ) (p : Plane) : Cell := (⌊p.1/h⌋, ⌊p.2/h⌋)
def origin (h : ℝ) (z : Cell) : Plane := (h*z.1,h*z.2)
def fraction (a : ℝ) : unitInterval := ⟨Int.fract a, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
def residue (h : ℝ) (p : Plane) : unitInterval × unitInterval := (fraction (p.1/h), fraction (p.2/h))
def place (h : ℝ) (c : Cell) (r : unitInterval × unitInterval) : Plane :=
  (h*((c.1:ℝ)+r.1), h*((c.2:ℝ)+r.2))

theorem place_tile (h : ℝ) (hh : h ≠ 0) (p : Plane) : place h (tile h p) (residue h p) = p := by
  have aux (a : ℝ) : h*((⌊a/h⌋:ℝ)+Int.fract (a/h)) = a := by
    rw [Int.floor_add_fract]; field_simp
  exact Prod.ext (aux _) (aux _)

theorem origin_zero (h : ℝ) : origin h 0 = 0 := by ext <;> simp [origin]
theorem origin_add (h : ℝ) (a b : Cell) : origin h (a+b) = origin h a + origin h b := by
  ext <;> simp [origin,mul_add]

private theorem close_floors {x y h : ℝ} (hh : 0 < h) (e : ⌊x/h⌋ = ⌊y/h⌋) : |x-y| < h := by
  have h₁ := Int.floor_le (x/h)
  have h₂ := Int.lt_floor_add_one (x/h)
  have h₃ := Int.floor_le (y/h)
  have h₄ := Int.lt_floor_add_one (y/h)
  rw [e] at h₁ h₂
  have ha : x/h-y/h < 1 := by linarith
  have hb : y/h-x/h < 1 := by linarith
  rw [← sub_div, div_lt_one hh] at ha hb
  exact abs_lt.mpr ⟨by linarith, ha⟩

theorem dist_lt_of_tile_eq {h : ℝ} (hh : 0 < h) {p p' : Plane} (e : tile h p = tile h p') :
    dist p p' < h :=
  max_lt (close_floors hh (congrArg Prod.fst e)) (close_floors hh (congrArg Prod.snd e))

/-- Physical observer moves are translations on points, shears on line coefficients. -/
def rootLine (p l : Plane) : Plane := (l.1, l.2 + l.1*p.1 - p.2)

theorem rootLine_injective (p : Plane) : Injective (rootLine p) := by
  rintro ⟨m,b⟩ ⟨m',b'⟩ he
  obtain ⟨hm,hb⟩ := Prod.mk.inj he
  dsimp at hm hb
  subst m'; exact Prod.ext rfl (by dsimp; linarith)

theorem rootLine_add (v w l : Plane) : rootLine v (rootLine w l) = rootLine (v+w) l := by
  apply Prod.ext
  · rfl
  · dsimp [rootLine]; ring

def live (X : Book M) (c : Cell) : Prop := (X.1 c).1 = true
def same (X : Book M) (a b : Occ) : Prop := X.2 a b = true
def pos (h : ℝ) (X : Book M) (c : Cell) : Plane := place h c (X.1 c).2.1
def slope (X : Book M) (a : Occ) : ℝ := (X.1 a.1).2.2 a.2
def coeff (h : ℝ) (X : Book M) (a : Occ) : Plane :=
  (slope X a, (pos h X a.1).2 - slope X a*(pos h X a.1).1)

theorem continuous_liveBit (c : Cell) : Continuous (fun X : Book M => (X.1 c).1) := by fun_prop
theorem continuous_nameBit (a b : Occ) : Continuous (fun X : Book M => X.2 a b) := by fun_prop
theorem continuous_pos (h : ℝ) (c : Cell) : Continuous (fun X : Book M => pos h X c) := by
  unfold pos place; fun_prop
theorem continuous_coeff (h : ℝ) (a : Occ) : Continuous (fun X : Book M => coeff h X a) := by
  unfold coeff slope pos place; fun_prop

theorem isClopen_live (c : Cell) : IsClopen {X : Book M | live X c} :=
  (isClopen_discrete {true}).preimage (continuous_liveBit c)
theorem isClopen_same (a b : Occ) : IsClopen {X : Book M | same X a b} :=
  (isClopen_discrete {true}).preimage (continuous_nameBit a b)

/-- New-to-old occurrence reindexing when the observer moves by `origin h z`. -/
def back (z : Cell) (a : Occ) : Occ := (a.1+z,a.2)
def shift (z : Cell) (X : Book M) : Book M :=
  (fun c => X.1 (c+z), fun a b => X.2 (back z a) (back z b))

@[simp] theorem shift_zero (X : Book M) : shift 0 X = X := by simp [shift,back]
theorem shift_add (z w : Cell) (X : Book M) : shift z (shift w X) = shift (z+w) X := by
  simp [shift,back,add_assoc]
theorem continuous_shift (z : Cell) : Continuous (shift z (M := M)) := by unfold shift; fun_prop

def shiftHomeo (z : Cell) : Book M ≃ₜ Book M where
  toFun := shift z
  invFun := shift (-z)
  left_inv x := by simp [shift_add]
  right_inv x := by simp [shift_add]
  continuous_toFun := continuous_shift _
  continuous_invFun := continuous_shift _

theorem pos_shift (h : ℝ) (X : Book M) (z c : Cell) :
    pos h (shift z X) c = pos h X (c+z) - origin h z := by
  ext <;> simp [shift,pos,origin,place] <;> ring

theorem coeff_shift (h : ℝ) (X : Book M) (z : Cell) (a : Occ) :
    coeff h (shift z X) a = rootLine (origin h z) (coeff h X (back z a)) := by
  apply Prod.ext
  · rfl
  · simp [coeff,back,shift,slope,pos,origin,place,rootLine]; ring

/-- Actual finite configuration. Population and cap bounds are independent sidecars. -/
structure Stencil (M : ℝ≥0) where
  n : ℕ
  m : ℕ
  line : Fin n → Plane
  point : Fin m → Plane
  edge : Fin m → Fin 4 → Fin n
  bound : ∀ e k, |(line (edge e k)).1| ≤ M
  incident : ∀ e k, (point e).2 = (line (edge e k)).1 * (point e).1 + (line (edge e k)).2

namespace Stencil
variable (d : Stencil M)

def Separated (s : ℝ) := Pairwise fun e f => s ≤ dist (d.point e) (d.point f)

theorem injective_tile {s h : ℝ} (hh : 0 < h) (hs : h ≤ s) (H : d.Separated s) :
    Injective (fun e => tile h (d.point e)) := by
  intro e f he
  by_contra hne
  exact (not_lt_of_ge (hs.trans (H hne))) (dist_lt_of_tile_eq hh he)

def owner (h : ℝ) (c : Cell) : Option (Fin d.m) :=
  if H : ∃ e, tile h (d.point e) = c then some H.choose else none

theorem owner_some {h : ℝ} (H : Injective (fun e => tile h (d.point e))) (e : Fin d.m) :
    d.owner h (tile h (d.point e)) = some e := by
  have hh : ∃ f, tile h (d.point f) = tile h (d.point e) := ⟨_,rfl⟩
  simp only [owner, dif_pos hh]; exact congrArg some (H hh.choose_spec)

theorem tile_eq_of_owner {h : ℝ} {c : Cell} {e : Fin d.m} (H : d.owner h c = some e) :
    tile h (d.point e) = c := by
  unfold owner at H; split at H
  · rename_i hh; cases Option.some.inj H; exact hh.choose_spec
  · contradiction

def lineName (h : ℝ) (a : Occ) : Option (Fin d.n) :=
  (d.owner h a.1).map fun e => d.edge e a.2

def rowOf (h : ℝ) (oe : Option (Fin d.m)) : Row M :=
  match oe with
  | none => (false, (0,0), fun _ => ⟨0, by simp⟩)
  | some e => (true, residue h (d.point e), fun k => ⟨_, abs_le.mp (d.bound e k)⟩)

def pack (h : ℝ) : Book M :=
  (fun c => d.rowOf h (d.owner h c), fun a b => decide (d.lineName h a = d.lineName h b))

@[simp] theorem same_pack (h : ℝ) (a b : Occ) : same (d.pack h) a b ↔ d.lineName h a = d.lineName h b :=
  decide_eq_true_iff

theorem live_pack (h : ℝ) (c : Cell) : live (d.pack h) c ↔ ∃ e, d.owner h c = some e := by
  unfold live pack; dsimp only; cases hr : d.owner h c <;> simp [rowOf]

theorem pos_pack {h : ℝ} (hh : h ≠ 0) {c : Cell} {e : Fin d.m} (H : d.owner h c = some e) :
    pos h (d.pack h) c = d.point e := by
  have hc := d.tile_eq_of_owner H
  change place h c (d.rowOf h (d.owner h c)).2.1 = _
  rw [H, ←hc]; exact place_tile h hh _

theorem coeff_pack {h : ℝ} (hh : h ≠ 0) {a : Occ} {e : Fin d.m} (H : d.owner h a.1 = some e) :
    coeff h (d.pack h) a = d.line (d.edge e a.2) := by
  rw [coeff,d.pos_pack hh H]; simp only [slope,pack,H,rowOf]; ext <;> dsimp
  linarith [d.incident e a.2]

end Stencil

def views {N : Type*} (h : ℝ) (d : N → Stencil M) : Set (Book M) :=
  {X | ∃ n z, X = shift z ((d n).pack h)}
abbrev hull {N : Type*} (h : ℝ) (d : N → Stencil M) := closure (views h d)

theorem shift_mem_hull {N : Type*} {h : ℝ} {d : N → Stencil M} {X : Book M}
    (H : X ∈ hull h d) (z : Cell) : shift z X ∈ hull h d := by
  apply map_mem_closure (continuous_shift z) H
  rintro _ ⟨n,w,rfl⟩; exact ⟨n,z+w,shift_add z w _⟩

/-- Every finite diagram is read in ONE source and at ONE observer. `edge` equality is an
iff, not an implication. The observer convention on event positions is `point - origin`. -/
theorem replay {N : Type*} {h : ℝ} (hh : h ≠ 0) {d : N → Stencil M} {X : Book M}
    (H : X ∈ hull h d) (E : Finset Cell) (hl : ∀ c ∈ E, live X c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : N) (z : Cell) (ev : E ↪ Fin (d n).m),
      (∀ c, tile h ((d n).point (ev c)) = (c:Cell)+z ∧
        dist ((d n).point (ev c) - origin h z) (pos h X c) < ε) ∧
      (∀ c k, dist (rootLine (origin h z) ((d n).line ((d n).edge (ev c) k))) (coeff h X (c,k)) < ε) ∧
      ∀ c k c' j, (d n).edge (ev c) k = (d n).edge (ev c') j ↔ same X (c,k) (c',j) := by
  classical
  have h1 : ∀ᶠ Y in 𝓝 X, ∀ c : E, live Y c := by
    rw [Filter.eventually_all]; intro c; exact (isClopen_live (M := M) c).2.mem_nhds (hl c c.prop)
  have h2 : ∀ᶠ Y in 𝓝 X, ∀ c : E, dist (pos h Y c) (pos h X c) < ε := by
    rw [Filter.eventually_all]; intro c
    exact (continuous_pos h c).continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  have h3 : ∀ᶠ Y in 𝓝 X, ∀ (c : E) (k : Fin 4), dist (coeff h Y (c,k)) (coeff h X (c,k)) < ε := by
    simp only [Filter.eventually_all]; intro c k
    exact (continuous_coeff h (c,k)).continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  have h4 : ∀ᶠ Y in 𝓝 X, ∀ (c : E) (k : Fin 4) (c' : E) (j : Fin 4),
        Y.2 (c,k) (c',j) = X.2 (c,k) (c',j) := by
    simp only [Filter.eventually_all]; intro c k c' j
    exact (continuous_nameBit (c,k) (c',j)).continuousAt.eventually
      (IsOpen.mem_nhds (isOpen_discrete {(X.2 (c,k) (c',j))}) rfl)
  obtain ⟨Y,⟨n,z,rfl⟩,hl',hp,hc,he⟩ := ((mem_closure_iff_frequently.mp H).and_eventually
    (h1.and (h2.and (h3.and h4)))).exists
  have hv (c : E) := ((d n).live_pack h ((c:Cell)+z)).mp (hl' c)
  choose ev hev using hv
  have ht (c : E) := (d n).tile_eq_of_owner (hev c)
  have hinj : Injective ev := by
    intro a b hab; apply Subtype.ext; apply add_right_cancel (b := z)
    rw [←ht a,←ht b,hab]
  refine ⟨n,z,⟨ev,hinj⟩,?_,?_,?_⟩ <;> dsimp only [Embedding.coeFn_mk]
  · intro c; refine ⟨ht c,?_⟩
    simpa only [pos_shift,(d n).pos_pack hh (hev c)] using hp c
  · intro c k; have hv' : (d n).owner h (back z ((c:Cell),k)).1 = some (ev c) := hev c
    have hx := hc c k
    rw [coeff_shift,(d n).coeff_pack hh hv'] at hx
    exact hx
  · intro c k c' j
    unfold same; rw [←he c k c' j]
    change _ ↔ same ((d n).pack h) (back z ((c:Cell),k)) (back z ((c':Cell),j))
    simp [Stencil.lineName,back,hev]

end Erdos101.OccurrenceGrid
