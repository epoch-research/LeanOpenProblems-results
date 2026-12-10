import Mathlib

/-!
# Ordinary anti-Fano frames in a capped incidence relation

Points and lines live in the same type of original labels, but `Plane.I` is an
oriented incidence relation. Joins and meets need not exist. Whenever we
reconstruct one below, we compare the labels of two *actual frames* using
uniqueness; no total join or meet operation is chosen.
-/

namespace Erdos713.WT

/-- The point order is `A B C D X Y Z`. The line order is
`ABX CDX ACY BDY ADZ BCZ XY XZ`. Only the required flags are specified. -/
def edgeP (i : Fin 7) (j : Fin 8) : Prop :=
  i ∈ (![ [0, 1, 4], [2, 3, 4], [0, 2, 5], [1, 3, 5],
          [0, 3, 6], [1, 2, 6], [4, 5], [4, 6] ] : Fin 8 → List (Fin 7)) j

instance (i : Fin 7) (j : Fin 8) : Decidable (edgeP i j) :=
  inferInstanceAs (Decidable (_ ∈ (_ : List (Fin 7))))

/-- An actual frame. The two copies of the label type must be disjoint even
when the labels are compared as ordinary vertices. -/
@[ext] structure Frame {P : Type*} (R : P → P → Prop) where
  pt : Fin 7 ↪ P
  ln : Fin 8 ↪ P
  inc : ∀ i j, edgeP i j → R (pt i) (ln j)
  sep : ∀ i j, pt i ≠ ln j

noncomputable instance {P : Type*} [Fintype P] {R : P → P → Prop} : Fintype (Frame R) := by
  classical
  exact Fintype.ofInjective (fun F : Frame R => (F.pt, F.ln))
    (fun _ _ h => Frame.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

/-- A C4-free finite incidence relation with both degrees capped by `q`.
There is no size equation, regularity, or symmetry requirement. -/
structure Plane (P : Type*) [Fintype P] (q : ℕ) where
  I : P → P → Prop
  line_unique : ∀ {a b l k}, a ≠ b → I a l → I b l → I a k → I b k → l = k
  point_cap : ∀ p, Nat.card {l // I p l} ≤ q
  line_cap : ∀ l, Nat.card {p // I p l} ≤ q

/-- The first six lines, in the specified wire order. -/
def secLine (s : Fin 6) : Fin 8 := Fin.castAdd 2 s

/-- Include a corner index among the seven points. -/
def corner (c : Fin 4) : Fin 7 := Fin.castAdd 3 c

/-- Include a diagonal index (`0 = X`, `1 = Y`, `2 = Z`) among the seven points. -/
def diag (d : Fin 3) : Fin 7 := Fin.natAdd 4 d

private def endA : Fin 6 → Fin 4 := ![0, 2, 0, 1, 0, 1]
private def endB : Fin 6 → Fin 4 := ![1, 3, 2, 3, 3, 2]

/-- First corner on an ordered secant. -/
def secA (s : Fin 6) : Fin 7 := corner (endA s)

/-- Second corner on an ordered secant. -/
def secB (s : Fin 6) : Fin 7 := corner (endB s)

/-- Diagonal on an ordered secant. -/
def secD (s : Fin 6) : Fin 7 := diag (![0, 0, 1, 1, 2, 2] s)

/-- The other secant through the same diagonal. -/
private def opp : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

/-- For diagonal `d`, its two secants. -/
private def arm : Fin 3 → Fin 2 → Fin 6 := ![![0, 1], ![2, 3], ![4, 5]]

/-- Which of the two secants at diagonal `d` contains corner `c`? -/
private def side : Fin 3 → Fin 4 → Fin 2 :=
  ![![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]]

private def atCorner (d : Fin 3) (c : Fin 4) : Fin 8 := secLine (arm d (side d c))

/-- The corner paired with `c` on its secant through `d`. -/
private def mate : Fin 3 → Fin 4 → Fin 4 :=
  ![![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem edgeP_secA : ∀ s, edgeP (secA s) (secLine s) := by decide
theorem edgeP_secB : ∀ s, edgeP (secB s) (secLine s) := by decide
theorem edgeP_secD : ∀ s, edgeP (secD s) (secLine s) := by decide

private theorem edge_arm : ∀ d k, edgeP (diag d) (secLine (arm d k)) := by decide
private theorem edge_corner : ∀ d c, edgeP (corner c) (atCorner d c) := by decide
private theorem edge_mate : ∀ d c, edgeP (corner (mate d c)) (atCorner d c) := by decide
private theorem edge_opp : ∀ s, edgeP (secD s) (secLine (opp s)) := by decide

namespace Plane

variable {P : Type*} [Fintype P] {q : ℕ} (G : Plane P q)

/-- Two distinct lines have at most one common incident point. -/
theorem meet_unique {a b l k : P} (hl : l ≠ k)
    (hal : G.I a l) (hak : G.I a k) (hbl : G.I b l) (hbk : G.I b k) : a = b := by
  by_contra hab
  exact hl (G.line_unique hab hal hbl hak hbk)

/-- The two terminal lines are distinct and contain `X`; hence `Z` cannot
also lie on the first terminal line `XY`. -/
theorem false_terminal (F : Frame G.I) : ¬ G.I (F.pt 6) (F.ln 6) := by
  intro hz
  exact (F.ln.injective.ne (by decide : (6 : Fin 8) ≠ 7))
    (G.line_unique (F.pt.injective.ne (by decide : (4 : Fin 7) ≠ 6))
      (F.inc 4 6 (by decide)) hz (F.inc 4 7 (by decide)) (F.inc 6 7 (by decide)))

/-! ### Comparing two actual frames -/

private theorem common_line {F H : Frame G.I} {a b : Fin 7} {l : Fin 8}
    (hab : a ≠ b) (ha : edgeP a l) (hb : edgeP b l)
    (pa : F.pt a = H.pt a) (pb : F.pt b = H.pt b) : F.ln l = H.ln l :=
  G.line_unique (F.pt.injective.ne hab) (F.inc _ _ ha) (F.inc _ _ hb)
    (pa ▸ H.inc _ _ ha) (pb ▸ H.inc _ _ hb)

private theorem common_point {F H : Frame G.I} {a : Fin 7} {l k : Fin 8}
    (hlk : l ≠ k) (hl : edgeP a l) (hk : edgeP a k)
    (ll : F.ln l = H.ln l) (lk : F.ln k = H.ln k) : F.pt a = H.pt a :=
  G.meet_unique (F.ln.injective.ne hlk) (F.inc _ _ hl) (F.inc _ _ hk)
    (ll ▸ H.inc _ _ hl) (lk ▸ H.inc _ _ hk)

/-- Four corners force the six secants, then their three diagonal meets,
then the two terminal joins. -/
theorem eq_of_corners {F H : Frame G.I}
    (hc : ∀ c, F.pt (corner c) = H.pt (corner c)) : F = H := by
  have hs (s : Fin 6) : F.ln (secLine s) = H.ln (secLine s) :=
    G.common_line ((by decide : ∀ t, secA t ≠ secB t) s) (edgeP_secA s) (edgeP_secB s)
      (hc (endA s)) (hc (endB s))
  have hd (d : Fin 3) : F.pt (diag d) = H.pt (diag d) :=
    G.common_point ((by decide : ∀ e, secLine (arm e 0) ≠ secLine (arm e 1)) d)
      (edge_arm d 0) (edge_arm d 1) (hs _) (hs _)
  apply Frame.ext <;> apply Function.Embedding.ext
  · intro i
    rcases (by decide : ∀ i : Fin 7, (∃ c, i = corner c) ∨ ∃ d, i = diag d) i with
      ⟨c, rfl⟩ | ⟨d, rfl⟩
    · exact hc c
    · exact hd d
  · intro j
    rcases (by decide : ∀ j : Fin 8, (∃ s, j = secLine s) ∨ j = 6 ∨ j = 7) j with
      ⟨s, rfl⟩ | rfl | rfl
    · exact hs s
    · exact G.common_line (by decide : diag 0 ≠ diag 1) (by decide) (by decide) (hd 0) (hd 1)
    · exact G.common_line (by decide : diag 0 ≠ diag 2) (by decide) (by decide) (hd 0) (hd 2)

/-! ### Coding a choice in a row or pencil

The only noncanonical choice is the finite numbering of each incidence
fiber. An equal digit determines an equal label once its base is known.
-/

noncomputable section

/-- Number the admissible lines through `p` by distinct digits below `q`. -/
def pencilCode (p : P) : {l // G.I p l} ↪ Fin q :=
  (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (G.point_cap p))

/-- Number the admissible points on `l` by distinct digits below `q`. -/
def rowCode (l : P) : {p // G.I p l} ↪ Fin q :=
  (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (G.line_cap l))

private def lineDigit (F : Frame G.I) {i j} (e : edgeP i j) : Fin q :=
  G.pencilCode (F.pt i) ⟨F.ln j, F.inc i j e⟩

private def pointDigit (F : Frame G.I) {i j} (e : edgeP i j) : Fin q :=
  G.rowCode (F.ln j) ⟨F.pt i, F.inc i j e⟩

private theorem read_pencil {p p' l l' : P} {h : G.I p l} {h' : G.I p' l'}
    (hp : p = p') (hk : G.pencilCode p ⟨l, h⟩ = G.pencilCode p' ⟨l', h'⟩) : l = l' := by
  subst p'
  exact congrArg Subtype.val ((G.pencilCode p).injective hk)

private theorem read_row {p p' l l' : P} {h : G.I p l} {h' : G.I p' l'}
    (hl : l = l') (hk : G.rowCode l ⟨p, h⟩ = G.rowCode l' ⟨p', h'⟩) : p = p' := by
  subst l'
  exact congrArg Subtype.val ((G.rowCode l).injective hk)

private theorem read_line {F H : Frame G.I} {i j} (e : edgeP i j) (hp : F.pt i = H.pt i)
    (hk : G.lineDigit F e = G.lineDigit H e) : F.ln j = H.ln j := G.read_pencil hp hk

private theorem read_point {F H : Frame G.I} {i j} (e : edgeP i j) (hl : F.ln j = H.ln j)
    (hk : G.pointDigit F e = G.pointDigit H e) : F.pt i = H.pt i := G.read_row hl hk

/-- Package a key and its recovery rule as an actual embedding of the fiber. -/
private def fiberEmb {α β : Type*} {S : α → Prop} (key : α → β)
    (recover : ∀ {a b}, S a → S b → key a = key b → a = b) : {a // S a} ↪ β :=
  ⟨fun a => key a.val, fun a b h => Subtype.ext (recover a.property b.property h)⟩

private theorem count_emb {α β : Type*} [Finite β] (f : α ↪ β) {n : ℕ}
    (h : Nat.card β = n) : Nat.card α ≤ n :=
  (Nat.card_le_card_of_injective f f.injective).trans_eq h

/-! ### Two or three pinned diagonals -/

/-- The two digits of the secants through a diagonal. -/
private def armKey (F : Frame G.I) (d : Fin 3) : Fin 2 → Fin q :=
  fun k => G.lineDigit F (edge_arm d k)

private theorem read_arm {F H : Frame G.I} {d : Fin 3} (hd : F.pt (diag d) = H.pt (diag d))
    (hk : G.armKey F d = G.armKey H d) (k : Fin 2) :
    F.ln (secLine (arm d k)) = H.ln (secLine (arm d k)) :=
  G.read_line (edge_arm d k) hd (congrFun hk k)

private theorem recover_grid {F H : Frame G.I} {d e : Fin 3} (hne : d ≠ e)
    (hd : F.pt (diag d) = H.pt (diag d)) (he : F.pt (diag e) = H.pt (diag e))
    (kd : G.armKey F d = G.armKey H d) (ke : G.armKey F e = G.armKey H e) : F = H := by
  apply G.eq_of_corners
  intro c
  -- This corner is the meet of one of the two `d`-secants and one of the two `e`-secants.
  exact G.common_point
    ((by decide : ∀ u v c, u ≠ v → atCorner u c ≠ atCorner v c) d e c hne)
    (edge_corner d c) (edge_corner e c) (G.read_arm hd kd _) (G.read_arm he ke _)

/-- Four pencil digits inject the fiber over any two distinct named diagonals. -/
def twoDiagEmbedding (d e : Fin 3) (hne : d ≠ e) (x y : P) :
    {F : Frame G.I // F.pt (diag d) = x ∧ F.pt (diag e) = y} ↪
      (Fin 2 → Fin q) × (Fin 2 → Fin q) := by
  refine fiberEmb (fun F : Frame G.I => (G.armKey F d, G.armKey F e)) ?_
  intro F H hF hH hk
  exact G.recover_grid hne (hF.1.trans hH.1.symm) (hF.2.trans hH.2.symm)
    (Prod.mk.inj hk).1 (Prod.mk.inj hk).2

theorem card_two_diag_le (d e : Fin 3) (hne : d ≠ e) (x y : P) :
    Nat.card {F : Frame G.I // F.pt (diag d) = x ∧ F.pt (diag e) = y} ≤ q ^ 4 := by
  apply count_emb (G.twoDiagEmbedding d e hne x y)
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  ring

theorem card_xy_le (x y : P) :
    Nat.card {F : Frame G.I // F.pt 4 = x ∧ F.pt 5 = y} ≤ q ^ 4 :=
  G.card_two_diag_le 0 1 (by decide) x y

theorem card_xz_le (x z : P) :
    Nat.card {F : Frame G.I // F.pt 4 = x ∧ F.pt 6 = z} ≤ q ^ 4 :=
  G.card_two_diag_le 0 2 (by decide) x z

/-- With `X,Y,Z` pinned we record `A` freely and `B` as a point of `AX`. -/
def xyzEmbedding (x y z : P) :
    {F : Frame G.I // F.pt 4 = x ∧ F.pt 5 = y ∧ F.pt 6 = z} ↪ P × Fin q := by
  refine fiberEmb (fun F : Frame G.I => (F.pt 0, G.pointDigit F (by decide : edgeP 1 0))) ?_
  intro F H hF hH hk
  obtain ⟨ha, kb⟩ := Prod.mk.inj hk
  have hx := hF.1.trans hH.1.symm
  have hy := hF.2.1.trans hH.2.1.symm
  have hz := hF.2.2.trans hH.2.2.symm
  have ax := G.common_line (l := 0) (by decide) (by decide) (by decide) ha hx
  have ay := G.common_line (l := 2) (by decide) (by decide) (by decide) ha hy
  have az := G.common_line (l := 4) (by decide) (by decide) (by decide) ha hz
  have hb := G.read_point (by decide : edgeP 1 0) ax kb
  have bY := G.common_line (l := 3) (by decide) (by decide) (by decide) hb hy
  have bz := G.common_line (l := 5) (by decide) (by decide) (by decide) hb hz
  -- C = AY ∩ BZ, D = AZ ∩ BY.
  have hc := G.common_point (a := 2) (by decide) (by decide) (by decide) ay bz
  have hd := G.common_point (a := 3) (by decide) (by decide) (by decide) az bY
  apply G.eq_of_corners
  intro c
  fin_cases c
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem card_xyz_le (x y z : P) :
    Nat.card {F : Frame G.I // F.pt 4 = x ∧ F.pt 5 = y ∧ F.pt 6 = z} ≤ Fintype.card P * q := by
  apply count_emb (G.xyzEmbedding x y z)
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card]

/-! ### A pinned secant and its ordered triple -/

/-- At the diagonal record the opposite secant, then the two corners on it. -/
private def oppositeKey (F : Frame G.I) (s : Fin 6) : Fin q × Fin q × Fin q :=
  (G.lineDigit F (edge_opp s),
    G.pointDigit F (edgeP_secA (opp s)), G.pointDigit F (edgeP_secB (opp s)))

private theorem recover_secant {F H : Frame G.I} (s : Fin 6)
    (ha : F.pt (secA s) = H.pt (secA s)) (hb : F.pt (secB s) = H.pt (secB s))
    (hd : F.pt (secD s) = H.pt (secD s)) (hk : G.oppositeKey F s = G.oppositeKey H s) :
    F = H := by
  obtain ⟨kl, kab⟩ := Prod.mk.inj hk
  obtain ⟨ka, kb⟩ := Prod.mk.inj kab
  have hl := G.read_line (edge_opp s) hd kl
  have ha' := G.read_point (edgeP_secA (opp s)) hl ka
  have hb' := G.read_point (edgeP_secB (opp s)) hl kb
  apply G.eq_of_corners
  intro c
  rcases (by decide : ∀ t c, corner c = secA t ∨ corner c = secB t ∨
    corner c = secA (opp t) ∨ corner c = secB (opp t)) s c with h | h | h | h <;>
    rw [h] <;> assumption

/-- In fact the three pinned points suffice: the line is already forced. -/
def secantEmbedding (s : Fin 6) (g a b d : P) :
    {F : Frame G.I // F.ln (secLine s) = g ∧
      F.pt (secA s) = a ∧ F.pt (secB s) = b ∧ F.pt (secD s) = d} ↪ Fin q × Fin q × Fin q := by
  refine fiberEmb (fun F : Frame G.I => G.oppositeKey F s) ?_
  intro F H hF hH hk
  exact G.recover_secant s (hF.2.1.trans hH.2.1.symm) (hF.2.2.1.trans hH.2.2.1.symm)
    (hF.2.2.2.trans hH.2.2.2.symm) hk

theorem card_secant_le (s : Fin 6) (g a b d : P) :
    Nat.card {F : Frame G.I // F.ln (secLine s) = g ∧
      F.pt (secA s) = a ∧ F.pt (secB s) = b ∧ F.pt (secD s) = d} ≤ q ^ 3 := by
  apply count_emb (G.secantEmbedding s g a b d)
  simp only [Nat.card_prod, Nat.card_fin]
  ring

/-! ### One pinned point -/

private theorem eq_of_arm_ends {F H : Frame G.I} (d : Fin 3)
    (ha : ∀ k, F.pt (secA (arm d k)) = H.pt (secA (arm d k)))
    (hb : ∀ k, F.pt (secB (arm d k)) = H.pt (secB (arm d k))) : F = H := by
  apply G.eq_of_corners
  intro c
  obtain ⟨k, hk | hk⟩ := (by decide : ∀ d c, ∃ k,
    corner c = secA (arm d k) ∨ corner c = secB (arm d k)) d c
  · rw [hk]; exact ha k
  · rw [hk]; exact hb k

private theorem arms_from_first {F H : Frame G.I} {d : Fin 3}
    (hd : F.pt (diag d) = H.pt (diag d))
    (ha : ∀ k, F.pt (secA (arm d k)) = H.pt (secA (arm d k))) (k : Fin 2) :
    F.ln (secLine (arm d k)) = H.ln (secLine (arm d k)) :=
  G.common_line ((by decide : ∀ t k, diag t ≠ secA (arm t k)) d k)
    (edge_arm d k) (edgeP_secA (arm d k)) hd (ha k)

private def secondDigits (F : Frame G.I) (d : Fin 3) : Fin 2 → Fin q :=
  fun k => G.pointDigit F (edgeP_secB (arm d k))

private theorem finish_arms {F H : Frame G.I} {d : Fin 3}
    (ha : ∀ k, F.pt (secA (arm d k)) = H.pt (secA (arm d k)))
    (hl : ∀ k, F.ln (secLine (arm d k)) = H.ln (secLine (arm d k)))
    (hb : G.secondDigits F d = G.secondDigits H d) : F = H :=
  G.eq_of_arm_ends d ha fun k => G.read_point (edgeP_secB (arm d k)) (hl k) (congrFun hb k)

/-- Choose one corner on each arm freely. Joining it to the pinned diagonal
fixes the arm, so the other corner on each arm uses just one row digit. -/
def diagEmbedding (d : Fin 3) (z : P) :
    {F : Frame G.I // F.pt (diag d) = z} ↪ (Fin 2 → P) × (Fin 2 → Fin q) := by
  refine fiberEmb (fun F : Frame G.I =>
    (fun k : Fin 2 => F.pt (secA (arm d k)), G.secondDigits F d)) ?_
  intro F H hF hH hk
  obtain ⟨ha, hb⟩ := Prod.mk.inj hk
  exact G.finish_arms (congrFun ha) (G.arms_from_first (hF.trans hH.symm) (congrFun ha)) hb

theorem card_diag_le (d : Fin 3) (z : P) :
    Nat.card {F : Frame G.I // F.pt (diag d) = z} ≤ q ^ 2 * (Fintype.card P) ^ 2 := by
  apply count_emb (G.diagEmbedding d z)
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [Nat.card_eq_fintype_card (α := P), Nat.mul_comm]

/-- Alternatively choose the two secants (two pencil digits), then their
four ordered corner labels (four row digits). -/
def diagSixEmbedding (d : Fin 3) (z : P) : {F : Frame G.I // F.pt (diag d) = z} ↪
    (Fin 2 → Fin q) × (Fin 2 → Fin q) × (Fin 2 → Fin q) := by
  refine fiberEmb (fun F : Frame G.I => (G.armKey F d,
    fun k : Fin 2 => G.pointDigit F (edgeP_secA (arm d k)), G.secondDigits F d)) ?_
  intro F H hF hH hk
  obtain ⟨kl, kab⟩ := Prod.mk.inj hk
  obtain ⟨ka, kb⟩ := Prod.mk.inj kab
  have hl := G.read_arm (hF.trans hH.symm) kl
  exact G.finish_arms (fun k => G.read_point (edgeP_secA (arm d k)) (hl k) (congrFun ka k)) hl kb

/-- The line joining the *second* corners of a diagonal's two arms:
`BD` for `X`, `CD` for `Y` and `Z`. -/
private def crossLine : Fin 3 → Fin 8 := ![3, 1, 1]

/-- A third encoding uses just three unrestricted labels. Choose a first
corner of each arm, then a cross-line. Its two meets with the known arms
are the remaining corners. -/
def diagTripleEmbedding (d : Fin 3) (z : P) :
    {F : Frame G.I // F.pt (diag d) = z} ↪ (Fin 2 → P) × P := by
  refine fiberEmb (fun F : Frame G.I =>
    (fun k : Fin 2 => F.pt (secA (arm d k)), F.ln (crossLine d))) ?_
  intro F H hF hH hk
  obtain ⟨ka, kl⟩ := Prod.mk.inj hk
  apply G.eq_of_arm_ends d (congrFun ka)
  intro k
  exact G.common_point ((by decide : ∀ d k, secLine (arm d k) ≠ crossLine d) d k)
    (edgeP_secB (arm d k)) ((by decide : ∀ d k, edgeP (secB (arm d k)) (crossLine d)) d k)
    (G.arms_from_first (hF.trans hH.symm) (congrFun ka) k) kl

private theorem eq_of_mates {F H : Frame G.I} (c : Fin 4) (hc : F.pt (corner c) = H.pt (corner c))
    (hm : ∀ d, F.pt (corner (mate d c)) = H.pt (corner (mate d c))) : F = H := by
  apply G.eq_of_corners
  intro a
  rcases (by decide : ∀ c a, a = c ∨ ∃ d, a = mate d c) c a with rfl | ⟨d, rfl⟩
  · exact hc
  · exact hm d

/-- At a pinned corner, record the three incident secants and the other
corner on each of them. -/
def cornerSixEmbedding (c : Fin 4) (p : P) : {F : Frame G.I // F.pt (corner c) = p} ↪
    (Fin 3 → Fin q) × (Fin 3 → Fin q) := by
  refine fiberEmb (fun F : Frame G.I => (fun d : Fin 3 => G.lineDigit F (edge_corner d c),
    fun d : Fin 3 => G.pointDigit F (edge_mate d c))) ?_
  intro F H hF hH hk
  obtain ⟨kl, km⟩ := Prod.mk.inj hk
  have hc := hF.trans hH.symm
  apply G.eq_of_mates c hc
  intro d
  exact G.read_point (edge_mate d c) (G.read_line (edge_corner d c) hc (congrFun kl d))
    (congrFun km d)

/-- Or just record the three other corners as unrestricted labels. -/
def cornerTripleEmbedding (c : Fin 4) (p : P) :
    {F : Frame G.I // F.pt (corner c) = p} ↪ (Fin 3 → P) := by
  refine fiberEmb (fun F : Frame G.I => fun d : Fin 3 => F.pt (corner (mate d c))) ?_
  intro F H hF hH hk
  exact G.eq_of_mates c (hF.trans hH.symm) (congrFun hk)

/-- Uniform point marginal, with no assumption relating `q` to `card P`. -/
theorem card_point_le (i : Fin 7) (p : P) :
    Nat.card {F : Frame G.I // F.pt i = p} ≤ q ^ 6 := by
  rcases (by decide : ∀ i : Fin 7, (∃ c, i = corner c) ∨ ∃ d, i = diag d) i with
    ⟨c, rfl⟩ | ⟨d, rfl⟩
  · apply count_emb (G.cornerSixEmbedding c p)
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    ring
  · apply count_emb (G.diagSixEmbedding d p)
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    ring

/-- Independent uniform bound in terms of the number of ordinary labels. -/
theorem card_point_le_card (i : Fin 7) (p : P) :
    Nat.card {F : Frame G.I // F.pt i = p} ≤ (Fintype.card P) ^ 3 := by
  rcases (by decide : ∀ i : Fin 7, (∃ c, i = corner c) ∨ ∃ d, i = diag d) i with
    ⟨c, rfl⟩ | ⟨d, rfl⟩
  · apply count_emb (G.cornerTripleEmbedding c p)
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]
  · apply count_emb (G.diagTripleEmbedding d p)
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]; ring

/-! ### One pinned line -/

/-- On a pinned secant, first record the ordered triple on it, then the
three digits of the opposite secant extension. -/
def secantLineEmbedding (s : Fin 6) (g : P) : {F : Frame G.I // F.ln (secLine s) = g} ↪
    (Fin q × Fin q × Fin q) × (Fin q × Fin q × Fin q) := by
  refine fiberEmb (fun F : Frame G.I => ((G.pointDigit F (edgeP_secA s),
    G.pointDigit F (edgeP_secB s), G.pointDigit F (edgeP_secD s)), G.oppositeKey F s)) ?_
  intro F H hF hH hk
  obtain ⟨kt, ko⟩ := Prod.mk.inj hk
  obtain ⟨ka, kbd⟩ := Prod.mk.inj kt
  obtain ⟨kb, kd⟩ := Prod.mk.inj kbd
  have hl := hF.trans hH.symm
  exact G.recover_secant s (G.read_point (edgeP_secA s) hl ka)
    (G.read_point (edgeP_secB s) hl kb) (G.read_point (edgeP_secD s) hl kd) ko

/-- On a pinned terminal line, record the two named diagonals on it and
the two secants through each of those diagonals. -/
def terminalLineEmbedding (j : Fin 8) (d e : Fin 3) (hne : d ≠ e)
    (hd : edgeP (diag d) j) (he : edgeP (diag e) j) (g : P) :
    {F : Frame G.I // F.ln j = g} ↪ (Fin q × Fin q) × (Fin 2 → Fin q) × (Fin 2 → Fin q) := by
  refine fiberEmb (fun F : Frame G.I => ((G.pointDigit F hd, G.pointDigit F he),
    G.armKey F d, G.armKey F e)) ?_
  intro F H hF hH hk
  obtain ⟨kp, kl⟩ := Prod.mk.inj hk
  have hl := hF.trans hH.symm
  exact G.recover_grid hne (G.read_point hd hl (Prod.mk.inj kp).1)
    (G.read_point he hl (Prod.mk.inj kp).2) (Prod.mk.inj kl).1 (Prod.mk.inj kl).2

/-- Uniform line marginal, including both terminal lines. -/
theorem card_line_le (j : Fin 8) (g : P) :
    Nat.card {F : Frame G.I // F.ln j = g} ≤ q ^ 6 := by
  rcases (by decide : ∀ j : Fin 8, (∃ s, j = secLine s) ∨
    ∃ d e, d ≠ e ∧ edgeP (diag d) j ∧ edgeP (diag e) j) j with
      ⟨s, rfl⟩ | ⟨d, e, hne, hd, he⟩
  · apply count_emb (G.secantLineEmbedding s g)
    simp only [Nat.card_prod, Nat.card_fin]
    ring
  · apply count_emb (G.terminalLineEmbedding j d e hne hd he g)
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    ring

end
end Plane
end Erdos713.WT
