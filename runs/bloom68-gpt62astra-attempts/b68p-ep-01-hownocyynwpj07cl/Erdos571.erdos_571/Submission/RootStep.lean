import Submission.Interfaces

/-!
# The rooted two-apex step

Subdivide each edge, attach the old nonroots to their side's apex, and root the
used apices. The edge list has a geometric order (along a path or away from an
apex); we orient this list separately, using the new bipartition.
-/

open SimpleGraph
open scoped Classical

namespace Erdos571.Work
namespace RootStepAux
noncomputable section

/-- Only sides with an old nonroot actually receive an apex. -/
abbrev Active (F : Rooted) := {s : Bool // ∃ v : Inside F, F.side v.val = s}

variable (F : Rooted) (m : ℕ)

abbrev V := Active F ⊕ (F.V ⊕ F.E × Fin m)
abbrev E := (F.E × Fin (m+1)) ⊕ Inside F
abbrev av (s : Active F) : V F m := .inl s
abbrev ov (v : F.V) : V F m := .inr (.inl v)
abbrev mv (e : F.E) (i : Fin m) : V F m := .inr (.inr (e,i))
def used (v : Inside F) : Active F := ⟨F.side v.val, v, rfl⟩

def point (e : F.E) (i : Fin (m+2)) : V F m :=
  Fin.cases (ov F m (F.src e)) (Fin.lastCases (ov F m (F.dst e)) (mv F m e)) i

@[simp] theorem point_zero (e : F.E) : point F m e 0 = ov F m (F.src e) := rfl
@[simp] theorem point_last (e : F.E) : point F m e (Fin.last (m+1)) = ov F m (F.dst e) := by
  change point F m e (Fin.last m).succ = _
  simp only [point, Fin.cases_succ, Fin.lastCases_last]
@[simp] theorem point_mid (e : F.E) (i : Fin m) :
    point F m e i.castSucc.succ = mv F m e i := by simp [point]

/-- The first point, last point, and all internal points exhaust the path. -/
theorem points {P : Fin (m+2) → Prop} (h₀ : P 0) (h₁ : P (Fin.last (m+1)))
    (hm : ∀ i : Fin m, P i.castSucc.succ) (i : Fin (m+2)) : P i :=
  Fin.cases h₀ (Fin.lastCases h₁ hm) i

def left : E F m → V F m
  | .inl (e,i) => point F m e i.castSucc
  | .inr v => av F m (used F v)

def right : E F m → V F m
  | .inl (e,i) => point F m e i.succ
  | .inr v => ov F m v.val

/-- Geometric level, independent of the eventual orientation: apices have
level zero and all points of a subdivided edge have consecutive positive levels. -/
def level : V F m → ℕ
  | .inl _ => 0
  | .inr (.inl v) => if F.side v then m+2 else 1
  | .inr (.inr (_,i)) => i.val+2

@[simp] theorem level_point (e : F.E) (i : Fin (m+2)) :
    level F m (point F m e i) = i.val+1 := by
  apply points m (i := i)
  · simp [level, F.src_side]
  · simp [level, F.dst_side]
  · intro j; simp [level]

theorem increasing (x : E F m) : level F m (left F m x) < level F m (right F m x) := by
  rcases x with ⟨e,i⟩ | v
  · simp [left, right]
  · simp only [left, right, level]; split <;> omega

/-- At least one end of each segment remembers the old edge, except when a
path has length one; in that case both old ends together remember the edge. -/
theorem segment_edge {e d : F.E} (i : Fin (m+1))
    (hl : point F m e i.castSucc = point F m d i.castSucc)
    (hr : point F m e i.succ = point F m d i.succ) : e = d := by
  revert hl hr
  induction i using Fin.cases with
  | zero =>
    cases m with
    | zero =>
      intro hl hr
      change point F 0 e (Fin.last 1) = point F 0 d (Fin.last 1) at hr
      rw [point_last, point_last] at hr
      exact F.simple (Prod.ext (by simpa using hl) (by simpa using hr))
    | succ m =>
      intro _ hr
      change point F (m+1) e (0 : Fin (m+1)).castSucc.succ =
        point F (m+1) d (0 : Fin (m+1)).castSucc.succ at hr
      rw [point_mid, point_mid] at hr
      simpa using hr
  | succ j =>
    intro hl _
    simpa only [Fin.castSucc_succ, point_mid, mv, Sum.inr.injEq, Prod.mk.injEq, and_true] using hl

theorem raw_simple {x y : E F m} (hl : left F m x = left F m y)
    (hr : right F m x = right F m y) : x = y := by
  have hh := congrArg (level F m) hl
  rcases x with ⟨e,i⟩ | v <;> rcases y with ⟨d,j⟩ | w
  · have hij : i = j := Fin.ext (by simpa [left] using hh)
    subst j
    obtain rfl := segment_edge F m i hl hr
    rfl
  · change level F m (point F m e i.castSucc) = 0 at hh
    rw [level_point] at hh; omega
  · change 0 = level F m (point F m d j.castSucc) at hh
    rw [level_point] at hh; omega
  · exact congrArg Sum.inr (Subtype.ext (by simpa [right] using hr))

/-- Alternating colors starting at `false`. -/
def phase : ℕ → Bool
  | 0 => false
  | n+1 => !(phase n)

def oldColor (s : Bool) : Bool := s && phase (m+1)

def color : V F m → Bool
  | .inl s => !(oldColor m s.val)
  | .inr (.inl v) => oldColor m (F.side v)
  | .inr (.inr (_,i)) => phase (i.val+1)

@[simp] theorem color_point (e : F.E) (i : Fin (m+2)) :
    color F m (point F m e i) = phase i.val := by
  apply points m (i := i)
  · simp [color, oldColor, F.src_side, phase]
  · simp [color, oldColor, F.dst_side]
  · intro j; simp [color]

theorem opposite (x : E F m) : color F m (right F m x) = !(color F m (left F m x)) := by
  rcases x with ⟨e,i⟩ | v
  · simp only [left, right, color_point, Fin.val_succ, Fin.val_castSucc, phase]
  · simp [left, right, color, used]

def source (x : E F m) := if color F m (left F m x) then right F m x else left F m x
def target (x : E F m) := if color F m (left F m x) then left F m x else right F m x

theorem source_color (x : E F m) : color F m (source F m x) = false := by
  cases h : color F m (left F m x) <;> simp [source, h, opposite]

theorem target_color (x : E F m) : color F m (target F m x) = true := by
  cases h : color F m (left F m x) <;> simp [target, h, opposite]

/-- A symmetric relation holds in the scheme orientation iff it holds in the geometric order. -/
theorem orient_iff (R : V F m → V F m → Prop) (hR : ∀ u v, R u v → R v u) (x : E F m) :
    R (source F m x) (target F m x) ↔ R (left F m x) (right F m x) := by
  cases h : color F m (left F m x)
  · simp [source, target, h]
  · simpa [source, target, h] using (Iff.intro (hR (right F m x) (left F m x))
      (hR (left F m x) (right F m x)))

theorem oriented_simple : Function.Injective (fun x : E F m => (source F m x, target F m x)) := by
  intro x y he
  have noReverse (hl : left F m x = right F m y) (hr : right F m x = left F m y) : False := by
    have hi := increasing F m x
    rw [hl, hr] at hi
    exact (Nat.lt_asymm hi (increasing F m y))
  by_cases hx : color F m (left F m x) = true <;> by_cases hy : color F m (left F m y) = true <;>
    simp [source, target, hx, hy] at he
  · exact raw_simple F m he.2 he.1
  · exact (noReverse he.2 he.1).elim
  · exact (noReverse he.1 he.2).elim
  · exact raw_simple F m he.1 he.2

def isRoot : V F m → Bool
  | .inl _ => true
  | .inr (.inl v) => F.root v
  | .inr (.inr _) => false

theorem independent (x : E F m) : isRoot F m (source F m x) = false ∨
    isRoot F m (target F m x) = false := by
  apply (orient_iff F m (fun u v => isRoot F m u = false ∨ isRoot F m v = false)
    (fun _ _ h => h.symm) x).2
  rcases x with ⟨e,i⟩ | v
  · change isRoot F m (point F m e i.castSucc) = false ∨ isRoot F m (point F m e i.succ) = false
    induction i using Fin.cases with
    | zero =>
      cases m with
      | zero =>
        change isRoot F 0 (point F 0 e 0) = false ∨ isRoot F 0 (point F 0 e (Fin.last 1)) = false
        rw [point_zero, point_last]
        exact F.independent e
      | succ m =>
        right
        change isRoot F (m+1) (point F (m+1) e (0 : Fin (m+1)).castSucc.succ) = false
        rw [point_mid]; rfl
    | succ j => left; rw [Fin.castSucc_succ, point_mid]; rfl
  · exact Or.inr v.property

/-- The new rooted scheme. -/
def step : Rooted where
  V := V F m
  E := E F m
  src := source F m
  dst := target F m
  side := color F m
  src_side := source_color F m
  dst_side := target_color F m
  simple := oriented_simple F m
  root := isRoot F m
  independent := independent F m

/-- The new nonroots are precisely the old nonroots and the new internal points. -/
def insideEquiv : Inside (step F m) ≃ Inside F ⊕ (F.E × Fin m) where
  toFun
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr (.inl v), h⟩ => .inl ⟨v,h⟩
    | ⟨.inr (.inr p), _⟩ => .inr p
  invFun
    | .inl v => ⟨ov F m v.val, v.property⟩
    | .inr (e,i) => ⟨mv F m e i, rfl⟩
  left_inv := by
    rintro ⟨s | (v | ⟨e,i⟩), h⟩
    · contradiction
    · rfl
    · rfl
  right_inv := by rintro (v | ⟨e,i⟩) <;> rfl

theorem step_a : a (step F m) = a F + m * b F := by
  simpa [a, b, Nat.mul_comm] using Fintype.card_congr (insideEquiv F m)

theorem step_b : b (step F m) = a F + (m+1) * b F := by
  change Fintype.card ((F.E × Fin (m+1)) ⊕ Inside F) = _
  simp [a, b, Nat.add_comm, Nat.mul_comm]

/-- Roots of the step are shared, whether they are old roots or used apices. -/
def rootsEquiv : Roots (step F m) ≃ Active F ⊕ Roots F where
  toFun
    | ⟨.inl s, _⟩ => .inl s
    | ⟨.inr (.inl v), h⟩ => .inr ⟨v,h⟩
    | ⟨.inr (.inr _), h⟩ => nomatch h
  invFun
    | .inl s => ⟨av F m s, rfl⟩
    | .inr v => ⟨ov F m v.val, v.property⟩
  left_inv := by
    rintro ⟨s | (v | p), h⟩
    · rfl
    · rfl
    · contradiction
  right_inv := by rintro (s | v) <;> rfl

variable (t : ℕ)

abbrev SplitV := (Active F ⊕ Roots F) ⊕ ((Inside F ⊕ F.E × Fin m) × Fin t)

def splitPower : PowV (step F m) t ≃ SplitV F m t :=
  (rootsEquiv F m).sumCongr ((insideEquiv F m).prodCongr (.refl (Fin t)))

/-- Each internal point in copy `k` goes to the corresponding position on edge `(e,k)`. -/
def place : SplitV F m t → AugV (powScheme F t) m
  | .inl (.inl s) => apex (powScheme F t) m s.val
  | .inl (.inr r) => old (powScheme F t) m (.inl r)
  | .inr (.inl v,k) => old (powScheme F t) m (.inr (v,k))
  | .inr (.inr (e,i),k) => mid (powScheme F t) m (e,k) i

theorem place_injective : Function.Injective (place F m t) := by
  rintro ((s | r) | ⟨v | ⟨e,i⟩, k⟩) ((z | w) | ⟨u | ⟨d,j⟩, l⟩) h <;>
    dsimp [place, powScheme, apex, old, mid] at h <;>
    simp_all [Subtype.ext_iff, and_comm, and_left_comm]

def intoAug : PowV (step F m) t ↪ AugV (powScheme F t) m where
  toFun x := place F m t (splitPower F m t x)
  inj' := (place_injective F m t).comp (splitPower F m t).injective

variable {t}

/-- Description of the vertex map on one copy, valid also at shared roots. -/
def withCopy (k : Fin t) : V F m → AugV (powScheme F t) m
  | .inl s => apex (powScheme F t) m s.val
  | .inr (.inl v) => old (powScheme F t) m (liftV F k v)
  | .inr (.inr (e,i)) => mid (powScheme F t) m (e,k) i

@[simp] theorem into_lift (k : Fin t) (v : V F m) :
    intoAug F m t (liftV (step F m) k v) = withCopy F m k v := by
  rcases v with s | (v | ⟨e,i⟩)
  · rfl
  · cases h : F.root v <;>
      simp [liftV, step, isRoot, h, withCopy] <;> rfl
  · rfl

theorem withCopy_inj (k : Fin t) : Function.Injective (withCopy F m k) := by
  intro u v he
  rw [← into_lift, ← into_lift] at he
  exact (forgetV_liftV (step F m) k u).symm.trans
    ((congrArg (forgetV (step F m)) ((intoAug F m t).injective he)).trans (forgetV_liftV (step F m) k v))

@[simp] theorem withCopy_point (k : Fin t) (e : F.E) (i : Fin (m+2)) :
    withCopy F m k (point F m e i) = pt (powScheme F t) m (e,k) i := by
  apply points m (i := i)
  · rw [point_zero]; rfl
  · rw [point_last]; exact (pt_last (powScheme F t) m (e,k)).symm
  · intro j; rw [point_mid]; exact (pt_mid (powScheme F t) m (e,k) j).symm

theorem copy_adj (k : Fin t) (x : E F m) :
    (aug (powScheme F t) m).Adj (withCopy F m k (left F m x)) (withCopy F m k (right F m x)) := by
  refine ⟨(withCopy_inj F m k).ne ?_, ?_⟩
  · intro h
    have hh := increasing F m x
    rw [h] at hh
    exact (lt_irrefl _ hh)
  · rcases x with ⟨e,i⟩ | v
    · refine ⟨.inr ((e,k),i), Or.inl ?_⟩
      simp [augSrc, augDst, left, right]
    · refine ⟨.inl (liftV F k v.val), Or.inl ?_⟩
      simp [augSrc, augDst, left, right, withCopy, powScheme, used]

/-- Powering after the rooted operation embeds in augmenting after powering. -/
theorem contained (t : ℕ) : (powScheme (step F m) t).graph ⊑ aug (powScheme F t) m := by
  refine ⟨{ toHom := ⟨intoAug F m t, ?_⟩, injective' := (intoAug F m t).injective }⟩
  intro u v huv
  obtain ⟨e, he⟩ := huv
  have hedge : (aug (powScheme F t) m).Adj (intoAug F m t ((powScheme (step F m) t).src e))
      (intoAug F m t ((powScheme (step F m) t).dst e)) := by
    obtain ⟨x,k⟩ := e
    change (aug (powScheme F t) m).Adj (intoAug F m t (liftV (step F m) k (source F m x)))
      (intoAug F m t (liftV (step F m) k (target F m x)))
    rw [into_lift, into_lift]
    exact (orient_iff F m (fun u v => (aug (powScheme F t) m).Adj (withCopy F m k u) (withCopy F m k v))
      (fun _ _ h => h.symm) x).2 (copy_adj F m k x)
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hedge
  · exact hedge.symm

/-- Taking xor with the prescribed side converts proper two-colorings into
Boolean functions that agree across every edge, and conversely. -/
theorem rigid_iff_constant (J : Scheme) : J.Rigid ↔
    ∀ d : J.V → Bool, (∀ e, d (J.src e) = d (J.dst e)) → ∃ s, ∀ v, d v = s := by
  constructor
  · intro rigid d hd
    have hp (e : J.E) : (d (J.src e) ^^ J.side (J.src e)) ≠ (d (J.dst e) ^^ J.side (J.dst e)) := by
      rw [hd e, J.src_side, J.dst_side, Bool.xor_false, Bool.xor_true]
      cases d (J.dst e) <;> decide
    rcases rigid (fun v => d v ^^ J.side v) hp with h | h
    · refine ⟨false, fun v => (@Bool.xor_left_inj (d v) false (J.side v)).mp ?_⟩
      simpa only [Bool.false_xor] using h v
    · refine ⟨true, fun v => (@Bool.xor_left_inj (d v) true (J.side v)).mp ?_⟩
      simpa only [Bool.true_xor] using h v
  · intro constant c hc
    let d (v : J.V) := c v ^^ J.side v
    have hd (e : J.E) : d (J.src e) = d (J.dst e) := by
      dsimp [d]; rw [J.src_side, J.dst_side, Bool.xor_false, Bool.xor_true]
      have flip : ∀ x y : Bool, x ≠ y → x = !y := by decide
      exact flip _ _ (hc e)
    obtain ⟨s, hs⟩ := constant d hd
    have h (v : J.V) : c v = (s ^^ J.side v) := by
      simpa only [d, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using
        congrArg (fun x => x ^^ J.side v) (hs v)
    cases s
    · left; simpa only [Bool.false_xor] using h
    · right; simpa only [Bool.true_xor] using h

/-- The old powered vertices still occur in the new power, with roots shared
according to exactly the original identifications. -/
def oldInPower : PowV F t → PowV (step F m) t
  | .inl r => .inl ⟨ov F m r.val, r.property⟩
  | .inr (v,k) => .inr (⟨ov F m v.val, v.property⟩, k)

@[simp] theorem oldInPower_lift (k : Fin t) (v : F.V) :
    oldInPower F m (liftV F k v) = liftV (step F m) k (ov F m v) := by
  cases h : F.root v <;> simp [liftV, h, oldInPower, step, isRoot]

theorem from_copy (G : Rooted) (ht : 0 < t) (x : PowV G t) :
    ∃ (k : Fin t) (v : G.V), liftV G k v = x := by
  rcases x with r | ⟨v,k⟩
  · exact ⟨⟨0,ht⟩, r.val, by simp [liftV, r.property]⟩
  · exact ⟨k, v.val, by simp [liftV, v.property]⟩

/-- An edge-constant function on the new power is constant along each
replacement path. Thus on the old vertices it is edge-constant on the old
power, regardless of the parity of the path length. In coloring terms, xor
with the new side and then the old side is the parity correction. -/
theorem good_step (hF : GoodPowers F) : GoodPowers (step F m) := by
  intro t ht
  apply (rigid_iff_constant _).2
  intro d hd
  let value (k : Fin t) (v : V F m) := d (liftV (step F m) k v)
  have raw (k : Fin t) (x : E F m) : value k (left F m x) = value k (right F m x) :=
    (orient_iff F m (fun u v => value k u = value k v) (fun _ _ h => h.symm) x).1 (hd (x,k))
  have path (k : Fin t) (e : F.E) (i : Fin (m+2)) :
      value k (point F m e i) = value k (ov F m (F.src e)) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (raw k (.inl (e,i))).symm.trans ih
  let d₀ (v : PowV F t) := d (oldInPower F m v)
  have sameEnds (e : (powScheme F t).E) : d₀ ((powScheme F t).src e) = d₀ ((powScheme F t).dst e) := by
    obtain ⟨e,k⟩ := e
    change d (oldInPower F m (liftV F k (F.src e))) = d (oldInPower F m (liftV F k (F.dst e)))
    rw [oldInPower_lift, oldInPower_lift]
    have h := path k e (Fin.last (m+1))
    rw [point_last] at h
    exact h.symm
  obtain ⟨s, hs⟩ := (rigid_iff_constant _).1 (hF t ht) d₀ sameEnds
  have onOld (k : Fin t) (v : F.V) : value k (ov F m v) = s := by
    have h := hs (liftV F k v)
    change d (oldInPower F m (liftV F k v)) = s at h
    rw [oldInPower_lift] at h
    exact h
  refine ⟨s, fun x => ?_⟩
  obtain ⟨k,w,rfl⟩ := from_copy (step F m) ht x
  change value k w = s
  rcases w with z | (v | ⟨e,i⟩)
  · obtain ⟨v,hv⟩ := z.property
    have hz : used F v = z := Subtype.ext hv
    have h := raw k (.inr v)
    change value k (av F m (used F v)) = value k (ov F m v.val) at h
    rw [hz] at h
    exact h.trans (onOld k v.val)
  · exact onOld k v
  · have h := path k e i.castSucc.succ
    rw [point_mid] at h
    exact h.trans (onOld k (F.src e))

end
end RootStepAux

open RootStepAux in
theorem rootStep : StepLaw := by
  intro F m _ hF
  exact ⟨step F m, step_a F m, step_b F m, good_step F m hF, fun t _ => contained F m t⟩

end Erdos571.Work
