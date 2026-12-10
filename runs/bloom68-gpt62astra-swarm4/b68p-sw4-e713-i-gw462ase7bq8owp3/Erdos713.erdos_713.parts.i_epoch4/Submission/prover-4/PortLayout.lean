import Submission.PortBook

/-!
# Port layout of the encoded graph `E713.J`

The `odd` side of `Layout` means the odd *one-based* positions, hence the
zero-based indices 0, 2, 4, 6. Each unused such position gets its own dummy
line group. Only the true old lines are used when mapping back to `J`.
-/

namespace E713.Ports

open Finset SimpleGraph

abbrev PortHalf := Fin 7 × Fin 4
abbrev PortGroup := Fin 8 ⊕ PortHalf
abbrev PortLabel (k : ℕ) := Label PortHalf PortHalf PortGroup Link k

/-- Look up the incidence at an active position, or allocate a private dummy. -/
def portGroup (x : PortHalf) : PortGroup :=
  match (linesOf x.1)[x.2.val]? with
  | some l => .inl l
  | none => .inr x

def linkOdd (e : Link) : PortHalf := (e.1, ⟨(e.2.val + 1) / 2, by omega⟩)
def linkEven (e : Link) : PortHalf := (e.1, ⟨e.2.val / 2, by omega⟩)

/-- The two consecutive links at a given even-position port, when both
present, lead to different old-line groups. -/
def portLayout : Layout PortHalf PortHalf PortGroup Link where
  group := portGroup
  odd := linkOdd
  even := linkEven
  separated := by decide

/-- An encoding port as an even-position (left) or odd-position (right) port. -/
def portRole (u : Fin 7 × Fin 8) : PortHalf ⊕ PortHalf :=
  let h : PortHalf := (u.1, ⟨u.2.val / 2, by omega⟩)
  if u.2.val % 2 = 0 then .inr h else .inl h

def pointTag (k : ℕ) : PortHalf ⊕ PortHalf → PortLabel k := Sum.elim .even .odd

def portLabel (k : ℕ) (p : Fin 7) (a : Fin 8) : PortLabel k := pointTag k (portRole (p,a))

/-- Place an old line at its true group, and a link root at its designated witness. -/
def rootLabel {k : ℕ} (j : Fin k) : Rt → PortLabel k
  | .inl l => .line (.inl l)
  | .inr e => .wit e j

private theorem portRole_injective : Function.Injective portRole := by
  let recover : PortHalf ⊕ PortHalf → Fin 7 × Fin 8 := Sum.elim
    (fun y => (y.1, ⟨2 * y.2.val + 1, by omega⟩))
    (fun x => (x.1, ⟨2 * x.2.val, by omega⟩))
  have inv : ∀ u, recover (portRole u) = u := by dsimp only [recover]; decide
  exact Function.LeftInverse.injective inv

theorem portLabel_injective (k : ℕ) :
    Function.Injective (fun u : Fin 7 × Fin 8 => portLabel k u.1 u.2) := by
  have ht : Function.Injective (pointTag k) := by
    rintro (y|x) (y'|x') h <;> simp_all [pointTag]
  exact ht.comp portRole_injective

theorem rootLabel_injective {k : ℕ} (j : Fin k) : Function.Injective (rootLabel j) := by
  rintro (l|e) (l'|e') h <;> simp_all [rootLabel]

theorem portLabel_ne_rootLabel {k : ℕ} (p : Fin 7) (a : Fin 8) (j : Fin k) (r : Rt) :
    portLabel k p a ≠ rootLabel j r := by
  cases h : portRole (p,a) <;> cases r <;> simp [portLabel, h, pointTag, rootLabel]

private theorem old_role : ∀ p l, incB p l → ∃ x,
    portRole (p, portAt p l) = .inr x ∧ portGroup x = .inl l := by decide

private theorem link_role : ∀ e p a, atLink e p a →
    portRole (p,a) = .inl (linkEven e) ∨ portRole (p,a) = .inr (linkOdd e) := by
  unfold atLink
  decide

private theorem old_used : ∀ l : Fin 8, ∃ x, portGroup x = .inl l := by decide

private theorem port_linked : ∀ p a, ∃ e, atLink e p a := by unfold atLink; decide

variable {V : Type*} {k : ℕ} {R : V → V → Prop}

/-- The old-star incidences retained by the actual graph. -/
theorem Placement.port_old_inc (h : Placement portLayout k R) (p l) (hi : incB p l) :
    R (h.label (portLabel k p (portAt p l))) (h.label (.line (.inl l))) := by
  obtain ⟨x, hx, hg⟩ := old_role p l hi
  simpa only [portLabel, hx, pointTag, Sum.elim_inr, portLayout, hg] using h.line_inc x

/-- Either endpoint of a link is incident to each of its placement witnesses. -/
theorem Placement.port_link_inc (h : Placement portLayout k R) (e p a) (hi : atLink e p a)
    (j : Fin k) : R (h.label (portLabel k p a)) (h.label (.wit e j)) := by
  rcases link_role e p a hi with hy | hx
  · simpa only [portLabel, hy, pointTag, Sum.elim_inl, portLayout] using h.even_inc e j
  · simpa only [portLabel, hx, pointTag, Sum.elim_inr, portLayout] using h.odd_inc e j

/-- Even when a placement has extra dummy lines, every actual root has an incidence. -/
theorem Placement.root_used (h : Placement portLayout k R) (j : Fin k) (r : Rt) :
    ∃ x, R x (h.label (rootLabel j r)) := by
  cases r with
  | inl l =>
    obtain ⟨x, hx⟩ := old_used l
    exact ⟨_, by simpa only [portLayout, hx, rootLabel] using h.line_inc x⟩
  | inr e => exact ⟨_, h.even_inc e j⟩

/-- All port positions (including trailing ones) have a link, so belong to
any prescribed point side of the relation. -/
theorem Placement.port_used (h : Placement portLayout k R) (j : Fin k) (p a) :
    ∃ l, R (h.label (portLabel k p a)) l := by
  obtain ⟨e, he⟩ := port_linked p a
  exact ⟨_, h.port_link_inc e p a he j⟩

end E713.Ports
