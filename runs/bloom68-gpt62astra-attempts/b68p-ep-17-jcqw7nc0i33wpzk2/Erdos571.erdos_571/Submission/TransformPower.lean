import Submission.TransformShape

namespace E571.Shape.Step
variable (T : Shape) (k t : ℕ)

/-- Inclusion of the old vertices after identifying the roots of the copies. -/
def oldV : T.Vert t → (T.step k).Vert t
  | .inl r => .inl (.inl r)
  | .inr (i,u) => .inr (i,.inl u)

@[simp] theorem liftV_old (i : Fin t) (v : T.R ⊕ T.U) :
    (T.step k).liftV i (old T k v) = oldV T k t (T.liftV i v) := by cases v <;> rfl

/-- Each vertex of the new power is an old vertex, a midpoint of a copied
edge, or a shared pole in the anchored layout of the old power. -/
def node : (T.step k).Vert t → (T.power t).Nodes k
  | .inl (.inl r) => Frame.old (.inl r)
  | .inl (.inr s) => Frame.pole s.val
  | .inr (i,.inl u) => Frame.old (.inr (i,u))
  | .inr (i,.inr (e,j)) => Frame.mid (i,e) j

theorem node_injective : Function.Injective (node T k t) := by
  rintro ((r|⟨s,hs⟩)|⟨i,(u|⟨e,j⟩)⟩) ((r'|⟨s',hs'⟩)|⟨i',(u'|⟨e',j'⟩)⟩) h <;>
    cases h <;> rfl

@[simp] theorem node_oldV (v : T.Vert t) : node T k t (oldV T k t v) = Frame.old v := by
  cases v <;> rfl

theorem mem_range_node (v : (T.power t).Nodes k) :
    v ∈ Set.range (node T k t) ↔ match v with
      | .inl s => ∃ u : T.U, T.col (.inr u) = s
      | .inr _ => True := by
  rcases v with s | (v | ⟨⟨i,e⟩,j⟩)
  · constructor
    · rintro ⟨((r|p)|⟨i,(u|⟨e,j⟩)⟩),h⟩ <;> simp [node] at h
      exact h ▸ p.property
    · intro hs
      exact ⟨.inl (.inr ⟨s,hs⟩), rfl⟩
  · exact iff_true_intro ⟨oldV T k t v, node_oldV T k t v⟩
  · exact iff_true_intro ⟨.inr (i,.inr (e,j)), rfl⟩

@[simp] theorem node_lift_along (i : Fin t) (e : T.E) (j : Fin (k+2)) :
    node T k t ((T.step k).liftV i (along T k e j)) = (T.power t).along k (i,e) j := by
  unfold along Frame.along
  split_ifs
  · rw [liftV_old, node_oldV]; rfl
  · rfl
  · rw [liftV_old, node_oldV]; rfl

/-- Restrict an anchored layout to the required poles and spokes, keeping
all replacement paths. This works even for an empty power. -/
theorem anchored_occurs {W : Type} {G : SimpleGraph W} (h : (T.power t).Anchored k G) :
    ((T.step k).power t).Occurs G := by
  obtain ⟨f, hs, hp⟩ := h
  refine ⟨⟨fun v => f (node T k t v), f.injective.comp (node_injective T k t)⟩, ?_⟩
  rintro ⟨i,a⟩
  apply (oriented_iff T k (P := fun x y => G.Adj (f (node T k t ((T.step k).liftV i x)))
    (f (node T k t ((T.step k).liftV i y)))) (fun _ _ h => h.symm) a).mpr
  rcases a with u | ⟨e,j⟩
  · exact hs (.inr (i,u))
  · simpa only [left, right, node_lift_along] using hp (i,e) j

/-- Xoring with the fixed coloring exchanges proper colorings and Bool labels
which are equal across every edge. Thus rigidity means the latter are constant. -/
private theorem rigid_iff_const (F : Frame) : F.Rigid ↔
    ∀ d : F.V → Bool, (∀ e, d (F.src e) = d (F.dst e)) → ∃ s, ∀ v, d v = s := by
  constructor
  · intro h d hd
    obtain ⟨s, hs⟩ := h (fun v => xor (F.col v) (d v)) (by intro e; simp [hd e])
    refine ⟨s, fun v => ?_⟩
    cases hv : F.col v <;> simpa [hv] using hs v
  · intro h c hc
    obtain ⟨s, hs⟩ := h (fun v => xor (F.col v) (c v)) (by
      intro e
      have hne := hc e
      cases ha : c (F.src e) <;> cases hb : c (F.dst e) <;> simp_all)
    refine ⟨s, fun v => ?_⟩
    have hv := hs v
    cases h₁ : F.col v <;> cases h₂ : c v <;> simp_all

private theorem path_const {α : Type} {m : ℕ} (g : Fin (m+1) → α)
    (h : ∀ i : Fin m, g i.castSucc = g i.succ) (j : Fin (m+1)) : g j = g 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => exact (h i).symm.trans ih

/-- A label constant along new edges agrees at the old ends of each path.
Old rigidity fixes it on old vertices, and the paths and spokes then fix it
on all midpoints and retained poles. -/
theorem power_rigid (ht : 0 < t) (hR : (T.power t).Rigid) : ((T.step k).power t).Rigid := by
  apply (rigid_iff_const _).mpr
  intro d hd
  have hraw (i : Fin t) (a : E T k) :
      d ((T.step k).liftV i (left T k a)) = d ((T.step k).liftV i (right T k a)) :=
    (oriented_iff T k (P := fun x y => d ((T.step k).liftV i x) = d ((T.step k).liftV i y))
      (fun _ _ h => h.symm) a).mp (hd (i,a))
  have hal (i : Fin t) (e : T.E) (j : Fin (k+2)) :
      d ((T.step k).liftV i (along T k e j)) = d (oldV T k t (T.liftV i (T.src e))) := by
    simpa only [along_zero, liftV_old] using path_const
      (fun j => d ((T.step k).liftV i (along T k e j))) (fun n => hraw i (.inr (e,n))) j
  obtain ⟨s, hs⟩ := (rigid_iff_const _).mp hR (fun v => d (oldV T k t v)) (by
    rintro ⟨i,e⟩
    change d (oldV T k t (T.liftV i (T.src e))) = d (oldV T k t (T.liftV i (T.dst e)))
    simpa only [along_last, liftV_old] using (hal i e (Fin.last (k+1))).symm)
  refine ⟨s, ?_⟩
  rintro ((r|p)|⟨i,(u|⟨e,j⟩)⟩)
  · exact hs (.inl r)
  · obtain ⟨u,hu⟩ := p.property
    let i : Fin t := ⟨0,ht⟩
    have hp : side T u = p := Subtype.ext hu
    have hh := hraw i (.inl u)
    change d (.inl (.inr (side T u))) = d (.inr (i,.inl u)) at hh
    rw [hp] at hh
    exact hh.trans (hs (.inr (i,u)))
  · exact hs (.inr (i,u))
  · have hh := hal i e j.castSucc.succ
    rw [along_mid] at hh
    exact hh.trans (hs _)

end E571.Shape.Step
