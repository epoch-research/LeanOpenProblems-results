import Submission.HeavyPath
import Submission.BroomDef

/-! # Routing the heavy case

Reserve both rooted trees before routing any edges. For each ordered pair `(a,b)`,
pack a chain ending at the leaf of arm `a` on broom center `b`, then append that
arm in reverse. A zero-length arm has no positive positions and contributes no
interior vertices, even if many chains finish at the same center.
-/

namespace E571

open Finset HeavyPath

/-- A common sufficient size for each relay pool and the rich-pair multiplicity. The
three summands budget the two rooted trees, previously packed chains, and the current chain. -/
def heavyRouteSize (k m : ℕ) : ℕ :=
  ((1+m) + (1+(m+m*(m*k)))) + m*m*(k+1) + k*(k+3)

namespace HeavyRoute

private abbrev Label (m i : ℕ) := (Unit ⊕ Fin m) ⊕ BroomNode m m i

variable {V : Type*} {G : SimpleGraph V} {m i : ℕ} {Y Z : Finset V}

/-- Injectively label the entire first star and second broom, not just their centers. -/
private def tree (p : V) (A : Fin m ↪ V) (ha : ∀ a, G.Adj p (A a))
    (br : Broom G m m i Y Z) (hp : p ∈ Z) (hA : ∀ a, A a ∈ Z) : Label m i ↪ V :=
  ⟨Sum.elim (Sum.elim (fun _ => p) A) br.node, by
    apply Function.Injective.sumElim
    · apply Function.Injective.sumElim
      · exact fun _ _ _ => Subsingleton.elim ..
      · exact A.injective
      · exact fun _ a => (ha a).ne
    · exact br.node.injective
    · intro u t eq
      cases u with
      | inl _ => exact br.avoid t (eq ▸ hp)
      | inr a => exact br.avoid t (eq ▸ hA a)⟩

private def center (i : ℕ) : CenterLabel (Fin m) (Fin m) → Label m i
  | .inl false => .inl (.inl ())
  | .inl true => .inr (.inl ())
  | .inr (.inl a) => .inl (.inr a)
  | .inr (.inr b) => .inr (.inr (.inl b))

private theorem center_inj : Function.Injective (center (m := m) i) := by
  rintro ((_|_) | (a|b)) ((_|_) | (a'|b')) h <;> simp_all [center] <;> rfl

private def armKey (e : Fin m × Fin m) (d : Fin i) : Label m i :=
  .inr (.inr (.inr (e.2,e.1,d)))

private theorem arm_ne_center (e : Fin m × Fin m) (d : Fin i) (c) : armKey e d ≠ center i c := by
  rcases c with ((_|_) | (a|b)) <;> simp [armKey, center]

private theorem arm_inj_edge {e e' : Fin m × Fin m} {d d' : Fin i}
    (h : armKey e d = armKey e' d') : e = e' := by
  obtain ⟨hb,ha,_⟩ : e.2 = e'.2 ∧ e.1 = e'.1 ∧ d = d' := by simpa [armKey] using h
  exact Prod.ext ha hb

private def tailKey (e : Fin m × Fin m) (t : Fin (i+1)) : Label m i :=
  .inr (broomPos e.2 e.1 t.rev)

private theorem tailKey_before_end (e : Fin m × Fin m) (t : Fin (i+1)) (ht : t.val < i) :
    ∃ d, tailKey e t = armKey e d := by
  rcases Fin.eq_zero_or_eq_succ t.rev with eq | ⟨d,eq⟩
  · have h := congrArg Fin.val eq
    simp only [Fin.val_rev, Fin.val_zero] at h
    omega
  · exact ⟨d, by simp [tailKey, eq, broomPos, armKey]⟩

private theorem broomPos_inj (a b : Fin m) : Function.Injective (broomPos (i := i) b a) := by
  intro s t eq
  cases s using Fin.cases <;> cases t using Fin.cases <;> simp_all [broomPos]

end HeavyRoute

open HeavyRoute

/-- `h` alternating heavy `j`-links followed by one private broom arm of length `i`.
The first star and the broom are separated by `Z`. No disjointness of the relay pools
from either star is required, and the two pools need not be assumed disjoint. -/
theorem heavy_route {V : Type*} {G : SimpleGraph V} {k m h j i M : ℕ}
    {X Y Z : Finset V} (hk : k = h*j+i) (hj : 2 ≤ j) (hjk : j ≤ k) (hh : 1 ≤ h) (hi : i < j)
    (hX : heavyRouteSize k m ≤ X.card) (hY : heavyRouteSize k m ≤ Y.card)
    (hM : heavyRouteSize k m ≤ M) (rich : ∀ x ∈ X, ∀ y ∈ Y, RichPair G j M x y)
    (p : V) (A : Fin m ↪ V) (ha : ∀ a, G.Adj p (A a))
    (hside : ∀ a, A a ∈ (if h % 2 = 1 then X else Y))
    (br : Broom G m m i Y Z) (hpZ : p ∈ Z) (hAZ : ∀ a, A a ∈ Z) :
    Nonempty (Routed G k (fun (_ _ : Fin m) => True)) := by
  classical
  let T := tree p A ha br hpZ hAZ
  let F := univ.image T
  have memF (v : Label m i) : T v ∈ F := mem_image_of_mem _ (mem_univ _)
  have bound : F.card ≤ ((1+m) + (1+(m+m*(m*i)))) := by
    simpa [F, Label, BroomNode] using (card_image_le (s := univ) (f := T))
  let E := Fin m × Fin m
  let x (e : E) := A e.1
  let tail (e : E) : PFrame V i := fun d => T (tailKey e d)
  have goodTail (e : E) : IsSP G (tail e) := by
    apply good_reverse (p := fun d : Fin (i+1) => br.node (broomPos e.2 e.1 d))
    exact ⟨br.node.injective.comp (broomPos_inj ..), br.along e.2 e.1⟩
  have x_ne_tail (e : E) (d) : x e ≠ tail e d := by
    intro eq
    change A e.1 = br.node (broomPos e.2 e.1 d.rev) at eq
    exact br.avoid _ (eq ▸ hAZ e.1)
  let y (e : E) := tail e 0
  have y_in (e : E) : y e ∈ Y := by
    change br.node (broomPos e.2 e.1 (0 : Fin (i+1)).rev) ∈ Y
    simpa using br.leaf_mem e.2 e.1
  have fresh (e : E) (U : Finset V) (size : U.card ≤ F.card + Fintype.card E * (h*j+1)) :
      ∃ v, Link G (h*j) (x e) (y e) U v := by
    apply alternating hX hY hM rich h hh _ _ (hside e.1) (y_in e) (x_ne_tail e 0) U
    simp only [E, Fintype.card_prod, Fintype.card_fin] at size
    unfold heavyRouteSize
    have hhk : h ≤ k := (Nat.le_mul_of_pos_right h (show 0 < j by omega)).trans (by omega)
    have hi' := Nat.mul_le_mul_left m (Nat.mul_le_mul_left m (show i ≤ k by omega))
    have hl' := Nat.mul_le_mul_left (m*m) (show h*j+1 ≤ k+1 by omega)
    have hh' := Nat.mul_le_mul hhk (show j+3 ≤ k+3 by omega)
    omega
  obtain ⟨f,hf,hs⟩ := pack x y F fresh
  have prefix_ne (e : E) (s) (hsI : Internal s) (c : Label m i) : f e s ≠ T c :=
    fun eq => (hf e).2.2.2 s hsI (eq ▸ memF _)
  have apart (e : E) (s : Fin (h*j+1)) (hsL : s.val < h*j) (t) : f e s ≠ tail e t := by
    by_cases he : s = 0
    · subst s; rw [(hf e).2.1]; exact x_ne_tail e t
    · exact prefix_ne e s ⟨Nat.pos_of_ne_zero (fun h0 => he (Fin.ext h0)),hsL⟩ _
  let route (e : E) := join (f e) (tail e)
  have classify (e : E) (u) (hu : Internal u) :
      (∃ s, Internal s ∧ route e u = f e s) ∨ ∃ d, route e u = T (armKey e d) := by
    rcases join_cases (f e) (tail e) hu with hc | ⟨t,ht,eq⟩
    · exact Or.inl hc
    · obtain ⟨d,hd⟩ := tailKey_before_end e t ht
      exact Or.inr ⟨d,eq.trans (congrArg T hd)⟩
  rw [hk]
  refine ⟨{ nodes := ⟨fun c => T (center i c), T.injective.comp center_inj⟩,
            leftAdj := ha, rightAdj := br.adj, path := fun e => route e.val,
            good := fun e => good_join _ _ (hf e.val).1 (goodTail _) (hf e.val).2.2.1 (apart _),
            start := fun e => (join_zero _ _ (hf e.val).2.2.1).trans (hf e.val).2.1,
            finish := ?_, avoid := ?_, sep := ?_ }⟩
  · intro e
    change join (f e.val) (tail e.val) (Fin.last (h*j+i)) = T (center i (.inr (.inr e.val.2)))
    rw [join_last]
    simp [tail, tailKey, center, broomPos]
  · intro e u hu c eq
    rcases classify e.val u hu with ⟨s,hsI,hp⟩ | ⟨d,hd⟩
    · exact prefix_ne _ s hsI _ (hp.symm.trans eq)
    · exact arm_ne_center e.val d c (T.injective (hd.symm.trans eq))
  · intro e e' hne u v hu hv eq
    have hed : e.val ≠ e'.val := fun he => hne (Subtype.ext he)
    change route e.val u = route e'.val v at eq
    rcases classify e.val u hu with ⟨s,hsI,hp⟩ | ⟨d,hd⟩ <;>
      rcases classify e'.val v hv with ⟨t,htI,hq⟩ | ⟨d',hd'⟩
    · exact hs _ _ hed s t hsI htI (hp.symm.trans (eq.trans hq))
    · exact prefix_ne _ s hsI _ (hp.symm.trans (eq.trans hd'))
    · exact prefix_ne _ t htI _ (hq.symm.trans (eq.symm.trans hd))
    · exact hed (arm_inj_edge (T.injective (hd.symm.trans (eq.trans hd'))))

end E571
