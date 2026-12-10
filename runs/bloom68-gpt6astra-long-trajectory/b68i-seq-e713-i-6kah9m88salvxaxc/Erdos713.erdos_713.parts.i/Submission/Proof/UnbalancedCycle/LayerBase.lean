import Submission.Proof.UnbalancedCycle.Closing

/-! A loose-constant replacement for the theta-graph step of the BFS proof. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open SimpleGraph Finset
namespace UnbalancedCycle
universe u v
variable {V : Type u} {W : Type v}

/-- Only edges between two consecutive, specified levels are allowed. -/
def Layered (H : SimpleGraph V) (d : V → ℕ) (i : ℕ) : Prop :=
  ∀ ⦃x y⦄, H.Adj x y → (d x = i ∧ d y = i + 1) ∨ (d x = i + 1 ∧ d y = i)

lemma Layered.step_lower {H : SimpleGraph V} {d : V → ℕ} {i : ℕ}
    (hl : Layered H d i) {x y : V} (hx : d x = i) (hxy : H.Adj x y) : d y = i + 1 := by
  have := hl hxy
  omega

lemma Layered.step_upper {H : SimpleGraph V} {d : V → ℕ} {i : ℕ}
    (hl : Layered H d i) {x y : V} (hx : d x = i + 1) (hxy : H.Adj x y) : d y = i := by
  have := hl hxy
  omega

lemma Layered.support_lower {H : SimpleGraph V} {d : V → ℕ} {i : ℕ}
    (hl : Layered H d i) {x y : V} (p : H.Walk x y) (hx : i ≤ d x) :
    ∀ z ∈ p.support, i ≤ d z := by
  induction p with
  | nil => simpa using hx
  | @cons x y z hxy p ih =>
    have hy : i ≤ d y := by have := hl hxy; omega
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hx
    · exact ih hy w hw

/-- A two-step endpoint invariant propagates along every even walk.  This lemma
is used for ancestor labels; the path that closes the cycle is separately simple. -/
lemma Layered.even_walk_invariant {H : SimpleGraph V} {d : V → ℕ} {i : ℕ}
    (hl : Layered H d i) (f : V → W)
    (hstep : ∀ ⦃x z y : V⦄, d x = i → H.Adj x z → H.Adj z y → f x = f y)
    {n : ℕ} {x y : V} (p : H.Walk x y) (hx : d x = i) (hlen : p.length = 2 * n) :
    d y = i ∧ f x = f y := by
  induction n generalizing x y with
  | zero =>
    have hxy : x = y := p.eq_of_length_eq_zero (by simpa using hlen)
    subst y
    exact ⟨hx, rfl⟩
  | succ n ih =>
    cases p with
    | nil => simp at hlen
    | @cons x z y hxz p =>
      cases p with
      | nil => simp at hlen; omega
      | @cons z w y hzw p =>
        have hw : d w = i := hl.step_upper (hl.step_lower hx hxz) hzw
        have ht : p.length = 2 * n := by simp only [Walk.length_cons] at hlen; omega
        obtain ⟨hy, heq⟩ := ih p hw ht
        exact ⟨hy, (hstep hx hxz hzw).trans heq⟩

lemma Layered.even_walk_level {H : SimpleGraph V} {d : V → ℕ} {i : ℕ}
    (hl : Layered H d i) {n : ℕ} {x y : V} (p : H.Walk x y)
    (hx : d x = i) (hlen : p.length = 2 * n) : d y = i :=
  (hl.even_walk_invariant (fun _ => ()) (by intros; rfl) p hx hlen).1

/-- In a degree-8 core, equality at the endpoints of every simple length-4 path
forces equality between any two lower-level vertices with a common neighbor.
The proof builds the same length-3 tail for the two endpoints. -/
lemma two_step_invariant_of_four [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {d : V → ℕ} {i : ℕ} (hc : CoreDegree H 8) (hl : Layered H d i) (f : V → W)
    (hfour : ∀ ⦃x y : V⦄ (p : H.Walk x y), p.IsPath → p.length = 4 →
      d x = i → d y = i → f x = f y)
    {x z y : V} (hx : d x = i) (hxz : H.Adj x z) (hzy : H.Adj z y) : f x = f y := by
  classical
  have hy : d y = i := hl.step_upper (hl.step_lower hx hxz) hzy
  have hz : 0 < H.degree z := (H.degree_pos_iff_exists_adj z).mpr ⟨x, hxz.symm⟩
  have hzS : z ∉ ({x, y} : Finset V) := by simp [hxz.ne.symm, hzy.ne]
  have hbudget : ({x, y} : Finset V).card + 3 < 8 := by
    have : ({x, y} : Finset V).card ≤ 2 := card_le_two
    omega
  obtain ⟨t, p, hp, hlen, havoid⟩ := exists_path_avoiding H hc {x, y} 3 hbudget z hz hzS
  have hxnot : x ∉ p.support := fun h => havoid x h (by simp)
  have hynot : y ∉ p.support := fun h => havoid y h (by simp)
  let px : H.Walk x t := p.cons hxz
  let py : H.Walk y t := p.cons hzy.symm
  have hpx : px.IsPath := hp.cons hxnot
  have hpy : py.IsPath := hp.cons hynot
  have hpxlen : px.length = 4 := by simp [px, hlen]
  have hpylen : py.length = 4 := by simp [py, hlen]
  have ht : d t = i := hl.even_walk_level px hx (show px.length = 2 * 2 from hpxlen)
  exact (hfour px hpx hpxlen hx ht).trans (hfour py hpy hpylen hy ht).symm

/-- Parent data needed by the proof. The root condition is required only at
positive distance one, so disconnected original vertices can remain on the carrier. -/
structure RootedLevels (G : SimpleGraph V) where
  root : V
  depth : V → ℕ
  parent : V → V
  root_depth : depth root = 0
  down : ∀ x, 0 < depth x → G.Adj x (parent x) ∧ depth (parent x) + 1 = depth x
  first : ∀ x, depth x = 1 → parent x = root

namespace RootedLevels
variable {G H : SimpleGraph V} (R : RootedLevels G) {i : ℕ}

lemma grandparent_at_two {x : V} (hx : R.depth x = 2) :
    R.parent (R.parent x) = R.root := by
  have h := (R.down x (by omega)).2
  exact R.first _ (by omega)

lemma greatgrandparent_at_three {x : V} (hx : R.depth x = 3) :
    R.parent (R.parent (R.parent x)) = R.root := by
  have h := (R.down x (by omega)).2
  exact R.grandparent_at_two (by omega)

lemma copy8_of_six_parent_eq (hHG : H ≤ G) (hl : Layered H R.depth i)
    {x y : V} (p : H.Walk x y) (hp : p.IsPath) (hlen : p.length = 6)
    (hx : R.depth x = i) (hy : R.depth y = i) (hi : 0 < i)
    (heq : R.parent x = R.parent y) : Nonempty (Copy (cycleGraph 8) G) := by
  obtain ⟨hxa, ha⟩ := R.down x (by omega)
  obtain ⟨hya, _⟩ := R.down y (by omega)
  apply close_six R.depth i (p.mapLe hHG) (hp.mapLe hHG) (by simpa using hlen)
    hx hy (by omega) ?_ hxa (by simpa only [heq] using hya)
  simpa only [Walk.support_mapLe_eq_support] using hl.support_lower p hx.ge

lemma parent_eq_of_four (hHG : H ≤ G) (hl : Layered H R.depth i)
    (hfree : (cycleGraph 8).Free G) {x y : V}
    (p : H.Walk x y) (hp : p.IsPath) (hlen : p.length = 4)
    (hx : R.depth x = i) (hy : R.depth y = i) (hi : 2 ≤ i)
    (heq : R.parent (R.parent x) = R.parent (R.parent y)) : R.parent x = R.parent y := by
  by_contra hne
  obtain ⟨hxa, ha⟩ := R.down x (by omega)
  obtain ⟨hyb, hb⟩ := R.down y (by omega)
  obtain ⟨hac, hc⟩ := R.down (R.parent x) (by omega)
  obtain ⟨hbc, _⟩ := R.down (R.parent y) (by omega)
  apply hfree
  apply close_four R.depth i (p.mapLe hHG) (hp.mapLe hHG) (by simpa using hlen)
    hx hy (by omega) (by omega) (by omega) hne ?_ hxa hyb hac
    (by simpa only [heq] using hbc)
  simpa only [Walk.support_mapLe_eq_support] using hl.support_lower p hx.ge

/-- At level 3, any two lower vertices with a common neighbor must have the
same grandparent in a C8-free graph. Different grandparent branches give the
explicit length-6 closing path. -/
lemma grandparent_eq_of_two (hHG : H ≤ G) (hl : Layered H R.depth 3)
    (hfree : (cycleGraph 8).Free G) {x z y : V}
    (hx : R.depth x = 3) (hxz : H.Adj x z) (hzy : H.Adj z y) :
    R.parent (R.parent x) = R.parent (R.parent y) := by
  classical
  by_cases hxy : x = y
  · simp [hxy]
  have hy : R.depth y = 3 := hl.step_upper (hl.step_lower hx hxz) hzy
  by_contra hne
  have hne' : R.parent x ≠ R.parent y := fun h => hne (congrArg R.parent h)
  obtain ⟨hxa, ha⟩ := R.down x (by omega)
  obtain ⟨hyb, hb⟩ := R.down y (by omega)
  obtain ⟨haa, haaD⟩ := R.down (R.parent x) (by omega)
  obtain ⟨hbb, hbbD⟩ := R.down (R.parent y) (by omega)
  obtain ⟨hac, _⟩ := R.down (R.parent (R.parent x)) (by omega)
  obtain ⟨hbc, _⟩ := R.down (R.parent (R.parent y)) (by omega)
  rw [R.greatgrandparent_at_three hx] at hac
  rw [R.greatgrandparent_at_three hy] at hbc
  let p : H.Walk x y := .cons hxz (.cons hzy .nil)
  have hp : p.IsPath := by simp [p, Walk.isPath_def, hxz.ne, hxy, hzy.ne]
  apply hfree
  apply close_two R.depth 3 (p.mapLe hHG) (hp.mapLe hHG) (by simp [p])
    hx hy (by omega) (by omega) (by omega) (by omega) (by simp [R.root_depth])
    hne' hne ?_ hxa hyb haa hbb hac hbc
  simpa only [Walk.support_mapLe_eq_support] using hl.support_lower p hx.ge

end RootedLevels
end UnbalancedCycle
