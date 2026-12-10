import Submission.E66PhysicalChart

/-! Path observations on actual summands. A path edge can be used in either direction and
can act on *either* summand. At an erased edge neither a physical test nor a degree is used.
A grouped new input obtained by inverting a known high output pins each of its subchunks
at bounded cost, even if they belong to different incidence components. -/
noncomputable section
namespace E66PhysicalGraph
open E66Layout
namespace Comparison

variable {G : Comparison}
abbrev Label (G : Comparison) := Raw G.w × Raw G.w

private def pick {w : ℕ} (right : Bool) (z : Raw w × Raw w) : Raw w := if right then z.2 else z.1

private theorem pick_injOn {w T : ℕ} (b : Bool) : Set.InjOn (pick (w := w) b)
    {z | z.1.val + z.2.val = T} := by
  intro x hx y hy he
  change x.1.val + x.2.val = T at hx
  change y.1.val + y.2.val = T at hy
  cases b
  · change x.1 = y.1 at he
    exact Prod.ext he (Fin.ext (by rw [he] at hx; omega))
  · change x.2 = y.2 at he
    exact Prod.ext (Fin.ext (by rw [he] at hx; omega)) he

/-- The relation of the *actual two-ended observations* in one chart. Only true pairs
occur here; in particular no degree is silently claimed for totalized Nat subtraction. -/
def arc (G : Comparison) (c : G.Chart) (u v : G.V) (x y : G.Label) : Prop :=
  ∃ a ∈ G.fiber c, G.pair u a = x ∧ G.pair v a = y

private theorem arc_degree {u v : G.V} (c : G.Chart) (b : Bool) {R : Raw G.w → Raw G.w → Prop}
    {K : ℕ} (hr : BiDeg R K) (holds : ∀ a ∈ G.fiber c, R (pick b (G.pair u a)) (pick b (G.pair v a))) :
    BiDeg (G.arc c u v) K := by
  constructor
  · intro x
    apply (Set.ncard_le_ncard_of_injOn (pick b) (t := {y | R (pick b x) y}) ?_ ?_).trans (hr.row _)
    · rintro _ ⟨a, ha, rfl, rfl⟩; exact holds a ha
    · apply (pick_injOn (T := total (G.slot v) G.n (c.2 v)) b).mono
      rintro _ ⟨a, ha, _, rfl⟩; exact fiber_sum ha v
  · intro y
    apply (Set.ncard_le_ncard_of_injOn (pick b) (t := {x | R x (pick b y)}) ?_ ?_).trans (hr.col _)
    · rintro _ ⟨a, ha, rfl, rfl⟩; exact holds a ha
    · apply (pick_injOn (T := total (G.slot u) G.n (c.2 u)) b).mono
      rintro _ ⟨a, ha, rfl, _⟩; exact fiber_sum ha u

/-- Only geometric placements, surviving membership, units and local wrapper limits. -/
def Step (G : Comparison) (U : ℕ) (u v : G.V) : Prop :=
  NativeEdge G.P G.old G.kept U (G.slot u) (G.slot v) ∨
    NativeEdge G.P G.new G.right U (G.slot u) (G.slot v)

theorem Step.degree {U : ℕ} {u v : G.V} (h : G.Step U u v) (c : G.Chart) :
    BiDeg (G.arc c u v) ((2*U)^2) := by
  rcases h with e | e <;> obtain ⟨R, hd, he⟩ := e.spec
  · exact arc_degree c false hd (fun a ha => he a ha.1.oldPass)
  · exact arc_degree c true hd (fun a ha => he (G.n-a) (ha.1.newTests G))

/-- A high slot is fixed on both summands by the old macro and its top carry. A new
link with such an output can instead anchor its input, including the two reference slots
inside a `2*w` input. `lower`/`upper` refer to actual bit positions. -/
inductive Anchor (G : Comparison) (U : ℕ) : Slot → Prop
  | high (s : Slot) (known : G.top ≤ s.start) : Anchor G U s
  | invert (s y : Slot) (link : NativeEdge G.P G.new G.right U s y) (known : G.top ≤ y.start) : Anchor G U s
  | lower (lo h : ℕ) : Anchor G U ⟨lo,h+h⟩ → Anchor G U ⟨lo,h⟩
  | upper (lo h : ℕ) : Anchor G U ⟨lo,h+h⟩ → Anchor G U ⟨lo+h,h⟩

theorem Anchor.right_bound {U : ℕ} (hu : 0 < U) {s : Slot} (h : G.Anchor U s) (c : G.Chart) :
    ((fun a => read s (G.n-a)) '' G.fiber c).ncard ≤ (2*U)^2 := by
  induction h with
  | high s h =>
    apply le_trans ((Set.ncard_le_one ((G.fiber_finite c).image _)).2 ?_) (Nat.one_le_pow _ _ (by omega))
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b,hb,rfl⟩
    exact (fiber_above ha hb s h).2
  | invert s y e h =>
    obtain h0 | ⟨b,hb⟩ := (G.fiber c).eq_empty_or_nonempty
    · simp [h0]
    obtain ⟨R, hd, he⟩ := e.spec
    apply (Set.ncard_le_ncard (t := {x | R x (read y (G.n-b))}) ?_).trans (hd.col _)
    rintro _ ⟨a,ha,rfl⟩
    rw [← (fiber_above ha hb y h).2]
    exact he _ (ha.1.newTests G)
  | lower lo h _ ih =>
    have he : (fun a => read ⟨lo,h⟩ (G.n-a)) = (fun z => (halves h z).1) ∘ (fun a => read ⟨lo,h+h⟩ (G.n-a)) := by
      funext a; simp only [Function.comp_apply, halves_read]
    rw [he, Set.image_comp]; exact (Set.ncard_image_le (Set.toFinite _)).trans ih
  | upper lo h _ ih =>
    have he : (fun a => read ⟨lo+h,h⟩ (G.n-a)) = (fun z => (halves h z).2) ∘ (fun a => read ⟨lo,h+h⟩ (G.n-a)) := by
      funext a; simp only [Function.comp_apply, halves_read]
    rw [he, Set.image_comp]; exact (Set.ncard_image_le (Set.toFinite _)).trans ih

theorem Anchor.pair_bound {U : ℕ} (hu : 0 < U) {j : G.V} (h : G.Anchor U (G.slot j)) (c : G.Chart) :
    (G.pair j '' G.fiber c).ncard ≤ (2*U)^2 := by
  have hi : Set.InjOn (pick true) (G.pair j '' G.fiber c) :=
    (pick_injOn (T := total (G.slot j) G.n (c.2 j)) true).mono (by
      rintro _ ⟨a,ha,rfl⟩; exact fiber_sum ha j)
  rw [← hi.ncard_image, Set.image_image]; exact h.right_bound hu c

structure Path (G : Comparison) where
  len : ℕ
  v : Fin (len+1) → G.V
  cut : Option (Fin len) := none

namespace Path
variable (A : G.Path)
structure Good (U : ℕ) : Prop where
  first : G.Anchor U (G.slot (A.v 0))
  last : G.Anchor U (G.slot (A.v (Fin.last A.len)))
  edges : ∀ i, some i ≠ A.cut → G.Step U (A.v i.castSucc) (A.v i.succ)

abbrev Labels := Fin (A.len+1) → G.Label
def obs (a : ℕ) : A.Labels := fun i => G.pair (A.v i) a

/-- Physical path count after an optional deletion. The cost of two endpoints allows
bounded inverted anchors, not just constants. For `cut = some _` only `len-1` edge factors
are actually used in the proof. -/
theorem count {U : ℕ} (hu : 0 < U) (g : A.Good U) (c : G.Chart) :
    (A.obs '' G.fiber c).ncard ≤ ((2*U)^2)^(A.len+2) := by
  let K := (2*U)^2
  let S := A.obs '' G.fiber c
  let ends (z : A.Labels) := (z 0, z (Fin.last A.len))
  let R (i : Fin A.len) := G.arc c (A.v i.castSucc) (A.v i.succ)
  have hm : (ends '' S).ncard ≤ K*K := by
    refine (Set.ncard_le_ncard (t := (G.pair (A.v 0) '' G.fiber c) ×ˢ
      (G.pair (A.v (Fin.last A.len)) '' G.fiber c)) ?_).trans ?_
    · rintro _ ⟨_, ⟨a,ha,rfl⟩, rfl⟩; exact ⟨⟨a,ha,rfl⟩, ⟨a,ha,rfl⟩⟩
    · rw [Set.ncard_prod]; exact Nat.mul_le_mul (g.first.pair_bound hu c) (g.last.pair_bound hu c)
  have hs (z) (_ : z ∈ ends '' S) : {p ∈ S | ends p = z}.ncard ≤ K^A.len := by
    have ha (a) (hm : a ∈ G.fiber c) (i : Fin A.len) : R i (A.obs a i.castSucc) (A.obs a i.succ) :=
      ⟨a,hm,rfl,rfl⟩
    rcases hh : A.cut with _ | cut
    · apply (Set.ncard_le_ncard (t := E66LinkCount.pathLabels R z.1) ?_).trans
        (E66LinkCount.ncard_pathLabels_le_pow _ _ K fun i => ((g.edges i (by simp [hh])).degree c).row)
      rintro _ ⟨⟨a,hm,rfl⟩,he⟩; exact ⟨congrArg Prod.fst he, ha a hm⟩
    · apply (Set.ncard_le_ncard (t := E66LinkCount.cutPathLabels R cut z.1 z.2) ?_).trans
        ((E66LinkCount.ncard_cutPathLabels_le_pow _ _ _ _ K (fun i hi =>
          ((g.edges i (by simpa [hh] using hi.ne)).degree c).row) (fun i hi =>
          ((g.edges i (by simpa [hh] using hi.ne')).degree c).col)).trans
          (Nat.pow_le_pow_right (by dsimp [K]; positivity) (Nat.sub_le ..)))
      rintro _ ⟨⟨a,hm,rfl⟩,he⟩; exact ⟨congrArg Prod.fst he, congrArg Prod.snd he, fun i _ => ha a hm i⟩
  exact (E66LinkCount.ncard_le_image_mul_fiber S ends _ hs).trans
    ((Nat.mul_le_mul_right _ hm).trans_eq (by change K*K*K^A.len = K^(A.len+2); ring))

end Path
end Comparison
end E66PhysicalGraph
