import Submission.Chain.Contract

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Cut exploration of a labelled form, and upper counts for its canonical rows. -/
namespace SC
open Finset
open scoped Classical
noncomputable section

namespace TreeCount

/-- A counting fiber in which the values at all vertices of `S` are prescribed. -/
def pinned (P : Form) (H : Host) (o : Bool) (S : Finset ℕ) (g : Lab) : Finset Lab :=
  (rows P H o).filter (fun f ↦ ∀ x ∈ S, f x = g x)

lemma pin_fiber {P : Form} {H : Host} {o : Bool} {S : Finset ℕ} {g : Lab}
    {y : ℕ} (hy : y ∉ S) (z : ℕ) :
    ((pinned P H o S g).filter fun f ↦ f y = z) =
      pinned P H o (insert y S) (Function.update g y z) := by
  ext f
  simp only [pinned, mem_filter, forall_mem_insert, Function.update_self]
  have hu (x) (hx : x ∈ S) : Function.update g y z x = g x :=
    Function.update_of_ne (show x ≠ y from fun e ↦ hy (e ▸ hx)) _ _
  constructor
  · rintro ⟨⟨hr, hg⟩, hz⟩
    exact ⟨hr, hz, fun x hx ↦ (hg x hx).trans (hu x hx).symm⟩
  · rintro ⟨hr, hz, hg⟩
    exact ⟨⟨hr, fun x hx ↦ (hg x hx).trans (hu x hx)⟩, hz⟩

lemma pin_singleton (P : Form) (H : Host) (o : Bool) (x z : ℕ) :
    pinned P H o {x} (fun _ ↦ z) = (rows P H o).filter (fun f ↦ f x = z) := by
  simp [pinned]

/-- Uniform upper fiber sizes bound the size of a finite family. -/
lemma fiber_upper {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (t : Finset β) {m : ℕ}
    (ht : ∀ a ∈ s, f a ∈ t) (hm : ∀ b ∈ t, (s.filter fun a ↦ f a = b).card ≤ m) :
    s.card ≤ t.card * m := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) (fun _ ha ↦ ht _ ha)]
  simpa using sum_le_sum hm

/-- Lower fiber sizes on even a subset of the possible values give a lower bound. -/
lemma fiber_lower {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (t : Finset β) {m : ℕ}
    (hm : ∀ b ∈ t, m ≤ (s.filter fun a ↦ f a = b).card) : t.card * m ≤ s.card := by
  calc
    _ ≤ ∑ b ∈ t, (s.filter fun a ↦ f a = b).card := by simpa using sum_le_sum hm
    _ = _ := sum_card_fiberwise_eq_card_filter s t f
    _ ≤ _ := card_filter_le ..

/-- Work backwards from the full vertex set. At every proper nonempty set a cut edge
supplies an old vertex and an adjacent fresh vertex (no connectedness of `S` needed). -/
lemma cut_induction {P : Form} (hc : P.Conn) {Q : Finset ℕ → Prop} (hfull : Q P.verts)
    (step : ∀ S ⊆ P.verts, ∀ x ∈ S, ∀ y ∈ P.verts, y ∉ S → P.Join x y →
      Q (insert y S) → Q S) {S : Finset ℕ} (hS : S ⊆ P.verts) (hne : S.Nonempty) : Q S := by
  refine strongDownwardInduction (p := fun T ↦ T ⊆ P.verts → T.Nonempty → Q T)
    (n := P.verts.card) ?_ S (card_le_card hS) hS hne
  intro T ih _ hT hn
  by_cases he : T = P.verts
  · exact he ▸ hfull
  obtain ⟨x, hx, y, hy, hexy⟩ := hc T (Finset.ssubset_iff_subset_ne.mpr ⟨hT, he⟩) hn
  obtain ⟨hyv, hyn⟩ := mem_sdiff.mp hy
  have hsub := insert_subset hyv hT
  exact step T hT x hx y hyv hyn hexy (ih (card_le_card hsub) (ssubset_insert hyn)
    hsub (insert_nonempty ..))

lemma remaining_succ {P : Form} {S : Finset ℕ} {y : ℕ} (hS : S ⊆ P.verts)
    (hyv : y ∈ P.verts) (hy : y ∉ S) : P.verts.card - S.card =
      (P.verts.card - (insert y S).card) + 1 := by
  have h := card_le_card (insert_subset hyv hS)
  rw [card_insert_of_notMem hy] at h ⊢
  omega

lemma tree_nonempty {P : Form} (ht : P.Tree) : P.verts.Nonempty :=
  card_pos.mp (by rw [← ht.2.2]; omega)

lemma row_fits {P : Form} {H : Host} {o : Bool} {f : Lab} (hf : f ∈ rows P H o) :
    P.Fits H o f := (mem_filter.mp hf).2

lemma row_off {P : Form} {H : Host} {o : Bool} {f : Lab} (hf : f ∈ rows P H o)
    {x : ℕ} (hx : x ∉ P.verts) : f x = 0 := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_filter.mp hf).1
  simp [hx]

lemma adj_swap {H : Host} {a b : ℕ} : H.Adj a b → H.Adj b a := Or.symm

lemma fits_join {P : Form} {H : Host} {o : Bool} {f : Lab} (hf : P.Fits H o f)
    {x y : ℕ} (h : P.Join x y) : H.Adj (f x) (f y) := by
  rcases h with h | h
  · exact hf.2.2 (x,y) h
  · exact adj_swap (hf.2.2 (y,x) h)

end TreeCount
open TreeCount

/-- From a nonempty prescribed restriction there are at most `D` choices at each
remaining vertex. The pinned set may be disconnected and its prescription arbitrary. -/
theorem tree_ext_bound {P : Form} {H : Host} {o : Bool} {S : Finset ℕ} {D : ℕ}
    (hP : P.Tree) (hS : S ⊆ P.verts) (hne : S.Nonempty) (hD : ∀ x, (H.nb x).card ≤ D)
    (g : Lab) : ((rows P H o).filter (fun f ↦ ∀ x ∈ S, f x = g x)).card ≤
      D ^ (P.verts.card - S.card) := by
  refine cut_induction (Q := fun T ↦ ∀ a : Lab, (pinned P H o T a).card ≤
    D ^ (P.verts.card - T.card)) hP.2.1 ?_ ?_ hS hne g
  · intro a
    rw [Nat.sub_self, pow_zero, card_le_one]
    intro f hf k hk
    obtain ⟨hf, hf'⟩ := mem_filter.mp hf
    obtain ⟨hk, hk'⟩ := mem_filter.mp hk
    funext v
    by_cases hv : v ∈ P.verts
    · exact (hf' v hv).trans (hk' v hv).symm
    · exact (row_off hf hv).trans (row_off hk hv).symm
  · intro T hT x hx y hy hyn hj ih a
    rw [remaining_succ hT hy hyn, pow_succ, mul_comm]
    refine (fiber_upper (pinned P H o T a) (fun f ↦ f y) (H.nb (a x)) ?_ ?_).trans
      (Nat.mul_le_mul_right _ (hD _))
    · intro f hf
      obtain ⟨hr, hp⟩ := mem_filter.mp hf
      have hfit := row_fits hr
      exact mem_filter.mpr ⟨(hfit.2.1 y hy).1, hp x hx ▸ fits_join hfit hj⟩
    · intro z _
      simpa only [← pin_fiber (P := P) (H := H) (o := o) (g := a) hyn z] using
        ih (Function.update a y z)

/-- A menu of possible restrictions costs at most its size times the single-fiber
bound. No injectivity, canonicity, or distinctness on `S` is assumed of the menu. -/
theorem tree_restriction_bound {P : Form} {H : Host} {o : Bool} {S : Finset ℕ} {D : ℕ}
    (hP : P.Tree) (hS : S ⊆ P.verts) (hne : S.Nonempty) (hD : ∀ x, (H.nb x).card ≤ D)
    (R : Finset Lab) : ((rows P H o).filter
      (fun f ↦ ∃ g ∈ R, ∀ x ∈ S, f x = g x)).card ≤ R.card * D ^ (P.verts.card - S.card) := by
  calc
    _ ≤ (R.biUnion (pinned P H o S)).card := by
      apply card_le_card
      intro f hf
      obtain ⟨hr, g, hg, he⟩ := mem_filter.mp hf
      exact mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨hr, he⟩⟩
    _ ≤ ∑ g ∈ R, (pinned P H o S g).card := card_biUnion_le
    _ ≤ ∑ _g ∈ R, D ^ (P.verts.card - S.card) := sum_le_sum (fun g _ ↦ tree_ext_bound hP hS hne hD g)
    _ = _ := by simp

/-- In particular deleting a set of leaves (or any vertices) costs at most one
factor of `D` per deleted vertex, as long as one prescribed vertex remains. -/
theorem tree_delete_bound {P : Form} {H : Host} {o : Bool} {U : Finset ℕ} {D : ℕ}
    (hP : P.Tree) (hU : U ⊆ P.verts) (hne : (P.verts \ U).Nonempty) (hD : ∀ x, (H.nb x).card ≤ D)
    (g : Lab) : ((rows P H o).filter (fun f ↦ ∀ x ∈ P.verts \ U, f x = g x)).card ≤ D ^ U.card := by
  have he : P.verts.card - (P.verts \ U).card = U.card := by
    have := card_sdiff_add_card_eq_card hU
    omega
  simpa only [he] using tree_ext_bound (o := o) hP sdiff_subset hne hD g

/-- Rows supported at one specified image of a vertex. -/
theorem tree_support_bound {P : Form} {H : Host} {o : Bool} {D : ℕ} (hP : P.Tree)
    (hD : ∀ x, (H.nb x).card ≤ D) {x : ℕ} (hx : x ∈ P.verts) (y : ℕ) :
    ((rows P H o).filter (fun f ↦ f x = y)).card ≤ D ^ P.edges.card := by
  simpa [← hP.2.2] using tree_ext_bound (o := o) hP (singleton_subset_iff.mpr hx)
    (singleton_nonempty x) hD (fun _ ↦ y)

/-- Start at any one vertex, then apply the one-point support bound. -/
theorem tree_row_bound {P : Form} {H : Host} {o : Bool} {D : ℕ} (hP : P.Tree)
    (hD : ∀ x, (H.nb x).card ≤ D) : (rows P H o).card ≤ H.verts.card * D ^ P.edges.card := by
  obtain ⟨x, hx⟩ := tree_nonempty hP
  exact fiber_upper _ (fun f : Lab ↦ f x) _ (fun _ hf ↦ ((row_fits hf).2.1 x hx).1)
    (fun y _ ↦ tree_support_bound (o := o) hP hD hx y)

end
end SC
