import Submission.E571.Model
import Submission.E571.Count

/-! Coordinates and counting lemmas for labelled maps of the path graph. -/
noncomputable section
open SimpleGraph Filter Function
open scoped Classical Topology BigOperators

namespace Erdos571.Upper.PathTools

variable {V : Type*} {G : SimpleGraph V} {q r : ℕ}

theorem isTree (q : ℕ) : (Path q).IsTree := by
  have hc := pathGraph_connected q
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let e (i : Fin q) : (Path q).edgeSet := ⟨s(i.castSucc, i.succ), pathGraph_adj.mpr (Or.inl rfl)⟩
  have he : Surjective e := by
    rintro ⟨t, ht⟩
    induction t using Sym2.inductionOn with
    | _ a b =>
      rcases pathGraph_adj.mp ht with h | h
      · change a.val + 1 = b.val at h
        let i : Fin q := ⟨a.val, by have := b.isLt; omega⟩
        exact ⟨i, Subtype.ext (congrArg₂ Sym2.mk (Fin.ext rfl : i.castSucc = a) (Fin.ext h : i.succ = b))⟩
      · change b.val + 1 = a.val at h
        let i : Fin q := ⟨b.val, by have := a.isLt; omega⟩
        refine ⟨i, Subtype.ext ?_⟩
        change s(i.castSucc, i.succ) = s(a,b)
        exact (congrArg₂ Sym2.mk (Fin.ext rfl : i.castSucc = b) (Fin.ext h : i.succ = a)).trans Sym2.eq_swap
  simpa only [Nat.card_fin] using Nat.add_le_add_right (Nat.card_le_card_of_surjective e he) 1

/-- The interval of `r` edges starting at `a` in a `q`-path. -/
def interval (a r q : ℕ) (h : a + r ≤ q) : (Path r).Copy (Path q) where
  toHom := { toFun := fun x => ⟨a + x.val, by omega⟩
             map_rel' := fun hx => pathGraph_adj.mpr (by rcases pathGraph_adj.mp hx with h | h <;> dsimp <;> omega) }
  injective' := fun x y he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

@[simp] theorem interval_val (a r q h) (x : Fin (r+1)) : (interval a r q h x).val = a + x.val := rfl

/-- An interior cut; use nonmodular coordinates for its two intervals. -/
abbrev Cut (q : ℕ) := {x : Fin (q+1) // x ≠ 0 ∧ x ≠ Fin.last q}
namespace Cut
variable (c : Cut q)
abbrev left := c.val.val
abbrev right := q - c.left
lemma left_pos : 0 < c.left := Nat.pos_of_ne_zero (fun h => c.prop.1 (Fin.ext h))
lemma left_lt : c.left < q := lt_of_le_of_ne (Nat.le_of_lt_succ c.val.isLt) (fun h => c.prop.2 (Fin.ext h))
lemma right_pos : 0 < c.right := Nat.sub_pos_of_lt c.left_lt
lemma right_lt : c.right < q := by have := c.left_pos; have := c.left_lt; dsimp only [right]; omega

def pre := interval 0 c.left q (by simpa using c.left_lt.le)
def post := interval c.left c.right q (Nat.add_sub_of_le c.left_lt.le).le
@[simp] lemma pre_zero : c.pre 0 = 0 := Fin.ext (by simp [pre])
@[simp] lemma pre_last : c.pre (Fin.last c.left) = c.val := Fin.ext (by simp [pre])
@[simp] lemma post_zero : c.post 0 = c.val := Fin.ext (by simp [post])
@[simp] lemma post_last : c.post (Fin.last c.right) = Fin.last q := Fin.ext (by simp [post, right, Nat.add_sub_of_le c.left_lt.le])

theorem ext_intervals {f g : Path q →g G} (hl : f.comp c.pre.toHom = g.comp c.pre.toHom)
    (hr : f.comp c.post.toHom = g.comp c.post.toHom) : f = g := by
  ext x
  by_cases hx : x.val ≤ c.left
  · let y : Fin (c.left+1) := ⟨x.val, by omega⟩
    have hy : c.pre y = x := Fin.ext (Nat.zero_add _)
    simpa only [RelHom.comp_apply, Copy.toHom_apply, hy] using DFunLike.congr_fun hl y
  · let y : Fin (c.right+1) := ⟨x.val - c.left, by have := x.isLt; dsimp only [right]; omega⟩
    have hy : c.post y = x := Fin.ext (Nat.add_sub_of_le (by omega))
    simpa only [RelHom.comp_apply, Copy.toHom_apply, hy] using DFunLike.congr_fun hr y
end Cut

/-- Sum fibers to bound a cardinality by the maximum fiber size. -/
theorem card_le_fibers {X Y : Type*} [Finite X] [Finite Y] (f : X → Y) {B : ℕ}
    (h : ∀ y, Nat.card {x // f x = y} ≤ B) : Nat.card X ≤ Nat.card Y * B := by
  let := Fintype.ofFinite Y
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun y _ => h y)

/-- The walk is determined by its first `r` edges and its last vertex. -/
def dropLast (r : ℕ) := interval 0 r (r+1) (by omega)
/-- The walk is determined by its first vertex and the last `r` edges. -/
def dropFirst (r : ℕ) := interval 1 r (r+1) (by omega)
@[simp] lemma dropLast_apply (x : Fin (r+1)) : dropLast r x = x.castSucc := Fin.ext (Nat.zero_add _)
@[simp] lemma dropFirst_apply (x : Fin (r+1)) : dropFirst r x = x.succ := Fin.ext (Nat.add_comm _ _)

theorem ext_dropLast {f g : Path (r+1) →g G} (he : f.comp (dropLast r).toHom = g.comp (dropLast r).toHom)
    (hv : f (Fin.last (r+1)) = g (Fin.last (r+1))) : f = g := by
  ext x
  induction x using Fin.lastCases with
  | last => exact hv
  | cast i => simpa using DFunLike.congr_fun he i

theorem ext_dropFirst {f g : Path (r+1) →g G} (he : f.comp (dropFirst r).toHom = g.comp (dropFirst r).toHom)
    (hv : f 0 = g 0) : f = g := by
  ext x
  induction x using Fin.cases with
  | zero => exact hv
  | succ i => simpa using DFunLike.congr_fun he i

lemma adj_first (f : Path (r+1) →g G) : G.Adj (f 0) (f ((0 : Fin (r+1)).succ)) :=
  f.map_adj (pathGraph_adj.mpr (Or.inl rfl))
lemma adj_last (f : Path (r+1) →g G) : G.Adj (f (Fin.last r).castSucc) (f (Fin.last (r+1))) :=
  f.map_adj (pathGraph_adj.mpr (Or.inl rfl))

variable {β : ℝ} (H : HostSeq β)

theorem card_ends (i r : ℕ) (v : H.V i) :
    Nat.card {f : Path r →g H.G i // f (Fin.last r) = v} ≤ (H.K * H.d i)^r := by
  have hb (x : H.V i) : H.d i ≤ Nat.card ((H.G i).neighborSet x) ∧
      Nat.card ((H.G i).neighborSet x) ≤ H.K * H.d i := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]; exact ⟨H.degLo i x, H.degHi i x⟩
  simpa using (TreeCount.rooted_bounds (isTree r) (Fin.last r) v hb).2

/-- Light tests on an interval, with the error specified on the *full* scaffold. -/
theorem lift_light (hl : H.Light r) (c : (Path r).Copy (Path q)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (B : ℕ) (g : ∀ i, (Fin (r+1) → H.V i) → Prop),
      (∀ᶠ i in atTop, H.mass (Path q) (fun i f => ¬g i (f ∘ c)) i < δ) ∧
      ∀ i u v, Nat.card {f : Path r →g H.G i // g i f ∧ f 0 = u ∧ f (Fin.last r) = v} ≤ B := by
  let C := (H.K : ℝ) ^ (Nat.card (Fin (q+1)) - Nat.card (Fin (r+1)))
  have hC : 0 ≤ C := pow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨B,g,hg,_,hB⟩ := hl (δ / (C+1)) (by positivity)
  refine ⟨B,g,?_,hB⟩
  filter_upwards [hg] with i hi
  have hb := (H.mass_lift_bounds (isTree r) (isTree q) c (fun i f => ¬g i f) i).2
  have hh := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp hi
  have hn := H.mass_nonneg (Path r) (fun i f => ¬g i f) i
  change _ ≤ C * _ at hb
  linarith

end Erdos571.Upper.PathTools
