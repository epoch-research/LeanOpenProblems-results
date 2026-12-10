import Submission.Proof.PolarPacket24
import Submission.Proof.Work.PolarForest32

/-!
# From an actual two-ended cut to a cut of the polar forest

A strict child is still a packet of the original pairs, not a newly admitted
instance. Both native wall tests are made on the very same selected edge set.
Geometry must cover those filters at lower rank; overlaps in the lists do not
require inclusion-exclusion. Neither a dirty bill nor a scale IH is used here.
-/
namespace Polar24.ToForest

open Actual Finset Erdos1083.PolarForest32 Erdos1083.PolarClaims5
open scoped BigOperators
noncomputable section
universe u

variable {a b : ℕ} {F : Family a b} {i : F.ι} {G : Strata F} {s : G.Node i}

section Packet
variable {X : Finset (F.Left i)} {Y : Finset (F.Right i)} {E : Finset (F.Pair i)}
  {he : E ⊆ X ×ˢ Y} {h j : ℕ} {p : F.Left i → Pt h} {q : F.Right i → Pt j}
  {ε η₀ : ℝ} {z : Endpoint.Limits}
  (res : Endpoint.Result (Instance.ofPairs X Y E he) p q a b (F.R i) ε η₀ z)

/-- Transport the actual endpoint sets, edge labels and *common* radius unchanged. -/
def strictLeaf (hX : X ⊆ F.X i) (hY : Y ⊆ F.Y i) (hE : E ⊆ F.flags i) (n : Fin res.ns) :
    StrictLeaf F z.M i where
  r := res.kid
  r_one := res.pos
  half := res.half
  comparable := res.comparable
  Xc := (res.strict n).X
  Yc := (res.strict n).Y
  X_sub := (res.strict n).subX.trans hX
  Y_sub := (res.strict n).subY.trans hY
  X_size := (res.strict n).sizeX
  Y_size := (res.strict n).sizeY
  E := (res.strict n).E
  eligible := (res.strict n).subE.trans hE
  ends := fun e h => mem_product.mpr ((res.strict n).ends e h)

end Packet

/-- A uniformly bounded list of successors of this very node, with no disjointness
or lower bound on their edge counts. `fmt` is an upper bound on the child format. -/
structure WallList (G : Strata F) {i : F.ι} (s : G.Node i) (N fmt : ℕ) where
  n : ℕ
  nodes : Fin n → G.Node i
  n_le : n ≤ N
  lower : ∀ k, G.rank (nodes k) < G.rank s
  format_le : ∀ k, G.fmt (nodes k) ≤ fmt

/-- Counting repeated and overlapping nodes with multiplicity is allowed in `Cut`. -/
def WallList.mass {N fmt : ℕ} (w : WallList G s N fmt) : ℝ :=
  ∑ k, ((G.edges (w.nodes k)).card : ℝ)

def WallList.empty (G : Strata F) {i : F.ι} (s : G.Node i) (fmt : ℕ) : WallList G s 0 fmt :=
  ⟨0, Fin.elim0, le_rfl, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩

@[simp] theorem WallList.mass_empty (G : Strata F) {i : F.ι} (s : G.Node i) (fmt : ℕ) :
    (WallList.empty G s fmt).mass = 0 := by
  exact sum_eq_zero (fun (k : Fin 0) _ => Fin.elim0 k)

def WallList.append {N N' fmt : ℕ} (u : WallList G s N fmt) (v : WallList G s N' fmt) :
    WallList G s (N + N') fmt where
  n := u.n + v.n
  nodes := Fin.append u.nodes v.nodes
  n_le := Nat.add_le_add u.n_le v.n_le
  lower := Fin.addCases (fun k => by simpa using u.lower k) (fun k => by simpa using v.lower k)
  format_le := Fin.addCases (fun k => by simpa using u.format_le k) (fun k => by simpa using v.format_le k)

theorem WallList.mass_append {N N' fmt : ℕ} (u : WallList G s N fmt) (v : WallList G s N' fmt) :
    (u.append v).mass = u.mass + v.mass := by
  unfold WallList.mass
  change (∑ k : Fin (u.n + v.n), ((G.edges (Fin.append u.nodes v.nodes k)).card : ℝ)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The geometry may give just the cardinal cover of the exact polynomial wall. -/
structure WallCover (G : Strata F) {i : F.ι} (s : G.Node i) (mask : Finset (F.Pair i))
    (N fmt : ℕ) extends WallList G s N fmt where
  cover : mask.card ≤ ∑ k, (G.edges (nodes k)).card

/-- Alternatively give an actual successor for every edge in the filter. -/
def WallCover.ofPointwise {mask : Finset (F.Pair i)} {N fmt n : ℕ}
    (nodes : Fin n → G.Node i) (hn : n ≤ N) (lower : ∀ k, G.rank (nodes k) < G.rank s)
    (format_le : ∀ k, G.fmt (nodes k) ≤ fmt) (hit : ∀ e ∈ mask, ∃ k, e ∈ G.edges (nodes k)) :
    WallCover G s mask N fmt where
  n := n
  nodes := nodes
  n_le := hn
  lower := lower
  format_le := format_le
  cover := by
    simpa using card_cover mask ∅ (fun k => G.edges (nodes k)) (fun e h => Or.inr (hit e h))

theorem WallCover.le_mass {mask : Finset (F.Pair i)} {N fmt : ℕ} (w : WallCover G s mask N fmt) :
    (mask.card : ℝ) ≤ w.toWallList.mass := by
  unfold WallList.mass
  exact_mod_cast w.cover

/-- Use this once with `side = Prod.fst` and once with `side = Prod.snd`.
`degree`, `N` and `fmt` are bounds, not values picked in response to `g`. -/
def WallRule (G : Strata F) {i : F.ι} (s : G.Node i) (E : Finset (F.Pair i))
    {V : Type} {d : ℕ} (side : F.Pair i → V) (p : V → Pt d) (degree N fmt : ℕ) : Prop :=
  ∀ g : Poly d, g ≠ 0 → g.totalDegree ≤ degree → Nonempty (WallCover G s (Endpoint.wall E side p g) N fmt)

/-- In particular the blue filter has no first-pass sign test. -/
theorem mem_wall_iff {V L : Type u} {d : ℕ} {E : Finset L} {side : L → V} {p : V → Pt d}
    {g : Poly d} {e : L} : e ∈ Endpoint.wall E side p g ↔ e ∈ E ∧ MvPolynomial.eval (p (side e)) g = 0 :=
  mem_filter

/-- A geometry rule proved on a larger edge set can be used without refactoring the wall. -/
theorem WallRule.restrict {V : Type} {d degree N fmt : ℕ} {side : F.Pair i → V} {p : V → Pt d}
    {E T : Finset (F.Pair i)} (r : WallRule G s E side p degree N fmt) (hT : T ⊆ E) :
    WallRule G s T side p degree N fmt := by
  intro g hg hd
  obtain ⟨w⟩ := r g hg hd
  exact ⟨⟨w.toWallList, (card_le_card (filter_subset_filter _ hT)).trans w.cover⟩⟩

/-- Use bounds shared by several chart formats; e.g. combine formats under `max`. -/
theorem WallRule.weaken {V : Type} {d deg deg' N N' fmt fmt' : ℕ} {side : F.Pair i → V}
    {p : V → Pt d} {E : Finset (F.Pair i)} (r : WallRule G s E side p deg N fmt)
    (hd : deg' ≤ deg) (hn : N ≤ N') (ht : fmt ≤ fmt') : WallRule G s E side p deg' N' fmt' := by
  intro g hg hg'
  obtain ⟨w⟩ := r g hg (hg'.trans hd)
  exact ⟨{ w with n_le := w.n_le.trans hn, format_le := fun k => (w.format_le k).trans ht }⟩

/-- A previously priced set of original stratum edges. The bill has no recursive coefficient. -/
structure Debit (G : Strata F) {i : F.ι} (s : G.Node i) (ε A : ℝ) where
  edges : Finset (F.Pair i)
  sub : edges ⊆ G.edges s
  bill : (edges.card : ℝ) ≤ A * price a b (F.R i) ε

def Debit.empty (G : Strata F) {i : F.ι} (s : G.Node i) (ε : ℝ) : Debit G s ε 0 :=
  ⟨∅, empty_subset _, by simp⟩

/-- Individually priced components produce one debit. The *union* (not a sum with
multiplicities) is the set of edges credited later. Disjointness is unnecessary. -/
def Debit.ofFamily {ε : ℝ} {n : ℕ} (A : Fin n → ℝ) (piece : Fin n → Finset (F.Pair i))
    (sub : ∀ k, piece k ⊆ G.edges s) (bill : ∀ k, ((piece k).card : ℝ) ≤ A k * price a b (F.R i) ε) :
    Debit G s ε (∑ k, A k) := by
  classical
  refine ⟨univ.biUnion piece, biUnion_subset_iff_forall_subset.mpr (fun k _ => sub k), ?_⟩
  calc
    _ ≤ ∑ k, ((piece k).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := univ) (t := piece))
    _ ≤ ∑ k, A k * price a b (F.R i) ε := sum_le_sum (fun k _ => bill k)
    _ = _ := (sum_mul ..).symm

/-- Turn the sum of individual coefficients into a uniform preselected allowance. -/
def Debit.widen {ε A B : ℝ} (D : Debit G s ε A) (h : A ≤ B) : Debit G s ε B :=
  { D with bill := D.bill.trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _)) }

/-- An accounting input to `cutInto` when direct pieces and/or extra wall nodes
cover the complement. A lower bound `θ` on the exceptional contribution improves
the fraction; `θ = 0` suffices to keep `3/4`. Overlapping covers are allowed. -/
theorem retained_of_components {ε A θ : ℝ} {ne fmt : ℕ} (E : Finset (F.Pair i))
    (D : Debit G s ε A) (w : WallList G s ne fmt)
    (hit : ∀ e ∈ G.edges s, e ∈ D.edges ∨ e ∈ E ∨ ∃ k, e ∈ G.edges (w.nodes k))
    (heavy : θ * (G.edges s).card ≤ D.edges.card + w.mass) :
    (3/4 + θ/4) * (G.edges s).card ≤ D.edges.card + (3/4 : ℝ) * E.card + w.mass := by
  classical
  have hc := card_cover (G.edges s) (D.edges ∪ E) (fun k => G.edges (w.nodes k))
    (fun e he => by simpa only [mem_union, or_assoc] using hit e he)
  have hr : ((G.edges s).card : ℝ) ≤ (D.edges.card + E.card : ℝ) + w.mass := by
    unfold WallList.mass
    exact_mod_cast hc.trans (Nat.add_le_add_right (card_union_le ..) _)
  linarith only [hr, heavy]

/-- These limits are independent of the actual list lengths and of the stratum. -/
def limits (z : Endpoint.Limits) (wallMax nextFmt : ℕ) (frac A : ℝ) (hf : 0 < frac) (hA : 0 ≤ A) : Limits where
  M := z.M
  strictMax := z.fan
  wallMax := wallMax
  nextFmt := nextFmt
  Rmin := z.Rmin
  frac := frac
  frac_pos := hf
  A := A
  A_nonneg := hA

/-- The full-mask case has no debit and no loss beyond the endpoint `3/4`. -/
def fullLimits (z : Endpoint.Limits) (nr nb fmt : ℕ) : Limits :=
  limits z (nr + nb) fmt (3/4) 0 (by norm_num) le_rfl

/-- Widen only the uniform comparability bound, never the child radius. -/
def widenLeaf {M M' : ℕ} (l : StrictLeaf F M i) (hM : M ≤ M') : StrictLeaf F M' i :=
  { l with comparable := l.comparable.trans (Nat.mul_le_mul_right l.r hM) }

section Routing
variable {X : Finset (F.Left i)} {Y : Finset (F.Right i)} {E : Finset (F.Pair i)}
  {he : E ⊆ X ×ˢ Y} {h j : ℕ} {p : F.Left i → Pt h} {q : F.Right i → Pt j}
  {ε η₀ : ℝ} {z : Endpoint.Limits}
  (res : Endpoint.Result (Instance.ofPairs X Y E he) p q a b (F.R i) ε η₀ z)
  {nr nb fmt : ℕ} (red : WallRule G s E Prod.fst p z.degree nr fmt)
  (blue : WallRule G s E Prod.snd q z.degree nb fmt)

/-- Feed each *native nonzero* polynomial to its own geometry rule and concatenate. -/
def nativeWalls : WallList G s (nr + nb) fmt :=
  (red res.rx res.rx_ne res.rx_deg).some.toWallList.append
    (blue res.byPoly res.by_ne res.by_deg).some.toWallList

/-- This covers three quarters of **E**, not necessarily of the parent stratum. -/
theorem native_cover : (3/4 : ℝ) * E.card ≤
    (∑ k, ((res.strict k).E.card : ℝ)) + (nativeWalls res red blue).mass := by
  let u := (red res.rx res.rx_ne res.rx_deg).some
  let v := (blue res.byPoly res.by_ne res.by_deg).some
  have h := add_le_add (add_le_add u.le_mass v.le_mass) (le_refl (∑ k, ((res.strict k).E.card : ℝ)))
  rw [nativeWalls, WallList.mass_append, add_comm (∑ k, _)]
  exact res.cover.trans h

include res red blue

/-- Generic assembly into possibly enlarged common limits `Q` (for dispatch across
formats). `extra` can contain independently constructed lower-rank exceptional
components. Credit only the specified fraction of the *parent*, and budget the
strict packing at that same fraction. No sign assumption on `ε`. -/
def cutInto {Q : Limits} {η : ℝ} (hX : X ⊆ F.X i) (hY : Y ⊆ F.Y i) (hE : E ⊆ G.edges s)
    (hM : z.M ≤ Q.M) (hs : z.fan ≤ Q.strictMax) {ne : ℕ} (extra : WallList G s ne fmt)
    (hw : nr + nb + ne ≤ Q.wallMax) (ht : fmt ≤ Q.nextFmt) (D : Debit G s ε Q.A)
    (retained : Q.frac * (G.edges s).card ≤ D.edges.card + (3/4 : ℝ) * E.card + extra.mass)
    (budget : (3/4 : ℝ) * η₀ ≤ Q.frac * η) : Erdos1083.PolarForest32.Cut G ε η Q s := by
  let w := (nativeWalls res red blue).append extra
  refine { ns := res.ns, strict := fun k => widenLeaf (strictLeaf res hX hY (hE.trans (G.eligible s)) k) hM,
           ns_le := res.fan.trans hs, nw := w.n, wall := w.nodes, nw_le := w.n_le.trans hw,
           lower := w.lower, format_le := fun k => (w.format_le k).trans ht,
           direct := D.edges, direct_bill := D.bill, cover := ?_, packing := ?_ }
  · change Q.frac * (G.edges s).card ≤ D.edges.card + (∑ k, ((res.strict k).E.card : ℝ)) + w.mass
    rw [WallList.mass_append]
    linarith only [retained, native_cover res red blue]
  · exact res.pack.trans (mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- A selected original mask with an independently priced debit. The scalar
`retained` can be composed from a selected fraction, a discard, or a complement
identity. The parameter `η₀` of the endpoint result may need to be smaller than `η`. -/
def cutSelected {η frac A : ℝ} (hX : X ⊆ F.X i) (hY : Y ⊆ F.Y i) (hE : E ⊆ G.edges s)
    (hf : 0 < frac) (hA : 0 ≤ A) (D : Debit G s ε A)
    (retained : frac * (G.edges s).card ≤ D.edges.card + (3/4 : ℝ) * E.card)
    (budget : (3/4 : ℝ) * η₀ ≤ frac * η) :
    Erdos1083.PolarForest32.Cut G ε η (limits z (nr + nb) fmt frac A hf hA) s :=
  cutInto res red blue hX hY hE le_rfl le_rfl (WallList.empty G s fmt) le_rfl le_rfl D
    (by simpa [limits] using retained) budget

/-- Keep a fraction `θ` of pairs, not a fraction of distinct endpoint sites. The
forest fraction is `3θ/4`, so requesting the packet at `η₀ = θ*η` suffices. -/
def cutFraction {θ η : ℝ} (hX : X ⊆ F.X i) (hY : Y ⊆ F.Y i) (hE : E ⊆ G.edges s)
    (hθ : 0 < θ) (keep : θ * (G.edges s).card ≤ (E.card : ℝ)) (budget : η₀ ≤ θ * η) :
    Erdos1083.PolarForest32.Cut G ε η (limits z (nr + nb) fmt ((3/4)*θ) 0 (by positivity) le_rfl) s := by
  refine cutSelected res red blue hX hY hE (by positivity) le_rfl (Debit.empty G s ε) ?_ ?_
  · simpa [Debit.empty, mul_assoc] using mul_le_mul_of_nonneg_left keep (by norm_num : (0:ℝ) ≤ 3/4)
  · simpa [mul_assoc] using mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ) ≤ 3/4)

open scoped Classical in
/-- Directly pricing all unselected edges keeps the original `3/4` at no extra
packing cost (`θ = 0`). If the debit contains at least `θ` of the parent,
the fraction improves to `3/4 + θ/4`, still at unchanged contraction. -/
def cutAfterDebit {θ A : ℝ} (hX : X ⊆ F.X i) (hY : Y ⊆ F.Y i) (hE : E ⊆ G.edges s)
    (hA : 0 ≤ A) (D : Debit G s ε A) (rest : G.edges s \ D.edges ⊆ E)
    (hθ : 0 ≤ θ) (heavy : θ * (G.edges s).card ≤ (D.edges.card : ℝ)) (hη : 0 ≤ η₀) :
    Erdos1083.PolarForest32.Cut G ε η₀ (limits z (nr + nb) fmt (3/4 + θ/4) A (by positivity) hA) s := by
  refine cutSelected res red blue hX hY hE (by positivity) hA D ?_ ?_
  · have h : (G.edges s).card ≤ E.card + D.edges.card :=
      (card_sdiff_add_card_eq_card D.sub).symm.le.trans (Nat.add_le_add_right (card_le_card rest) _)
    have hr : ((G.edges s).card : ℝ) ≤ E.card + D.edges.card := by exact_mod_cast h
    linarith only [hr, heavy]
  · exact mul_le_mul_of_nonneg_right (by linarith only [hθ]) hη

end Routing

/-- A cut of the whole stratum. Its two lists cost `nr + nb` wall slots, and
nothing is booked as a direct edge. Both `ns` and `strict` come from `res`. -/
def cutFull {X : Finset (F.Left i)} {Y : Finset (F.Right i)} {he : G.edges s ⊆ X ×ˢ Y}
    {h j : ℕ} {p : F.Left i → Pt h} {q : F.Right i → Pt j} {ε η : ℝ} {z : Endpoint.Limits}
    (res : Endpoint.Result (Instance.ofPairs X Y (G.edges s) he) p q a b (F.R i) ε η z)
    {nr nb fmt : ℕ} (red : WallRule G s (G.edges s) Prod.fst p z.degree nr fmt)
    (blue : WallRule G s (G.edges s) Prod.snd q z.degree nb fmt) (hX : X ⊆ F.X i) (hY : Y ⊆ F.Y i) :
    Erdos1083.PolarForest32.Cut G ε η (fullLimits z nr nb fmt) s :=
  cutSelected res red blue hX hY (Subset.rfl) (by norm_num) le_rfl (Debit.empty G s ε)
    (by simp [Debit.empty]) le_rfl

end
end Polar24.ToForest
