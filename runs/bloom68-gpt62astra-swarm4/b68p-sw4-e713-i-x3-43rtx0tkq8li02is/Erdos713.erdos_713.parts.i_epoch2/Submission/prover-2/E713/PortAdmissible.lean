import Submission.E713.PortF

/-! # Admissibility of the port graph

The two colors distinguish the ends of every `PortArc`, including the arcs along
all six private paths. Relabeling the graph on a `Fin` type preserves its extremal
number at every order, so a universal pure-power assertion specializes to `F`.
-/

namespace E713.Port

open Filter SimpleGraph

private def side : PortV → Fin 2
  | .hub _ | .pin _ .z | .pin _ .c | .pin _ (.i _) => 0
  | .root _ | .pin _ .a | .pin _ .b | .pin _ (.j _) => 1

private theorem side_ne {x y : PortV} (h : PortArc x y) : side x ≠ side y := by
  cases h <;> simp [side]

/-- A proper two-coloring for the ordinary, undirected graph `F`. -/
theorem F_isBipartite : F.IsBipartite := by
  refine ⟨Coloring.mk side ?_⟩
  rintro x y ⟨_, h | h⟩
  · exact side_ne h
  · exact (side_ne h).symm

/-- The six single arcs and the three arcs on each private path of a flag. -/
private inductive EdgeTag
  | rz | za | zb | ha | hb | ac | bi (t : Fin 6) | ij (t : Fin 6) | jc (t : Fin 6)
  deriving DecidableEq, Fintype

private def arcEdge {x y : PortV} (h : PortArc x y) : F.edgeSet := ⟨s(x, y), h.adj⟩

private def flagEdge : Flag × EdgeTag → F.edgeSet
  | (f, .rz) => arcEdge (.rz f)
  | (f, .za) => arcEdge (.za f)
  | (f, .zb) => arcEdge (.zb f)
  | (f, .ha) => arcEdge (.ha f)
  | (f, .hb) => arcEdge (.hb f)
  | (f, .ac) => arcEdge (.ac f)
  | (f, .bi t) => arcEdge (.bi f t)
  | (f, .ij t) => arcEdge (.ij f t)
  | (f, .jc t) => arcEdge (.jc f t)

-- Equality of unordered pairs allows either alignment of the endpoints. Distinct
-- tags cannot coincide in either alignment, and the pin endpoint records its flag.
private theorem flagEdge_injective : Function.Injective flagEdge := by
  rintro ⟨f, u⟩ ⟨g, v⟩ h
  replace h := congrArg Subtype.val h
  cases u <;> cases v <;> simp_all [flagEdge, arcEdge]

private theorem arc_in_range {x y : PortV} (a : PortArc x y) :
    ∃ k, (flagEdge k).val = s(x, y) := by
  cases a with
  | rz f => exact ⟨(f, .rz), rfl⟩
  | za f => exact ⟨(f, .za), rfl⟩
  | zb f => exact ⟨(f, .zb), rfl⟩
  | ha f => exact ⟨(f, .ha), rfl⟩
  | hb f => exact ⟨(f, .hb), rfl⟩
  | ac f => exact ⟨(f, .ac), rfl⟩
  | bi f t => exact ⟨(f, .bi t), rfl⟩
  | ij f t => exact ⟨(f, .ij t), rfl⟩
  | jc f t => exact ⟨(f, .jc t), rfl⟩

private theorem flagEdge_surjective : Function.Surjective flagEdge := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change F.Adj x y at he
    obtain h | h := he.2
    · obtain ⟨t, ht⟩ := arc_in_range h
      exact ⟨t, Subtype.ext ht⟩
    · obtain ⟨t, ht⟩ := arc_in_range h
      exact ⟨t, Subtype.ext (ht.trans Sym2.eq_swap)⟩

/-- There are 22 flags with 24 edges apiece. -/
theorem F_card_edgeFinset [Fintype F.edgeSet] : F.edgeFinset.card = 528 := by
  rw [edgeFinset_card, ← Fintype.card_of_bijective ⟨flagEdge_injective, flagEdge_surjective⟩,
    Fintype.card_prod, show Fintype.card Flag = 22 by decide,
    show Fintype.card EdgeTag = 24 by decide]

open scoped Classical in
theorem F_two_le_card_edgeFinset : 2 ≤ F.edgeFinset.card := by
  rw [F_card_edgeFinset]
  decide

set_option maxRecDepth 2048 in
/-- Eight hubs, seven roots, and sixteen private vertices per flag. -/
theorem F_card_vertices : Fintype.card PortV = 367 := by decide

open scoped Classical in
/-- Relabeling `F` on `Fin q` preserves admissibility and all extremal numbers.
Use `rfl` for the canonical cardinal, or `F_card_vertices` for `q = 367`. -/
theorem F_overFin_data {q : ℕ} (hq : Fintype.card PortV = q) :
    (F.overFin hq).IsBipartite ∧ 2 ≤ (F.overFin hq).edgeFinset.card ∧
      ∀ n, extremalNumber n (F.overFin hq) = extremalNumber n F := by
  let e := F.overFinIso hq
  exact ⟨(colorable_congr e).mp F_isBipartite,
    F_two_le_card_edgeFinset.trans_eq e.card_edgeFinset_eq,
    fun _ => (extremalNumber_congr_right e).symm⟩

open scoped Classical in
/-- Specialize a *hypothetical* universal power law to the structured graph `F`.
The universal statement is an explicit parameter, not a theorem used as input. -/
theorem F_power_of_universal
    (hall : ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n F : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α) := by
  obtain ⟨hbip, htwo, hnum⟩ := F_overFin_data F_card_vertices
  simpa only [hnum] using hall 367 (F.overFin F_card_vertices) hbip htwo

end E713.Port
