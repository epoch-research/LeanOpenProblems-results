import Submission.PortSketchAPI
import Submission.WingPass
import Submission.PairPass
import Submission.MixedStubs
import Submission.MixedAssembly

/-! The mixed compression pass. Batch edges locally, retain only the actual-actual
cell and the single stubs at the wings, and add the budgets over disjoint cells. -/
namespace E184
namespace Mixed

private abbrev cellPrice (τ L : ℕ) (src : Cell → Edges) (i : Cell) :=
  8*i.coreMass + 8*(τ+1) + 2*((src i).card/L)

private theorem cut_again (E : Edges) (a b : Nodes) : cut E a b = cut (cut E a b) a b := by
  ext e; simp only [mem_cut]; tauto

variable {v T : Nodes} {cs : List Nodes} {E : Edges} {τ L : ℕ}
local notation "D" => actual v T cs
local notation "src" => source D T E

private theorem cell_graph (H : Layout v T cs E) (i : Cell) : IsGraph v (src i) :=
  fun {_ _} he => H.graph (source_sub _ _ _ _ he)

private theorem cell_degree (deg : ∀ z ∈ carriers cs \ T, (nbrs v E z).card ≤ τ)
    (i : Cell) {z : ℕ} (hz : z ∈ carriers cs \ T) : (nbrs v (src i) z).card ≤ τ :=
  (Finset.card_le_card (nbrs_mono (Finset.Subset.refl _) (source_sub _ _ _ i))).trans (deg z hz)

private theorem wing_cert (H : Layout v T cs E) (hL : 1 ≤ L)
    (deg : ∀ z ∈ carriers cs \ T, (nbrs v E z).card ≤ τ) (c : Nodes) (hc : c ∈ cs) :
    ∃ odd ⊆ src (.wing c), (∀ y ∈ D \ c, (nbrs (c \ T) odd y).card ≤ 1) ∧
      Nonempty (Blueprint (src (.wing c) \ odd) (PlainHoles cs) (cellPrice τ L src (.wing c))
        (src (.wing c)).card τ (4*L) (2*L)) := by
  obtain ⟨odd, ho, one, ⟨B⟩⟩ := wingPass v c (c \ T) (D \ c) (src (.wing c)) τ L
    (cell_graph H _) Finset.sdiff_subset (H.cores c hc).1 (Finset.sdiff_subset.trans H.actual_sub)
    Finset.disjoint_sdiff (cut_again ..) hL (fun _ hz => cell_degree deg _ (light_mem hc hz))
  refine ⟨odd, ho, one, widen B ?_ ?_ (by omega) (by omega)⟩
  · rintro j ⟨hj, ha⟩
    exact ⟨hj.symm ▸ hc, ha.trans hj.symm⟩
  · dsimp only [cellPrice, Cell.coreMass]; omega

private theorem pair_cert (H : Layout v T cs E) (hL : 1 ≤ L)
    (deg : ∀ z ∈ carriers cs \ T, (nbrs v E z).card ≤ τ) {c d : Nodes} (hi : Cell.pair c d ∈ cells cs) :
    Nonempty (Blueprint (src (.pair c d)) (PlainHoles cs) (cellPrice τ L src (.pair c d))
      (src (.pair c d)).card τ (4*L) (2*L)) := by
  obtain ⟨hc, hd, hcd⟩ := pair_mem.mp hi
  have ne : c ≠ d := fun h => (ne_of_lt hcd) (congrArg Encodable.encode h)
  obtain ⟨B⟩ := pairPass v c d (c \ T) (d \ T) (src (.pair c d)) τ L (cell_graph H _)
    Finset.sdiff_subset Finset.sdiff_subset (H.cores c hc).1 (H.cores d hd).1
    (H.sep.set_pairwise hc hd ne) (cut_again ..) hL (fun z hz => cell_degree deg _
      ((Finset.mem_union.mp hz).elim (fun h => light_mem hc h) (fun h => light_mem hd h)))
  apply widen B _ _ le_rfl le_rfl
  · rintro j ⟨hj, ha⟩
    exact ⟨hj.elim (fun h => h.symm ▸ hc) (fun h => h.symm ▸ hd), ha⟩
  · simp [cellPrice, Cell.coreMass]

end Mixed

/-- Wings, cross-core pairs, and the actual remainder partition the active edges.
Only the wing leftovers join that remainder and the original outside graph as stubs. -/
theorem mixedPass : MixedPass := by
  classical
  intro v T cs active rest τ L
  dsimp only
  intro hg hr hd cores heavy deg ni hL
  let H : Mixed.Layout v T cs active := ⟨hg, hd, cores, heavy, ni⟩
  let D := Mixed.actual v T cs
  let src := Mixed.source D T active
  choose! odd sub one wings using Mixed.wing_cert H hL deg
  have each (i : Mixed.Cell) (hi : i ∈ Mixed.cells cs) :
      Nonempty (Blueprint (src i \ Mixed.leftover odd i) (PlainHoles cs) (Mixed.cellPrice τ L src i)
        (src i).card τ (4*L) (2*L)) := by
    cases i with
    | wing c => exact wings c (Mixed.wing_mem.mp hi)
    | pair c d => simpa only [Mixed.leftover, Finset.sdiff_empty] using Mixed.pair_cert H hL deg hi
  have mass : ((Mixed.cells cs).map (fun i => (src i).card)).sum ≤ active.card := by
    have total := H.tiles.sum_card
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at total
    exact total ▸ Nat.le_add_left ..
  have bounds := Mixed.stub_bounds (rest := rest) sub
  refine ⟨Mixed.stubs D cs active rest odd, bounds.1, bounds.2, Mixed.no_stub_light_light hr sub,
    fun c hc y _ => Mixed.stub_singles hd hr sub one c hc y, ?_⟩
  exact Mixed.assemble (H.kept_tiles hr sub) each
    (Mixed.price_bound τ L (Mixed.sum_coreMass hd) (Mixed.length_cells cs) mass) mass
    (Nat.mul_le_mul_right τ (Mixed.length_cells cs))

end E184
