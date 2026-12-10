import Submission.DenseAccountingBounds
import Submission.BipCost

/-!
# Final accounting for the dense step

The three frame ledgers are added *before* routing. Their nominal end loads add
to `4*D+6`. The additional edges supplied by routing meet the reserve, so they
cannot duplicate clean fixed edges. Equality of the total edge **multiset** is
`Region.dense_partition`; only its unpaid summand uses the small-cover estimate.
Neither the construction of the quotient nor the implementation of routing is needed here.
-/

namespace EG184
namespace Region
noncomputable section
variable (g : Region)

/-- Failing to be off the bad set, for an edge already inside `W`, means that
some actual endpoint is bad. -/
theorem bad_covers {e : Edge} (he : e ∈ g.inner \ g.offBad) : ∃ v ∈ g.bad, v ∈ e := by
  classical
  obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hF, hW⟩ := Finset.mem_filter.mp hi
  by_contra! h
  exact hn (Finset.mem_filter.mpr ⟨hF, fun v hv =>
    Finset.mem_sdiff.mpr ⟨hW v hv, fun hb => h v hb hv⟩⟩)

/-- Pay for the actual subgraph, not a supergraph from which paid edges
would have to be deleted. Both the vertex term and the cover term cost `2*s`. -/
theorem cost_bad_edges {H : Finset Edge} (hH : H ⊆ g.inner \ g.offBad) : Cost H.val (4*g.s) := by
  classical
  have valid : Valid g.W H := by
    intro e he
    obtain ⟨hF,hW⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp (hH he)).1
    exact ⟨(g.valid e hF).1,hW⟩
  apply (cost_vertex_cover valid g.bad_subset (fun _ he => g.bad_covers (hH he))).mono
  calc
    _ = 2*g.s + 2*((1+g.s.log2)*g.bad.card) := by
      change 2*g.s + 2*g.bad.card*(1+g.s.log2) = _
      ring
    _ ≤ 2*g.s + 2*g.s := Nat.add_le_add_left (Nat.mul_le_mul_left _ g.bad_card_log) _
    _ = _ := by ring

/-- Unpaid edges after taking the clean edges, selected links and routed edges. -/
abbrev remaining (links routes : Finset Edge) : Finset Edge :=
  g.inner \ (g.offBad ∪ (links ∪ routes))

theorem remaining_subset (links routes : Finset Edge) : g.remaining links routes ⊆ g.inner \ g.offBad :=
  Finset.sdiff_subset_sdiff_right _ Finset.subset_union_left

theorem remaining_cost (links routes : Finset Edge) : Cost (g.remaining links routes).val (4*g.s) :=
  g.cost_bad_edges (g.remaining_subset links routes)

private theorem add_val_union {S T : Finset Edge} (hd : Disjoint S T) : S.val + T.val = (S ∪ T).val :=
  congrArg Finset.val (Finset.disjUnion_eq_union S T hd)

private theorem sdiff_val_add {S T : Finset Edge} (h : T ⊆ S) : (S \ T).val + T.val = S.val :=
  Multiset.sub_add_cancel (Finset.val_le_iff.mpr h)

/-- The parent edge multiset has exactly the grouping produced by adding the
three frames, routing, then appending the small-cover payment. -/
theorem dense_partition {links routes : Finset Edge} (hl : links ⊆ inside g.F g.R)
    (hr : routes ⊆ inside g.F g.W) (hit : ∀ e ∈ routes, ∃ v ∈ g.R, v ∈ e)
    (hd : Disjoint routes links) :
    g.outer.val + g.thinClean.val + (g.backbone.val + links.val) + routes.val +
      (g.remaining links routes).val = g.F.val := by
  classical
  have inside_mono {A B : Finset ℕ} (h : A ⊆ B) : inside g.F A ⊆ inside g.F B := by
    intro e he
    obtain ⟨hF,hA⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hF, fun v hv => h (hA v hv)⟩
  have sub : g.offBad ∪ (links ∪ routes) ⊆ g.inner := Finset.union_subset
    (inside_mono Finset.sdiff_subset) (Finset.union_subset (hl.trans (inside_mono g.res.sub)) hr)
  have reserve {e : Edge} (he : e ∈ links ∪ routes) : ∃ v ∈ g.R, v ∈ e := by
    rcases Finset.mem_union.mp he with he | he
    · have hv := Sym2.out_fst_mem e
      exact ⟨_, (Finset.mem_filter.mp (hl he)).2 _ hv, hv⟩
    · exact hit e he
  have separate : Disjoint g.offBad (links ∪ routes) := by
    apply Finset.disjoint_left.mpr
    intro e he h
    obtain ⟨v,hv,hve⟩ := reserve h
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp he).2 v hve)).2 (g.reserve_subset_bad hv)
  have clean : g.backbone.val + g.thinClean.val = g.offBad.val := sdiff_val_add Finset.inter_subset_left
  calc
    _ = g.outer.val + ((g.remaining links routes).val +
          ((g.backbone.val + g.thinClean.val) + (links.val + routes.val))) := by ac_rfl
    _ = g.outer.val + g.inner.val := by
      rw [clean, add_val_union hd.symm, add_val_union separate, sdiff_val_add sub]
    _ = _ := sdiff_val_add (Finset.filter_subset ..)

end
end Region

/-- Glue three independently obtained ledgers into one dense-step payment.
The link degree bound is part of the link contract: it can be used to supply
`assemble`, but accounting does not charge for it again. The exterior price
already includes the child price `k`; no quotient-size assertion is needed. -/
theorem dense_account (g : Region) {k A B C : ℕ} {links : Finset Edge}
    (ext : Framing g.outer.val) (thin : Framing g.thinClean.val)
    (back : Framing (g.backbone.val + links.val))
    (ext_price : ext.price ≤ k + A*g.s) (ext_ok : ext.OK g (2*g.D))
    (thin_price : thin.price ≤ B*g.s) (thin_ok : thin.OK g g.D)
    (back_price : back.price ≤ C*g.s) (back_ok : back.OK g (g.D+6))
    (hlinks : links ⊆ inside g.F g.R) (_hdegree : ∀ v ∈ g.W, (N links g.W v).card ≤ g.D)
    (assemble : ∀ {E : Multiset Edge} (P : Framing E), P.OK g (4*g.D+6) →
      ∃ routes : Finset Edge, routes ⊆ inside g.F g.W ∧ (∀ e ∈ routes, ∃ v ∈ g.R, v ∈ e) ∧
        Disjoint routes links ∧ Cost (E + routes.val) P.price) :
    Cost g.F.val (k + (A+B+C+4)*g.s) := by
  let P := (ext.add thin).add back
  have ok : P.OK g (4*g.D+6) := by
    rw [show 4*g.D+6 = (2*g.D+g.D)+(g.D+6) by omega]
    exact (ext_ok.add thin_ok).add back_ok
  obtain ⟨routes, sub, hit, disj, paid⟩ := assemble P ok
  have total := paid.add (g.remaining_cost links routes)
  rw [g.dense_partition hlinks sub hit disj] at total
  apply total.mono
  calc
    _ = ext.price + thin.price + back.price + 4*g.s := by simp only [P, Framing.price_add]
    _ ≤ k + A*g.s + B*g.s + C*g.s + 4*g.s :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ext_price thin_price) back_price) _
    _ = _ := by ring

end EG184
