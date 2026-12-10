import Submission.E184.Frame
import Submission.E184.GatewayBank

/-! # Local edge accounting for a dense retirement -/

namespace Erdos184.EG

variable {V : Type*} [DecidableEq V]

/-- The deferred column of a row, with an irrelevant default on empty rows. -/
noncomputable def deferGate (f g : V → Finset V) (r : V) : V :=
  if h : (f r \ g r).Nonempty then h.choose else r

def deferRows (R : Finset V) (f g : V → Finset V) := R.filter fun r ↦ (f r \ g r).Nonempty

theorem deferGate_mem {f g : V → Finset V} {R : Finset V} {r : V} (h : r ∈ deferRows R f g) :
    deferGate f g r ∈ f r \ g r := by
  have hn := (Finset.mem_filter.mp h).2
  simpa [deferGate, hn] using hn.choose_spec

theorem deferGate_covers {f g : V → Finset V} {R : Finset V} {r c : V}
    (hr : r ∈ R) (hc : c ∈ f r \ g r) (hle : (f r \ g r).card ≤ 1) :
    r ∈ deferRows R f g ∧ deferGate f g r = c := by
  have h : r ∈ deferRows R f g := Finset.mem_filter.mpr ⟨hr, c, hc⟩
  exact ⟨h, Finset.card_le_one_iff.mp hle (deferGate_mem h) hc⟩

theorem card_deferGate_le (f g : V → Finset V) (R : Finset V) (v : V) :
    ((deferRows R f g).filter fun r ↦ deferGate f g r = v).card ≤ (R.filter fun r ↦ v ∈ f r).card := by
  apply Finset.card_le_card
  intro r hr
  obtain ⟨h, he⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, he ▸ (Finset.mem_sdiff.mp (deferGate_mem h)).1⟩

/-- The undirected spokes of all the indicated rows (paired incidences in a dense stage). -/
def rowEdges (R : Finset V) (g : V → Finset V) : ESet V := R.biUnion fun r ↦ (g r).image (fun c ↦ s(c,r))

theorem mem_rowEdges {R : Finset V} {g : V → Finset V} {e : Sym2 V} :
    e ∈ rowEdges R g ↔ ∃ r ∈ R, ∃ c ∈ g r, s(c,r) = e := by simp [rowEdges]

theorem mem_bank_spokes (b : Bank V) {e : Sym2 V} :
    e ∈ b.spokes ↔ ∃ r ∈ b.rows, s(b.gate r,r) = e := Finset.mem_image

theorem relayPool_hits {G : SimpleGraph V} [DecidableRel G.Adj] {X T : Finset V} {e : Sym2 V}
    (he : e ∈ relayPool G X T) : Hits e T := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  exact ⟨p.2, Sym2.mem_mk_right .., (G.mem_interedges_iff.mp hp).2.1⟩

/-- Assemble a dense output without graph-specific counting. `C` is the clean
part of the zone, `R` the late vertices, `Z` the global-cleanup vertices. A row
`r` is partitioned into its paid columns `g r` and at most one deferred gate. -/
theorem makeDenseOut {E : ESet V} {U C R Z : Finset V} (b : Bank V) {pool used : ESet V}
    {floor K H : ℕ} {f g : V → Finset V}
    (hE : On E U) (hfloor : floor ≤ b.zone.card) (hX : b.zone ⊆ U) (hR : R ⊆ U) (hZ : Z ⊆ U)
    (hXR : Disjoint b.zone R) (hZR : Disjoint Z R) (hCX : C ⊆ b.zone) (hpart : U \ Z = C ∪ R)
    (hcleanup : Z.card ≤ H * (U.card - R.card - Z.card))
    (hrows : b.rows ⊆ R) (hgate : ∀ r ∈ b.rows, b.gate r ∈ f r \ g r)
    (hcover : ∀ r ∈ R, ∀ c ∈ f r \ g r, r ∈ b.rows ∧ b.gate r = c)
    (hf : ∀ r ∈ R, ∀ c, c ∈ f r ↔ c ∈ C ∧ s(c,r) ∈ E) (hg : ∀ r ∈ R, g r ⊆ f r)
    (hres : b.reserve = pool \ used) (hused : used ⊆ pool) (hpool : pool ⊆ E) (hon : On pool b.zone)
    (hhit : ∀ e ∈ pool, ∃ v ∈ e, v ∉ C)
    (hcost : Cost ((within E C ∪ rowEdges R g) ∪ used) (K * b.zone.card)) :
    Nonempty (DenseOut E U b.level floor K H) := by
  have hrowE : rowEdges R g ⊆ E := by
    intro e he; obtain ⟨r, hr, c, hc, rfl⟩ := mem_rowEdges.mp he
    exact ((hf r hr c).mp (hg r hr hc)).2
  have hspE : b.spokes ⊆ E := by
    intro e he; obtain ⟨r, hr, rfl⟩ := (mem_bank_spokes b).mp he
    exact ((hf r (hrows hr) _).mp (Finset.mem_sdiff.mp (hgate r hr)).1).2
  have cross (r c) (hr : r ∈ R) (hc : c ∈ C) (he : s(c,r) ∈ E) :
      s(c,r) ∈ rowEdges R g ∨ s(c,r) ∈ b.spokes := by
    by_cases h : c ∈ g r
    · exact Or.inl (mem_rowEdges.mpr ⟨r, hr, c, h, rfl⟩)
    obtain ⟨hbr, hg⟩ := hcover r hr c (Finset.mem_sdiff.mpr ⟨(hf r hr c).mpr ⟨hc, he⟩, h⟩)
    exact Or.inr ((mem_bank_spokes b).mpr ⟨r, hbr, by rw [hg]⟩)
  have dp : Disjoint (rowEdges R g) b.spokes := by
    apply Finset.disjoint_left.mpr
    intro e he hsp
    obtain ⟨r, hr, c, hc, rfl⟩ := mem_rowEdges.mp he
    obtain ⟨t, ht, ht'⟩ := (mem_bank_spokes b).mp hsp
    rcases Sym2.eq_iff.mp ht' with ⟨h1, rfl⟩ | ⟨_, h2⟩
    · exact (Finset.mem_sdiff.mp (hgate t ht)).2 (h1.symm ▸ hc)
    · exact Finset.disjoint_left.mp hXR (hCX ((hf r hr c).mp (hg r hr hc)).1) (h2 ▸ hrows ht)
  have pre : within E C ∪ rowEdges R g ⊆ E := Finset.union_subset (fun _ h ↦ (mem_within.mp h).1) hrowE
  refine ⟨{ b := b, R := R, Z := Z, paid := (within E C ∪ rowEdges R g) ∪ used, level_eq := rfl,
            floor_le := hfloor, x_sub := hX, r_sub := hR, z_sub := hZ, sep_xr := hXR, sep_zr := hZR,
            cleanup := hcleanup, rows_sub := hrows, reserve_on := ?_, available := ?_,
            paid_sub := Finset.union_subset pre (hused.trans hpool), cost := hcost,
            no_reserved := ?_, no_child := ?_, cover := ?_ }⟩
  · rw [hres]; exact fun e he ↦ hon e (Finset.mem_sdiff.mp he).1
  · rw [hres]; exact Finset.union_subset hspE (Finset.sdiff_subset.trans hpool)
  · rw [hres]
    apply Finset.disjoint_left.mpr
    intro e hpaid hfree
    rcases Finset.mem_union.mp hpaid with hb | hu
    · rcases Finset.mem_union.mp hb with hi | hp
      · have hall := (mem_within.mp hi).2
        rcases Finset.mem_union.mp hfree with he | he
        · obtain ⟨r, hr, rfl⟩ := (mem_bank_spokes b).mp he
          exact Finset.disjoint_left.mp hXR (hCX (hall _ (Sym2.mem_mk_right ..))) (hrows hr)
        · obtain ⟨v, hv, hn⟩ := hhit e (Finset.mem_sdiff.mp he).1; exact hn (hall v hv)
      · rcases Finset.mem_union.mp hfree with he | he
        · exact Finset.disjoint_left.mp dp hp he
        · obtain ⟨r, hr, c, _, rfl⟩ := mem_rowEdges.mp hp
          exact Finset.disjoint_left.mp hXR ((hon _ (Finset.mem_sdiff.mp he).1).2 r (Sym2.mem_mk_right ..)) hr
    · rcases Finset.mem_union.mp hfree with he | he
      · obtain ⟨r, hr, rfl⟩ := (mem_bank_spokes b).mp he
        exact Finset.disjoint_left.mp hXR ((hon _ (hused hu)).2 r (Sym2.mem_mk_right ..)) (hrows hr)
      · exact (Finset.mem_sdiff.mp he).2 hu
  · apply Finset.disjoint_left.mpr
    intro e hpaid hchild
    have hall := (mem_within.mp hchild).2
    rcases Finset.mem_union.mp hpaid with hb | hu
    · rcases Finset.mem_union.mp hb with hi | hp
      · exact Finset.disjoint_left.mp hXR (hCX ((mem_within.mp hi).2 _ (Sym2.out_fst_mem e))) (hall _ (Sym2.out_fst_mem e))
      · obtain ⟨r, hr, c, hc, rfl⟩ := mem_rowEdges.mp hp
        exact Finset.disjoint_left.mp hXR (hCX ((hf r hr c).mp (hg r hr hc)).1) (hall _ (Sym2.mem_mk_left ..))
    · exact Finset.disjoint_left.mp hXR ((hon e (hused hu)).2 _ (Sym2.out_fst_mem e)) (hall _ (Sym2.out_fst_mem e))
  · intro e he hpaid hns hnc
    by_contra hhitZ
    have hs (v : V) (hv : v ∈ e) : v ∈ C ∨ v ∈ R := by
      apply Finset.mem_union.mp; rw [← hpart]; apply Finset.mem_sdiff.mpr
      exact ⟨(hE e he).2 v hv, fun hz ↦ hhitZ ⟨v,hv,hz⟩⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hcross (h : s(u,v) ∈ rowEdges R g ∨ s(u,v) ∈ b.spokes) : False :=
        h.elim (fun hr ↦ hpaid (Finset.mem_union_left _ (Finset.mem_union_right _ hr))) hns
      rcases hs u (Sym2.mem_mk_left ..) with huc | hur <;> rcases hs v (Sym2.mem_mk_right ..) with hvc | hvr
      · exact hpaid (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_within.mpr ⟨he, Sym2.ball.mpr ⟨huc,hvc⟩⟩)))
      · exact hcross (cross v u hvr huc he)
      · exact hcross (Sym2.eq_swap ▸ cross u v hur hvc (Sym2.eq_swap ▸ he))
      · exact hnc (mem_within.mpr ⟨he, Sym2.ball.mpr ⟨hur,hvr⟩⟩)

end Erdos184.EG
