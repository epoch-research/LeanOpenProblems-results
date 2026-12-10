import Submission.Claims
import Submission.PackOps
import Submission.PathOn
import Submission.Local.Bounds

/-! Assemble the three packing claims at a fixed scale. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset

namespace EG.Local
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ}
    {T : Classes G A m}

private lemma outside_zone (G : SimpleGraph V) (D S W : Finset V) :
    Disjoint (OutE G D S) (Zone G S W) := by
  classical
  exact disjoint_left.mpr fun _ he hz ↦ (mem_filter.mp he).2.2 (mem_filter.mp hz).2.1

open Classical in
/-- Neither an outside edge nor a zone edge can be a port's palette edge. -/
private lemma palette_free (J : Layout T) {x y : V} (hx : x ∈ T.D \ J.S)
    (hy : y ∈ T.wit (T.col x)) : s(x,y) ∉ OutE G T.D J.S ∪ Zone G J.S T.W := by
  have hi := T.lt_col x (mem_sdiff.mp hx).1
  have hyS := J.incl_bin _ hi y (T.wit_bin _ hi y hy)
  have hyW : y ∈ T.W := mem_biUnion.mpr ⟨_, mem_range.mpr hi, hy⟩
  intro he
  rcases mem_union.mp he with he | he
  · exact (mem_filter.mp he).2.2 ⟨y, hyS, Sym2.mem_mk_right ..⟩
  · exact (mem_sdiff.mp hx).2 ((mem_filter.mp he).2.2 ⟨y, hyW, Sym2.mem_mk_right ..⟩ x
      (Sym2.mem_mk_left ..))

open Classical in
/-- The capped pack only needs to export its connector load on the actual ports. -/
private structure Bulk (J : Layout T) where
  pack : Pack G
  F : ES V
  Y : Finset V
  fresh_sub : F ⊆ Zone G J.S T.W
  loads : ∀ x ∈ T.D \ J.S, load F x ≤ 256
  exempt_sub : Y ⊆ T.D \ J.S
  saturation : 256 * Y.card ≤ 4 * Fintype.card V
  cost : pack.parts.card ≤ 6 * Fintype.card V
  used_sub : pack.used ⊆ (OutE G T.D J.S \ J.H) ∪ F
  covers : ∀ e ∈ OutE G T.D J.S \ J.H, Hits ((T.D \ J.S) \ Y) e → e ∈ pack.used

private lemma pack_primary (cap : CapClaim.{u}) (J : Layout T) (hm : 1024 ≤ m)
    (hn : Fintype.card V ≤ m^1000001) : Nonempty (Bulk J) := by
  classical
  let E := OutE G T.D J.S \ J.H
  let U := univ \ J.S
  have outside {e} (he : e ∈ E) : e ∈ OutE G T.D J.S := (mem_sdiff.mp he).1
  obtain ⟨P, _, hd, hE, hverts, hsize⟩ := paths_on G U E
    (fun _ he ↦ mem_edgeFinset.mp (mem_filter.mp (outside he)).1)
    (fun _ he x hx ↦ mem_sdiff.mpr ⟨mem_univ _, fun hs ↦
      (mem_filter.mp (outside he)).2.2 ⟨x, hs, hx⟩⟩)
  have hP := hsize.trans (Nat.mul_le_mul_left 2 U.card_le_univ)
  have hsep : Disjoint (P.biUnion PathE) (Zone G J.S T.W) := by
    rw [hE]; exact (outside_zone G T.D J.S T.W).mono_left sdiff_subset
  have hcap : 256 ≤ m^920000 := (show 256 ≤ m by omega).trans
    (le_self_pow (by omega : 1 ≤ m) (by decide : (920000 : ℕ) ≠ 0))
  obtain ⟨Q, F, Y, hF, _, hload, hY, hsat, hcost, hused, hcov⟩ :=
    cap G P (T.D \ J.S) (Zone G J.S T.W) 256 (4*T.r) (by decide) hd hsep (by
      intro p hp x hxp y hyp hx hy hxy F _ hsizeF hFx hFy
      have hpE : PathE p ⊆ E := hE ▸ subset_biUnion_of_mem PathE hp
      obtain ⟨q, hq, hlo, hhi, hf, hs⟩ := J.route p hpE x hxp y hyp hx hy hxy F
        (hsizeF.trans (route_budget hm hn T.rc hP)) (hFx.le.trans hcap) (hFy.le.trans hcap)
      refine ⟨q, hq, hlo, hhi, hf, ?_⟩
      intro z hz hmem
      rcases hs z hz with h | h | hzS
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        rcases hmem with hpz | hport
        · exact (mem_sdiff.mp (hverts p hp z hpz)).2 hzS
        · exact (mem_sdiff.mp hport).2 hzS)
  rw [hE] at hused hcov
  exact ⟨⟨Q, F, Y, hF, hload, hY, by omega, by omega, hused, hcov⟩⟩

omit [Fintype V] in
open Classical in
/-- Account for lost classes, deferred vertices, and the two saturation charges. -/
private lemma half_remain {D S Y R : Finset V} {n : ℕ} (hdense : n ≤ 7*A.card)
    (hD : D ⊆ A) (hY : Y ⊆ D \ S) (hR : R ⊆ (D \ S) \ Y)
    (hd : 256 * (A \ D).card ≤ n) (hs : 256 * S.card ≤ n)
    (hy : 256 * Y.card ≤ 4*n) (hr : 256 * (((D \ S) \ Y) \ R).card ≤ 8*n) :
    A.card ≤ 2*R.card := by
  have := card_sdiff_add_card_eq_card hD
  have := card_le_card_sdiff_add_card (s := D) (t := S)
  have := card_sdiff_add_card_eq_card hY
  have := card_sdiff_add_card_eq_card hR
  omega

/-- On a valid scale, a layout and the three packing claims suffice to retire
half the designated vertices, at total cost at most `551n`. -/
lemma retire_at_scale (cap : CapClaim.{u}) (twin : TwinClaim.{u}) (pay : PayClaim.{u})
    (J : Layout T) (hm : 1024 ≤ m) (hlo : m^1000000 ≤ Fintype.card V)
    (hhi : Fintype.card V ≤ m^1000001) (hdense : Fintype.card V ≤ 7*A.card) :
    ∃ (P : Pack G) (R : Finset V), R ⊆ A ∧ A.card ≤ 2*R.card ∧
      P.parts.card ≤ 551 * Fintype.card V ∧ CoversAt P R := by
  classical
  obtain ⟨b⟩ := pack_primary cap J hm hhi
  obtain ⟨B, hBcost, hBcov, hBused⟩ := twin T J hm hlo hhi b.F b.fresh_sub b.loads
  have hOZ := outside_zone G T.D J.S T.W
  have hsep : Disjoint b.pack.used B.used := by
    apply Disjoint.mono b.used_sub hBused
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨disjoint_sdiff_inter .., hOZ.mono sdiff_subset sdiff_subset⟩,
       disjoint_union_right.mpr ⟨hOZ.symm.mono b.fresh_sub inter_subset_left, disjoint_sdiff⟩⟩
  let P := b.pack.join B hsep
  let D' := (T.D \ J.S) \ b.Y
  have hD' : D' ⊆ T.D \ J.S := sdiff_subset
  have hout (x) (hx : x ∈ D') (y) (hy : y ∉ J.S) (hxy : G.Adj x y) : s(x,y) ∈ P.used := by
    obtain ⟨hxD, hxS⟩ := mem_sdiff.mp (hD' hx)
    have he : s(x,y) ∈ OutE G T.D J.S := by
      refine mem_filter.mpr ⟨mem_edgeFinset.mpr hxy, ⟨x, hxD, Sym2.mem_mk_left ..⟩, ?_⟩
      rintro ⟨z, hz, hze⟩
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact hxS hz
      · exact hy hz
    dsimp only [P]
    rw [Pack.used_join]
    by_cases h : s(x,y) ∈ J.H
    · exact mem_union_right _ (hBcov (mem_inter.mpr ⟨he, h⟩))
    · exact mem_union_left _ (b.covers _ (mem_sdiff.mpr ⟨he, h⟩) ⟨x, hx, Sym2.mem_mk_left ..⟩)
  have hused : P.used ⊆ OutE G T.D J.S ∪ Zone G J.S T.W := by
    dsimp only [P]; rw [Pack.used_join]
    exact union_subset (b.used_sub.trans (union_subset_union sdiff_subset b.fresh_sub))
      (hBused.trans (union_subset_union inter_subset_left sdiff_subset))
  obtain ⟨Q, R, hR, hbad, hcost, hcov⟩ := pay cap T J hm hlo D' hD' P hout
    (fun _ hx _ hy he ↦ palette_free J (hD' hx) hy (hused he))
  obtain ⟨hl, hs⟩ := initial_losses hm hlo
  refine ⟨Q, R, hR.trans (hD'.trans (sdiff_subset.trans T.sub)), ?_, ?_, hcov⟩
  · exact half_remain hdense T.sub b.exempt_sub hR ((Nat.mul_le_mul_left 256 T.loss).trans hl)
      ((Nat.mul_le_mul_left 256 J.smallS).trans hs) b.saturation hbad
  · have hj : P.parts.card ≤ b.pack.parts.card + B.parts.card := Pack.card_join ..
    have := b.cost
    omega

end EG.Local
