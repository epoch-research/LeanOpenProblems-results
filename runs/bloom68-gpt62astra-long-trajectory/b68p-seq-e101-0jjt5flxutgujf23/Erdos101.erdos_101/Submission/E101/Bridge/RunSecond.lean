import Submission.E101.Bridge.RunSample
import Submission.E101.Weld.ArithmeticClient

/-! # The second pass on the actual first-pass named row table

Only the slots touched by first-pass rows of this very second tile must
be rational in the reference. The tile strips and the two grids need not
agree. The reusable `Resolves` client describes the catalogue operation
without ever requesting a stationary form in the smaller number field. -/
namespace E101.Bridge.Run
open Camera Process Weld Weld.Arithmetic Finset MeasureTheory Matrix
open E101.Bridge.Local
open scoped Classical NumberField
noncomputable section

/-- A fixed catalogue realizing every rationally placeable *subset* of a
literal ambient template. No assumption that these slots contain a frame. -/
def Resolves {K k τ I σ J : Type*} [Field K] [Field k] {m : ℕ} (φ : K →+* k)
    (C : Catalogue τ I k m) (C' : Catalogue σ J K m) : Prop :=
  ∀ (key : τ), key ∈ C.menu → ∀ (W : Finset Flag) (num : Flag → I) (q : Flag → Weld.Local.Vec m K),
    (∀ i, q i ≠ 0) → Set.MapsTo num W (C.slots key) → Set.InjOn num W →
    ∀ M : (Weld.Local.Mat m k)ˣ, (∀ i ∈ W, ∃ c : kˣ, φ ∘ q i = (c:k) • (M:Weld.Local.Mat m k).mulVec (C.col key (num i))) →
    ∃ B : Block C' q, B.wires = W

private theorem used_iff {W P : Type*} {D : Patch W P} {U : Finset P} {w : W} :
    w ∈ D.used U ↔ ∃ p ∈ U, ∃ j, D.slot p j = w := by simp [Patch.used]

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B loss ε β : ℝ} {s t : ℕ} {f : FirstRates m gap a B loss} {d : Data L A a B f.ε f.β s}
  {d₂ : Data L A a B ε β t} {z : Ω} {R : ℕ} {charge : ℝ}

namespace Trial

/-- The number of place tests is fixed from the first catalogue only. -/
abbrev placeCount (F : Descent d.cat) := Fintype.card (Places (badPrimes F.cat))

variable [NeZero m] (F : Descent d.cat) (T : Trial f d d₂ (placeCount F) charge R z)
  {σ J : Type*} {C₂ : Catalogue σ J F.K m}

abbrev blocks {places : ℕ} (_T : Trial f d d₂ places charge R z) := d₂.goodTiles (secondGrid s R t) z

omit [NeZero m] in
/-- Exact integer upper bound, including at the boundary between the two
noncommensurate grids. -/
theorem blocks_le_grid : T.blocks.card ≤ (2*coverRadius (side s R) t+1)^2 :=
  (card_filter_le ..).trans_eq (card_square _ _)

omit [NeZero m] in
/-- A quotient-size index grid, not `O(L²)` blocks with constants growing
in the second side. `t² * #blocks ≤ 25 L²` for `t ≤ L`. -/
theorem block_bound (ht : t ≤ side s R) : (t:ℝ)^2 * (T.blocks.card:ℝ) ≤ 25*(side s R:ℝ)^2 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le ..)) (sq_nonneg _)).trans (cover_area d₂.hs ht)

private theorem touch_block {w : Weld.Tile} (Q : CropTable (F.atlas (T.first.atlas T.full)) w T.sites)
    (resolve : Resolves F.K.val.toRingHom d₂.cat C₂) (hg : 0 < gap) (u : T.blocks) :
    ∃ V : Block C₂ Q.table.q, V.wires = T.patch.used (T.sites ∩ rows t u (X z)) := by
  let P := T.patch; let W := P.used (T.sites ∩ rows t u (X z)); let num := d₂.num z u
  have listed : W ⊆ wires A t u (X z) := by
    intro i hi; obtain ⟨p,hp,j,rfl⟩ := used_iff.mp hi
    rw [T.full.slot]; exact (T.second.cover_load hg u).1 p (mem_inter.mp hp).2 j
  let fetch := L.lift (corner s w) z
  let M := fetch * d₂.frame z u
  refine resolve (d₂.key z u) (d₂.member_at (mem_filter.mp u.property).2) W num Q.table.q Q.table.nz
    (fun _ hi => (T.second.slots u).mapsTo (listed hi)) ((T.second.slots u).injOn.mono listed) M ?_
  intro i hi
  obtain ⟨c,hc,he⟩ := T.second.placed u i (listed hi)
  obtain ⟨p,hp,j,slot⟩ := used_iff.mp hi
  obtain ⟨h,eqn⟩ := Q.read p (mem_inter.mp hp).1 j
  rw [slot] at eqn
  change (T.first.atlas T.full).read w i = (h:k) • (F.K.val.toRingHom ∘ Q.table.q i) at eqn
  rw [T.first.atlas_read,he,mulVec_smul,mulVec_mulVec] at eqn
  refine ⟨h⁻¹ * Units.mk0 c hc,?_⟩
  calc _ = ((h⁻¹ : kˣ):k) • ((h:k) • (F.K.val.toRingHom ∘ Q.table.q i)) := by simp [smul_smul]
       _ = _ := by rw [← eqn,smul_smul]; rfl

/-- The `SecondPass` consumed by arithmetic. Its row type is the subtype
of the *original* first-pass rows. All four slot incidences are preserved,
and a failed second tile is charged by the cardinal of its actual sites. -/
theorem second_pass {w : Weld.Tile} (Q : CropTable (F.atlas (T.first.atlas T.full)) w T.sites)
    (resolve : Resolves F.K.val.toRingHom d₂.cat C₂) (hg : 0 < gap) :
    ∃ V : SecondPass Q.table C₂ univ T.blocks t, (V.bill (badPrimes F.cat) d₂.b:ℝ) ≤ charge*(side s R:ℝ)^2 := by
  let U := T.sites
  let portion (D : Finset Cell) := (univ : Finset U).filter fun p => p.val ∈ D
  let tile (u : T.blocks) := rows t u (X z)
  let failed := d₂.miss (secondGrid s R t) z
  choose block hblock using T.touch_block F Q resolve hg
  have on {p : U} {w : Flag} (h : Q.table.On p w) : ∃ j, repOf (X z) (p.val,j) = w := by
    rcases h with ⟨j,h⟩ | ⟨j,h⟩
    · exact ⟨inRole j,(T.full.slot ..).symm.trans ((Q.inp ..).symm.trans h)⟩
    · exact ⟨outRole j,(T.full.slot ..).symm.trans ((Q.out ..).symm.trans h)⟩
  let V : SecondPass Q.table C₂ univ T.blocks t := {
    block := block
    chunk := fun u => portion (tile u)
    miss := portion failed
    cover := by
      intro p _; simp only [mem_union,mem_biUnion,mem_univ,true_and]; rcases mem_union.mp (T.cover (T.inside p.property)) with hm | hm
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hm⟩)
      · obtain ⟨u,hu,hr⟩ := mem_biUnion.mp hm
        exact Or.inr ⟨⟨u,hu⟩,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
    contains := by
      intro u p hp w used; obtain ⟨j,hj⟩ := on used
      rw [hblock]; exact used_iff.mpr ⟨p.val,mem_inter.mpr ⟨p.property,(mem_filter.mp hp).2⟩,j,(T.full.slot ..).trans hj⟩
    load_le := by
      intro u w hw
      have sub : U ∩ tile u ⊆ tile u := inter_subset_right
      have occ := T.second.cover_load hg u
      rw [hblock] at hw; obtain ⟨p,hp,j,rfl⟩ := used_iff.mp hw
      have wi := occ.1 p (mem_inter.mp hp).2 j
      apply le_trans _ (occ.2 (U ∩ tile u) sub _ wi)
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro q hq; obtain ⟨hq,use⟩ := mem_filter.mp hq
      apply mem_filter.mpr; refine ⟨mem_inter.mpr ⟨q.property,(mem_filter.mp hq).2⟩,?_⟩
      rw [← T.full.slot]; exact on use }
  have miss : (portion failed).card ≤ failed.card := card_le_card_of_injOn Subtype.val
    (fun _ hp => (mem_filter.mp hp).2) Subtype.val_injective.injOn
  refine ⟨V,le_trans ?_ T.price⟩
  simp only [SecondPass.bill,V,Fintype.card_coe,Nat.cast_add,Nat.cast_mul,placeCount]
  exact add_le_add (Nat.cast_le.mpr miss) le_rfl

end Trial
end
end E101.Bridge.Run
