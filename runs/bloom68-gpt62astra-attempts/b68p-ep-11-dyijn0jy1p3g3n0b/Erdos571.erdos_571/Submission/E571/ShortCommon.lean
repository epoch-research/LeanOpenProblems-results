import Submission.E571.ShortPrep
import Submission.E571.ShortRouting

/-! A finite common-tag forest tool. Oversample neighbors at each level of
the (bounded-depth) black star forest. A single incidence averaging lemma,
used successively from the tips towards the anchors, fixes each child list
BEFORE passing to an outer common tag. No transition probability, regularity
of the core, or independent choices of attachments within a group are needed. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical BigOperators
namespace Erdos571.Upper.ShortCommon
open ShortPrep ShortRouting SponsorCore
variable {V Z : Type*}

/-- Density denominator for taking `q` different common tests from an
oversampled finite list. -/
def factor (C q : ℕ) := 2*C*(4*C)^q

theorem factor_pos {C : ℕ} (hc : 0 < C) (q : ℕ) : 0 < factor C q := by unfold factor; positivity

/-- Each candidate sees a fixed fraction of the tags. A large enough list of
candidates contains `q` distinct ones with a fixed fraction of common tags. -/
theorem common (R : V → Z → Prop) {X : Finset V} {W : Finset Z} {C D q : ℕ}
    (hD : 0 < D) (hX : X.Nonempty) (hW : W.card ≤ D) (large : (4*C)*q ≤ X.card)
    (high : ∀ x ∈ X, D ≤ C*(W.filter (R x)).card) :
    ∃ S ⊆ X, S.card = q ∧ ∃ T ⊆ W, D ≤ factor C q * T.card ∧ ∀ x ∈ S, ∀ b ∈ T, R x b := by
  have he : D * X.card ≤ C*edges (fun b x => R x b) W X := by
    rw [← edges_swap R X W,mul_comm D]; simpa [edges,mul_sum] using sum_le_sum high
  obtain ⟨W',h',hm,deg⟩ := high_points (fun b x => R x b) (card_pos.mpr hX) hW (le_refl X.card) he
  obtain ⟨S,hS,hs,T,hT,ht,cross⟩ := reserve (fun b x => R x b) q (card_pos.mpr hX) hD
    (by simpa [show 2*(2*C) = 4*C by omega] using large) (le_refl X.card) hm deg
  exact ⟨S,hS,hs,T,hT.trans h',by simpa [factor,show 2*(2*C) = 4*C by omega] using ht,
    fun x hx b hb => cross b hb x hx⟩

variable {G : SimpleGraph V}

/-- Lift a common-tag test through one actual edge. The many fresh neighbors
of a sponsor allow a *lengthened link* whenever its two final ends differ. -/
theorem neighbor_lift {L C D j A P : ℕ} (J : Core G L) (W : Finset V) (hD : 0 < D)
    (hC : 0 < C) (hw : W.card ≤ D) (hL : 4*C*(P+1) ≤ L) (hA : P+1 ≤ A)
    (high : ∀ u ∈ J.point, D ≤ C*(W.filter (Link G j A u)).card) :
    ∀ y ∈ J.sponsor, D ≤ factor C (P+1)*(W.filter (fun b => y ≠ b → Link G (j+1) P y b)).card := by
  intro y hy
  let X := J.point.filter (G.Adj y)
  have hX : 4*C*(P+1) ≤ X.card := hL.trans (J.right y hy)
  obtain ⟨S,hs,hc,T,hT,ht,hpass⟩ := common (Link G j A) hD (card_pos.mp ((by positivity : 0 < 4*C*(P+1)).trans_le hX))
    hw hX (fun x hx => high _ (mem_filter.mp hx).1)
  apply ht.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro b hb
  apply mem_filter.mpr; refine ⟨hT hb,fun hn => Link.of_neighbors hn S (by omega) ?_⟩
  exact fun x hx => ⟨(mem_filter.mp (hs hx)).2,(hpass x hx b hb).mono_threshold hA⟩

/-- Budget for two levels of oversampling: first leaf lists, then anchors. -/
def forestDegree (C t N : ℕ) := max (4*C*(t+N)) (4*factor C (t+N)*(N+1))
def forestFactor (C t N : ℕ) := factor (factor C (t+N)) (N+1)

theorem forestFactor_pos {C : ℕ} (hc : 0 < C) (t N : ℕ) : 0 < forestFactor C t N :=
  factor_pos (factor_pos hc _) _

/-- For all tags of one large common list, there are sufficiently many
physical black stars even after an arbitrary bounded exclusion. The same
leaf at any of these stars passes *every* tag of the common list. -/
theorem star_forest {D C L t N : ℕ} {anchors centers : Finset V} {W : Finset Z} (Q : V → Z → Prop)
    (hD : 0 < D) (hC : 0 < C) (ht : 0 < t) (hw : W.card ≤ D)
    (hL : forestDegree C t N ≤ L) (ha : L ≤ anchors.card)
    (deg : ∀ z ∈ anchors, L ≤ (centers.filter (G.Adj z)).card)
    (high : ∀ x ∈ centers, D ≤ C*(W.filter (Q x)).card) :
    ∃ W₀ ⊆ W, D ≤ forestFactor C t N*W₀.card ∧ ∃ B ⊆ centers, Stars G B t N ∧ ∀ x ∈ B, ∀ b ∈ W₀, Q x b := by
  classical
  let q := t+N
  have hq : 0 < q := by dsimp [q]; omega
  have lo : 4*C*q ≤ L := (le_max_left ..).trans hL
  have hi : 4*factor C q*(N+1) ≤ L := (le_max_right ..).trans hL
  have hc' := factor_pos hC q
  have lists (z : anchors) : ∃ S ⊆ centers.filter (G.Adj z.val), S.card = q ∧
      ∃ T ⊆ W, D ≤ factor C q*T.card ∧ ∀ x ∈ S, ∀ b ∈ T, Q x b := by
    have h := lo.trans (deg z z.prop)
    exact common Q hD (card_pos.mp ((by positivity : 0 < 4*C*q).trans_le h)) hw h
      (fun x hx => high x (mem_filter.mp hx).1)
  choose S hS hs T hwT hT good using lists
  let R (z : anchors) (b : Z) := b ∈ T z
  have high' (z : anchors) (_ : z ∈ univ) : D ≤ factor C q*(@Finset.filter _ (R z) (fun b => Classical.propDecidable (R z b)) W).card := by
    let _ : DecidablePred (R z) := fun b => Classical.propDecidable (R z b)
    exact (hT z).trans (Nat.mul_le_mul_left _ (card_le_card (fun _ hb => mem_filter.mpr ⟨hwT z hb,hb⟩)))
  have hsize : 4*factor C q*(N+1) ≤ (univ : Finset ↥anchors).card := by simpa using hi.trans ha
  obtain ⟨AA,_,hAA,W₀,hW,hw₀,cover⟩ := common R hD (card_pos.mp ((by positivity : 0 < 4*factor C q*(N+1)).trans_le hsize))
    hw hsize high'
  let B := centers.filter (fun x => ∀ b ∈ W₀, Q x b)
  refine ⟨W₀,hW,hw₀,B,filter_subset ..,?_,fun x hx => (mem_filter.mp hx).2⟩
  intro ban hban
  have ha' : (AA.image Subtype.val).card = N+1 := (card_image_of_injective _ Subtype.val_injective).trans hAA
  obtain ⟨a,ham,han⟩ := exists_mem_notMem_of_card_lt_card (show ban.card < (AA.image Subtype.val).card by omega)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ham
  have subset : S z ⊆ B.filter (G.Adj z.val) := by
    intro x hx
    obtain ⟨hc,hzx⟩ := mem_filter.mp (hS z hx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,fun b hb => good z x hx b (cover z hz b hb)⟩,hzx⟩
  have hl := card_le_card subset
  have hcut := card_le_card_sdiff_add_card (s := B.filter (G.Adj z.val)) (t := ban)
  refine ⟨z,han,?_⟩
  rw [hs z] at hl; dsimp only [q] at hl; omega

end Erdos571.Upper.ShortCommon
