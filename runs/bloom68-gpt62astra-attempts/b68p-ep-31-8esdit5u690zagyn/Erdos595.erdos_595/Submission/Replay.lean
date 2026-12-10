import Submission.Decision
import Submission.Packets
import Submission.Top

/-!
# The replay construction

In each packet we reserve a position for every earlier sampled test. Its vertex
realizes that test, using as allowed neighborhood the mask of the test's source.
We then sample all live tests on the new packets. The cardinal bound on library
sizes lets us take a label that was never used as a source. At the common
neighbor of its selected packets, the spoke palettes at different stages must
be distinct unless there is a monochromatic triangle.
-/

namespace Mask595
open Set Cardinal

private theorem nextLayer {V : Type} (G : SimpleGraph V) (c : V → V → ℕ) (E : CanExtend G)
    {i : Stage} (prev : Prev G c i) : ∃ d : Layer G c i, Fits prev d := by
  obtain ⟨p, hfresh, hinj, hindep, htrace, hreplay⟩ := makePackets G c E prev
  let M (a : Row) := layerSet p ∪ hist prev a
  let base := layerSet p ∪ oldSet prev
  have heq : layerSet p = range (fun z : Row × Pos i ↦ p z.1 z.2) := by
    ext v
    constructor
    · rintro ⟨x,k,rfl⟩
      exact ⟨(x,k), rfl⟩
    · rintro ⟨⟨x,k⟩,rfl⟩
      exact ⟨x,k,rfl⟩
  have hsize : #(Row × Pos i) ≤ budget := by
    simpa only [mk_prod, lift_id] using mul_le_of_le budget_inf row_le_budget (pos_le_budget i)
  have hb : #base ≤ budget := (mk_union_le _ _).trans (add_le_of_le budget_inf
    ((heq ▸ mk_range_le).trans hsize) (oldSet_small prev))
  obtain ⟨d, hp, hm⟩ := decideLayer G c p M base hb subset_union_left
    (fun a ↦ union_subset_union_right _ (hist_sub_old prev a))
  exact ⟨d, ⟨by simp only [hm, hp, M, implies_true], hp ▸ hfresh, hp ▸ hinj,
    hp ▸ hindep, hp ▸ htrace, hp ▸ hreplay⟩⟩

private theorem buildLayers {V : Type} (G : SimpleGraph V) (c : V → V → ℕ) (E : CanExtend G) :
    ∃ d : (i : Stage) → Layer G c i, ∀ i, Fits (fun h : Iio i ↦ d h.val) (d i) := by
  let step (i : Stage) (ih : ∀ h, h < i → Layer G c h) : Layer G c i :=
    (nextLayer G c E (fun h : Iio i ↦ ih h.val h.property)).choose
  let d : (i : Stage) → Layer G c i := wellFounded_lt.fix step
  refine ⟨d, fun i ↦ ?_⟩
  have e : d i = step i (fun j _ ↦ d j) := wellFounded_lt.fix_eq step i
  rw [e]
  exact (nextLayer G c E (fun h : Iio i ↦ d h.val)).choose_spec

/-- The sampled libraries, counted with their stage tags, use fewer sources
than there are labels. -/
private theorem unusedLabel {V : Type} {G : SimpleGraph V} {c : V → V → ℕ}
    (d : (i : Stage) → Layer G c i) : ∃ a : Row, ∀ i (q : (d i).Q), (d i).source q ≠ a := by
  classical
  let g : (Σ i : Stage, (d i).Q) → Row := fun r ↦ (d r.1).source r.2
  let emb : (Σ i : Stage, (d i).Q) ↪ (Σ i : Stage, Pos i → ℕ) :=
    (Function.Embedding.refl Stage).sigmaMap (fun i ↦ (d i).code)
  have h : ¬Function.Surjective g := fun hs ↦ retire_lt.not_ge ((mk_le_of_surjective hs).trans emb.cardinal_le)
  obtain ⟨a, ha⟩ := not_forall.mp h
  exact ⟨a, fun i q he ↦ ha ⟨⟨i,q⟩,he⟩⟩

/-- The conclusion is phrased for a coloring of ordered pairs, read on the
three forward edges of a triangle. In particular, it applies to an ordinary
edge coloring without further conditions. -/
theorem monochrome {V : Type} (G : SimpleGraph V) (E : CanExtend G) (c : V → V → ℕ) :
    ∃ b y t, G.Adj b y ∧ G.Adj b t ∧ G.Adj y t ∧ c b y = c b t ∧ c b t = c y t := by
  classical
  obtain ⟨d, D⟩ := buildLayers G c E
  obtain ⟨a, ha⟩ := unusedLabel d
  obtain ⟨t, ht⟩ := findTop E d D a ha
  choose q x hx hq using fun i ↦ (d i).sampled a t (ht i).1 (ht i).2.1 (ht i).2.2
  let pal (i : Stage) : Set ℕ := range fun k ↦ c ((d i).p (x i) k) t
  have hdiff : ¬Function.Injective pal := fun h ↦ no_palette_inj ⟨⟨pal,h⟩⟩
  obtain ⟨i,j,hij,he⟩ : ∃ i j : Stage, i < j ∧ pal i = pal j := by
    obtain ⟨i,j,heq,hn⟩ := Function.not_injective_iff.mp hdiff
    rcases lt_or_gt_of_ne hn with ho | ho
    · exact ⟨i,j,ho,heq⟩
    · exact ⟨j,i,ho,heq.symm⟩
  obtain ⟨l, hr⟩ := (D j).replay ⟨i,hij⟩ (q i) (x j)
  let y := (d j).p (x j) l
  have hmem : c y t ∈ pal i := he ▸ mem_range_self l
  obtain ⟨k, hk⟩ := hmem
  obtain ⟨hyb, hcol⟩ := hr (x i) _ (hq i) k
  exact ⟨(d i).p (x i) k, y, t, hyb.symm, ((ht i).2.2 _ (hx i) k).symm,
    ((ht j).2.2 _ (hx j) l).symm, hcol, hk⟩

end Mask595
