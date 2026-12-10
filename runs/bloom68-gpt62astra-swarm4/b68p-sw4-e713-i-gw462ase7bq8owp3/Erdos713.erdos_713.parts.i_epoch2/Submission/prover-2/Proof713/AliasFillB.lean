import Submission.Proof713.AliasFillY

/-! The last 28 roles: for each socket choose a fresh b, both r labels, and
one u. The chosen b avoids neighbors of every used actual vertex. Both joins
of a and y are already used, so r and u cannot alias. -/
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos713.AliasFill
open Alias Erdos713.Seq AliasLow

inductive Slot | b | r : Fin 2 → Slot | u deriving DecidableEq, Fintype
@[simp] theorem card_slot : Fintype.card Slot = 4 := by decide

variable {V : Type*}

private def slotMap (b : V) (r : Fin 2 → V) (u : V) : Slot → V
  | .b => b | .r d => r d | .u => u

private lemma slotMap_injective {b u : V} {r : Fin 2 → V} (hr : Injective r)
    (bu : b ≠ u) (br : ∀ d, b ≠ r d) (ru : ∀ d, r d ≠ u) : Injective (slotMap b r u) := by
  intro x y h; cases x <;> cases y <;> dsimp [slotMap] at h
  all_goals first | rfl | exact (bu h).elim | exact (bu h.symm).elim
                  | exact (br _ h).elim | exact (br _ h.symm).elim
                  | exact (ru _ h).elim | exact (ru _ h.symm).elim | exact congrArg Slot.r (hr h)

variable [Fintype V] {G : SimpleGraph V} {P : GoodPlacement G}

structure BFlags (M : Middle P) (i : I) (e : Slot → V) : Prop where
  r : ∀ d, e (.r d) ∈ common G (P.lab (oa i)) (e .b)
  u : e .u ∈ common G (M.lab (my i)) (e .b)

private lemma oneB (M : Middle P) (space : BRoom G) (i : I) (F : Finset V)
    (hbase : univ.image M.lab ⊆ F) (hF : F.card ≤ 82) :
    ∃ e : Slot ↪ V, BFlags M i e ∧ ∀ q, e q ∉ F := by
  let a := P.lab (oa i); let y := M.lab (my i)
  obtain ⟨b,hb,hfar,ha,hy⟩ := freshB space F hF (P.typA i) (M.typY i)
  have c : (common G a b).card = 2 := by_contra fun he => ha (Or.inr he)
  have c' : (common G y b).card = 2 := by_contra fun he => hy (Or.inr he)
  let seats : Fin 2 ≃ ↥(common G a b) := (equivFinOfCardEq c).symm
  let r (d : Fin 2) : V := (seats d).val
  have hr (d) : r d ∈ common G a b := (seats d).property
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (common G y b).card by omega)
  have used (v : Mid) : M.lab v ∈ F := hbase (mem_image_of_mem M.lab (mem_univ _))
  have fw : P.lab (ow i) ∈ F := M.keep _ ▸ used (.inl (ow i))
  have covers {z : V} (hz : z ∈ common G a y) : z ∈ F := by
    change z ∈ common G _ (M.lab (my i)) at hz; rw [M.joinsAY] at hz
    simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl; exact fw; exact used _
  have rn : ∀ d, r d ≠ u := by
    intro d e; have hc : r d ∈ common G a y := mem_common.mpr
      ⟨(mem_common.mp (hr d)).1,by rw [e]; exact (mem_common.mp hu).1⟩
    exact hfar _ (covers hc) (mem_common.mp (hr d)).2.symm
  let e : Slot ↪ V := ⟨slotMap b r u,slotMap_injective (Subtype.val_injective.comp seats.injective)
    (mem_common.mp hu).2.ne (fun d => (mem_common.mp (hr d)).2.ne) rn⟩
  refine ⟨e,⟨hr,hu⟩,?_⟩
  intro q; cases q with
  | b => exact hb
  | r d => exact fun h => hfar _ h (mem_common.mp (hr d)).2.symm
  | u => exact fun h => hfar _ h (mem_common.mp hu).2.symm

/-- The final four-label bundles, jointly injective and disjoint from the
entire 58-label middle assignment (including old alternate row lines). -/
structure BLabels (M : Middle P) where
  lab : I × Slot ↪ V
  fresh : ∀ v q, M.lab v ≠ lab q
  flags : ∀ i, BFlags M i (fun q => lab (i,q))

/-- Process the seven b-blocks in a greedy finite induction. No side of the
bipartition is assumed disjoint in the host. -/
def bLabels (M : Middle P) (space : BRoom G) : BLabels M := by
  let base := univ.image M.lab
  have hb : base.card ≤ 58 := card_image_le.trans (by simp)
  have hs := selectBlocks base (BFlags M) (by
    intro i F hbase hc; apply oneB M space i F hbase
    simp only [Fintype.card_fin,card_slot] at hc; omega)
  let z := hs.choose
  exact ⟨z,fun v q eq => hs.choose_spec.2 q (eq ▸ mem_image_of_mem M.lab (mem_univ v)),
    hs.choose_spec.1⟩

end Erdos713.AliasFill
