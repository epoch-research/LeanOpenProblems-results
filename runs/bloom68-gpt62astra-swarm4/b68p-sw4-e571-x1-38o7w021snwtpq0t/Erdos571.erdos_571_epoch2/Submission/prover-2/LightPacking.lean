import Submission.RowCount
import Submission.UpperInterface

/-! Splitting an admissible path at a prescribed internal vertex bounds the number of
collisions in an endpoint fiber. A greedy packing then gives a rich pair. -/

namespace Erdos571.Lift.LightCounting
open Finset

variable {V : Type} {j : ℕ}

open Classical in
/-- The fiber over the ordered endpoints `x,y`. -/
noncomputable def fiber (B : Finset (Row V j)) (x y : V) : Finset (Row V j) :=
  B.filter fun p => p.first = x ∧ p.last = y

open Classical in
@[simp] theorem mem_fiber {B : Finset (Row V j)} {x y : V} {p : Row V j} :
    p ∈ fiber B x y ↔ p ∈ B ∧ p.first = x ∧ p.last = y := mem_filter

/-- Split positions are numbered `1,...,j-1`. -/
def pre (p : Row V j) (i : Fin (j-1)) : Row V (i.val+1) :=
  p.sub 0 (i.val+1) (by omega)

def suf (p : Row V j) (i : Fin (j-1)) : Row V (j-(i.val+1)) :=
  p.sub (i.val+1) (j-(i.val+1)) (by omega)

def mid (p : Row V j) (i : Fin (j-1)) : V := p ⟨i.val+1, by omega⟩

@[simp] theorem pre_first (p : Row V j) (i : Fin (j-1)) : (pre p i).first = p.first := rfl
@[simp] theorem pre_last (p : Row V j) (i : Fin (j-1)) : (pre p i).last = mid p i := by
  simp [pre, mid, Row.last, Row.sub]
@[simp] theorem suf_first (p : Row V j) (i : Fin (j-1)) : (suf p i).first = mid p i := rfl
@[simp] theorem suf_last (p : Row V j) (i : Fin (j-1)) : (suf p i).last = p.last := by
  apply congrArg p
  apply Fin.ext
  change i.val+1+(j-(i.val+1)) = j
  omega

open Classical in
/-- Only the proper positive prefixes and suffixes need be checked at this step. -/
noncomputable def adm [Fintype V] (G : SimpleGraph V) (j : ℕ)
    (g : ∀ t, Finset (Row V t)) : Finset (Row V j) :=
  (Row.paths G j).filter fun p => ∀ i : Fin (j-1), pre p i ∈ g _ ∧ suf p i ∈ g _

open Classical in
@[simp] theorem mem_adm [Fintype V] {G : SimpleGraph V} {g : ∀ t, Finset (Row V t)} {p : Row V j} :
    p ∈ adm G j g ↔ p ∈ Row.paths G j ∧ ∀ i : Fin (j-1), pre p i ∈ g _ ∧ suf p i ∈ g _ :=
  mem_filter

open Classical in
theorem adm_subset [Fintype V] (G : SimpleGraph V) (j : ℕ) (g : ∀ t, Finset (Row V t)) :
    adm G j g ⊆ Row.paths G j := filter_subset ..

open Classical in
/-- Fixing the vertex at the split injects the fiber into a product of two short fibers. -/
private theorem card_through [Fintype V] (G : SimpleGraph V) (g : ∀ t, Finset (Row V t))
    (M : ℕ) (hM : ∀ t, 1 ≤ t → t < j → ∀ x y, (fiber (g t) x y).card ≤ M)
    (x y w : V) (i : Fin (j-1)) :
    ((fiber (adm G j g) x y).filter fun q => mid q i = w).card ≤ M*M := by
  let F := fiber (g (i.val+1)) x w
  let H := fiber (g (j-(i.val+1))) w y
  calc
    _ ≤ (F.product H).card := by
      apply card_le_card_of_injOn (fun q : Row V j => (pre q i, suf q i))
      · intro q hq
        obtain ⟨hq, hw⟩ := mem_filter.mp hq
        obtain ⟨hq, hx, hy⟩ := mem_fiber.mp hq
        obtain ⟨hp, hs⟩ := (mem_adm.mp hq).2 i
        exact mem_product.mpr ⟨mem_fiber.mpr ⟨hp, by simpa using hx, by simpa using hw⟩,
          mem_fiber.mpr ⟨hs, by simpa using hw, by simpa using hy⟩⟩
      · intro p _ q _ he
        exact Row.eq_of_sub_eq (i.val+1) (by omega) (congrArg Prod.fst he) (congrArg Prod.snd he)
    _ = F.card * H.card := card_product ..
    _ ≤ _ := Nat.mul_le_mul (hM _ (by omega) (by omega) ..) (hM _ (by omega) (by omega) ..)

/-- An upper bound on the number of candidates made unavailable by selecting one path. -/
def cost (j M : ℕ) : ℕ := (j+1)*((j-1)*(M*M))+1

open Classical in
private theorem collision_bound [Fintype V] (G : SimpleGraph V) (g : ∀ t, Finset (Row V t))
    (M : ℕ) (hM : ∀ t, 1 ≤ t → t < j → ∀ x y, (fiber (g t) x y).card ≤ M)
    (x y : V) (p : Row V j) :
    ((fiber (adm G j g) x y).filter fun q => p = q ∨ ¬ Disjoint p.inner q.inner).card ≤ cost j M := by
  let U := fiber (adm G j g) x y
  let H (a : Fin (j+1)) (b : Fin (j-1)) := U.filter fun q => mid q b = p a
  let I (a : Fin (j+1)) := univ.biUnion (H a)
  have hI (a) : (I a).card ≤ (j-1)*(M*M) := by
    simpa only [card_univ, Fintype.card_fin] using
      card_biUnion_le_card_mul univ (H a) (M*M) (fun i _ => card_through G g M hM x y (p a) i)
  have hJ : (univ.biUnion I).card ≤ (j+1)*((j-1)*(M*M)) := by
    simpa only [card_univ, Fintype.card_fin] using
      card_biUnion_le_card_mul univ I ((j-1)*(M*M)) (fun i _ => hI i)
  apply le_trans _ ((card_insert_le p (univ.biUnion I)).trans (Nat.succ_le_succ hJ))
  apply card_le_card
  intro q hq
  obtain ⟨hq, he | hd⟩ := mem_filter.mp hq
  · exact mem_insert.mpr (.inl he.symm)
  · obtain ⟨w, hwp, hwq⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨a, _, ha⟩ := mem_image.mp hwp
    obtain ⟨b, hb, hb'⟩ := mem_image.mp hwq
    obtain ⟨hb0, hbj⟩ := (mem_filter.mp hb).2
    let i : Fin (j-1) := ⟨b.val-1, by omega⟩
    have hi : mid q i = q b := congrArg q (Fin.ext (show b.val-1+1 = b.val by omega))
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨a, mem_univ _,
      mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hq, hi.trans (hb'.trans ha.symm)⟩⟩⟩))

open Classical in
/-- Greedily select compatible elements, charging the incompatible ones and the chosen
one to that selection. No rounding or division is needed. -/
private theorem greedy {α : Type} (R : α → α → Prop) (hR : ∀ {p q}, R p q → R q p) (b l : ℕ)
    (U : Finset α) (hB : ∀ p ∈ U, (U.filter fun q => p = q ∨ ¬R p q).card ≤ b)
    (hl : l*b < U.card) : ∃ T ⊆ U, T.card = l ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → R p q := by
  induction l generalizing U with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ l ih =>
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < U.card by omega)
    let F := U.filter fun q => p = q ∨ ¬R p q
    have hF : F.card ≤ b := hB p hp
    have hB' (p' : α) (hp' : p' ∈ U \ F) :
        ((U \ F).filter fun q => p' = q ∨ ¬R p' q).card ≤ b :=
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hB p' (mem_sdiff.mp hp').1)
    have hl' : l*b < (U \ F).card := by
      rw [Nat.succ_mul] at hl
      have := le_card_sdiff F U
      omega
    obtain ⟨T, hT, hc, hr⟩ := ih (U \ F) hB' hl'
    have hnot : p ∉ T := fun h => (mem_sdiff.mp (hT h)).2 (mem_filter.mpr ⟨hp, .inl rfl⟩)
    have hcompat (q : α) (hq : q ∈ T) : R p q := by
      obtain ⟨hU, hn⟩ := mem_sdiff.mp (hT hq)
      by_contra h
      exact hn (mem_filter.mpr ⟨hU, .inr h⟩)
    refine ⟨insert p T, insert_subset hp (hT.trans sdiff_subset), by simp [hnot, hc], ?_⟩
    intro a ha c hc' hn
    rcases mem_insert.mp ha with he | haT
    · subst a
      rcases mem_insert.mp hc' with he | hcT
      · exact (hn he.symm).elim
      · exact hcompat _ hcT
    · rcases mem_insert.mp hc' with he | hcT
      · subst c
        exact hR (hcompat _ haT)
      · exact hr _ haT _ hcT hn

/-- If an admissible endpoint fiber exceeds `L * cost j M`, it is an `L`-rich pair. -/
theorem rich_of_large [Fintype V] (G : SimpleGraph V) (g : ∀ t, Finset (Row V t)) (M L : ℕ)
    (hM : ∀ t, 1 ≤ t → t < j → ∀ x y, (fiber (g t) x y).card ≤ M) (x y : V)
    (h : L * cost j M < (fiber (adm G j g) x y).card) : Rich G j L x y := by
  classical
  obtain ⟨T, hT, hc, hd⟩ := greedy (fun p q : Row V j => Disjoint p.inner q.inner)
    (fun {_ _} hab => Disjoint.symm hab) (cost j M) L _ (fun p _ => by
      apply le_trans _ (collision_bound G g M hM x y p)
      apply card_le_card
      intro q hq
      simpa only [mem_filter] using hq) h
  · refine ⟨T, hc.ge, ?_, hd⟩
    intro p hp
    obtain ⟨hp', hx, hy⟩ := mem_fiber.mp (hT hp)
    exact ⟨Row.mem_paths.mp (mem_adm.mp hp').1, hx, hy⟩

end Erdos571.Lift.LightCounting
