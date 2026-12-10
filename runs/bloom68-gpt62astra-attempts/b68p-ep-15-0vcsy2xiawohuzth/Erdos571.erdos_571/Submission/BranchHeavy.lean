import Submission.BranchInterfaces
import Submission.BranchHeavyGadgets

/-! # The concentrated-case anchored subdivision

A rich seed provides enough paths for both terminal-fan extractions. All fan
parameters, the joint supply, and the jump-blocking budget are fixed before
the host is given. -/

noncomputable section
namespace Erdos571.Branch

open Finset HeavyAux

open scoped Classical in
/-- Distinct prescribed last vertices give disjoint fibers of seed paths. -/
private theorem seedCount {V : Type} [Fintype V] {G : SimpleGraph V} {j M : ℕ}
    {p : V} {U : Finset V} (hr : ∀ y ∈ U, Rich G j M p y) :
    M*U.card ≤ ((paths G j).filter (fun w => w 0 = p ∧ w (Fin.last j) ∈ U)).card := by
  apply mul_card_image_le_card_of_maps_to (f := fun w : Word V j => w (Fin.last j))
    (fun _ hw => (mem_filter.mp hw).2.2)
  intro y hy
  apply (hr y hy).1.trans (card_le_card ?_)
  intro w hw
  obtain ⟨hpath,hp,hend⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpath,hp,hend ▸ hy⟩, hend⟩

private theorem weakenFan {V : Type} {G : SimpleGraph V} {n w : ℕ} {U Z Z' : Finset V}
    (sub : Z ⊆ Z') (hf : HasFan G n w U Z') : HasFan G n w U Z := by
  obtain ⟨F,hoff,hs⟩ := hf
  exact ⟨F, fun x hx => hoff x (sub hx), hs⟩

/-- A reservoir of arbitrarily rich pairs forces the anchored subdivision,
using `m` alternating length-`j` jumps and one private residue tail per edge. -/
theorem heavyFor (fan : FanLaw) {P Q E : Type} [Fintype P] [Fintype Q] [Fintype E]
    (l : E → P) (r : E → Q) (h : ℕ) : HeavyFor l r h := by
  classical
  let s := Fintype.card P + Fintype.card Q + Fintype.card E*(h+1) + 6
  refine ⟨s, ?_⟩
  intro j c hj hjk _hc
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.div_pos hjk (by omega)).ne'
  change (h+1)/(b+1) = a+1 at ha
  let w := (h+1)%(b+1)
  have hw : w < b+1 := Nat.mod_lt _ (by omega)
  have len : (a+1)*(b+1)+w = h+1 := by rw [← ha]; exact Nat.div_add_mod' ..
  have space : Fintype.card (Option (P ⊕ Joint E a)) ≤ s := by
    have ha' := Nat.div_le_self (h+1) (b+1)
    have hm := Nat.mul_le_mul_left (Fintype.card E) (show a ≤ h+1 by omega)
    simp only [Joint, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, s]
    omega
  let n := max (Fintype.card Q) (Fintype.card E) + 1
  have hq : Fintype.card Q ≤ n := (le_max_left ..).trans (Nat.le_succ _)
  have he : Fintype.card E ≤ n := (le_max_right ..).trans (Nat.le_succ _)
  -- The forbidden budget of the second star includes the *trimmed* first gadget.
  let B := Fintype.card (FanNodes Q E w) + s + 3
  obtain ⟨C₁,h₁⟩ := fan (b+1) w n (s+1) hw
  obtain ⟨C₂,h₂⟩ := fan (b+1) 0 (Fintype.card P) B (by omega)
  let cap := Fintype.card (Frame P Q E a w) + Fintype.card (Jump E a)*b
  let room := Fintype.card (Base P Q E w) + Fintype.card (Joint E a)
  let M := (max C₁ C₂)*c + cap + 1
  refine ⟨M, c*room, ?_⟩
  intro V _ G D hD hdeg res
  obtain ⟨v,S,U,hs,hv,hsu,_,hsize,hr⟩ := res
  have hD0 : 0 < D := Nat.zero_lt_of_lt hD
  have hpow : D ≤ D^((b+1)-1) := Nat.le_self_pow (by omega) _
  have hroom : room < U.card := Nat.lt_of_mul_lt_mul_left (hD.trans_le (hpow.trans hsize))
  have many (C : ℕ) (hC : C ≤ max C₁ C₂) (p : V) (hp : p ∈ S) :
      C*D^((b+1)-1) < ((paths G (b+1)).filter (fun w => w 0 = p ∧ w (Fin.last _) ∈ U)).card := calc
    _ ≤ C*(c*U.card) := Nat.mul_le_mul_left _ hsize
    _ = C*c*U.card := (Nat.mul_assoc ..).symm
    _ < M*U.card := Nat.mul_lt_mul_of_pos_right (by
      have := Nat.mul_le_mul_right c hC
      dsimp [M]; omega) (Nat.zero_lt_of_lt hroom)
    _ ≤ _ := seedCount (hr p hp)
  apply fromFans l r len hq he v hs hv hsu space hroom.le (show cap ≤ M by dsimp [M]; omega) hr
  · intro p hp Z hpZ hZ
    have hf := h₁ G D hD0 hdeg p U Z hpZ hZ (many C₁ (le_max_left ..) p hp)
    apply weakenFan _ hf
    split
    · exact subset_insert ..
    · exact Subset.rfl
  · intro p hp Z hZ
    -- Even if `p` is the first apex, do not delete paths at their start.
    -- A proper suffix of length one excludes `p` afterwards.
    have hf := h₂ G D hD0 hdeg p U (Z.erase p) (notMem_erase p Z) (card_erase_le.trans hZ)
      (many C₂ (le_max_right ..) p hp)
    rw [if_pos (show 0+1 < b+1 by omega)] at hf
    apply weakenFan _ hf
    intro x hx
    by_cases heq : x = p
    · exact mem_insert.mpr (.inl heq)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨heq,hx⟩)

end Erdos571.Branch
