import Submission.HubReservoir
import Submission.HubRichPlaceForest
import Submission.HubRichPlaceRoute

/-! An abundant-link reservoir contains a placement of the two-hub extension. -/
namespace Hub.Reservoir
open Finset Function RichPlace

variable {I E V : Type} [Fintype I] [Fintype E] {G : SimpleGraph V} {D : Diagram I E}

/-- With `j = l+1` and `m = l+h`, the `m` private entries on each route
consist of `l` rich-link interiors and `h` nonterminal tail entries. -/
private theorem placement_add (l h : ℕ) (R : Reservoir G D (l+h) (l+1)) :
    Nonempty (Placement G D (l+h)) := by
  classical
  let _ : Inhabited V := ⟨R.anchor⟩
  obtain ⟨F⟩ := forest R h (by omega)
  let old := Sum.elim F.base (fun q : E × Fin h => F.tail q.1 q.2.castSucc)
  let B := univ.image old
  have hB : B.card ≤ 2 + Fintype.card I + Fintype.card E * h := calc
    _ ≤ (univ : Finset ((Bool ⊕ I) ⊕ (E × Fin h))).card := card_image_le
    _ = _ := by simp
  let P (e : E) (p : Seq V (l+1)) := p 0 = F.base (.inr (D.left e)) ∧
    p (Fin.last _) = F.tail e 0 ∧ IsWalk G p
  have step (e : E) (S : Finset V) (hS : S.card ≤ B.card + Fintype.card E * Fintype.card (Fin l)) :
      ∃ p : Seq V (l+1), P e p ∧ Injective (mid p) ∧ ∀ a, mid p a ∉ S := by
    simp only [Fintype.card_fin] at hS
    have hh := Nat.mul_le_mul_left (Fintype.card E) (show h ≤ l+h by omega)
    have hl := Nat.mul_le_mul_left (Fintype.card E) (show l ≤ l+h by omega)
    have hr := room D (l+h)
    obtain ⟨p, h₀, h₁, hw, hi, ha⟩ := R.rich ⟨_, D.left_side e⟩ _ (F.inZ e) S (by omega)
    refine ⟨p, ⟨h₀.trans (F.left_eq e).symm, h₁, hw⟩,
      hi.comp ((Fin.castSucc_injective _).comp (Fin.succ_injective _)), ?_⟩
    exact fun a => ha a.succ.castSucc (by simp) (by simp)
  obtain ⟨p, hp, hpi, hpf⟩ := pack (fun (p : Seq V (l+1)) => mid p) P B step
  refine ⟨{ hub := fun b => F.base (.inl b), branch := fun i => F.base (.inr i),
            route := fun e => joinRoute (p e) (F.tail e),
            inj := join_injective F.base p F.tail (fun e => (hp e).2.1) ?_,
            start_eq := fun e => (join_start ..).trans (hp e).1,
            end_eq := fun e => (join_end ..).trans (F.end_eq e),
            walk := fun e => join_walk _ _ (hp e).2.1 (hp e).2.2 (F.walk e), spoke := F.spoke }⟩
  exact F.inj.sumElim hpi (fun a q he => hpf q (he ▸ mem_image_of_mem old (mem_univ a)))

/-- Complete a reservoir to a globally injective placement. -/
theorem placement {m j : ℕ} (R : Reservoir G D m j) (hj : 2 ≤ j) (hjm : j ≤ m+1) :
    Nonempty (Placement G D m) := by
  cases j with
  | zero => omega
  | succ l =>
    obtain ⟨h, rfl⟩ : ∃ h, m = l+h := ⟨m-l, by omega⟩
    exact placement_add l h R

end Hub.Reservoir
