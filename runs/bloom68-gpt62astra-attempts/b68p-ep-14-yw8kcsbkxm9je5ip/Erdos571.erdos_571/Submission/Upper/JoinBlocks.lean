import Submission.Upper.MarkDefs

/-! # Selecting one clean old private block per sheet of the join -/

namespace Erdos571.Hub.Mark
open Finset SimpleGraph Batch

variable {h k t old : ℕ} {a : Hubs h → ℕ} {M C N : Finset (Hubs h)} {lab : Root a → Role a k}

/-- A named position cannot be private, even at a smaller set of marks. -/
theorem Anchor.not_priv_of_subset {r : Role a k} (ha : Anchor N r) (sub : M ⊆ N) : ¬Priv M r := by
  rcases r with r | i | ⟨l,j⟩
  · exact fun hf ↦ hf
  · exact fun hi ↦ ha (sub hi)
  · exact False.elim ha

theorem Base.not_priv {r : Role a k} (hb : Base M C r) : ¬Priv M r := by
  rcases hb with ha | ⟨-,hn⟩
  · exact ha.not_priv_of_subset subset_union_left
  · exact hn

/-- Reserve *all* base values, even at unused roles. Each row's old certificate
alone supplies the candidates for its private block. The selected blocks are
clean among themselves and avoid the entire reservation. -/
theorem Cert.reserve {V : Type} {G : SimpleGraph V} {row : Fin t → Role a k → V}
    (cert : ∀ z, Cert G M lab (row z) old) (base : Fin t → Role a k → V)
    (room : (2*t+1)*Fintype.card (Role a k) < old) :
    ∃ d : Fin t → Role a k → V,
      (∀ z r, Anchor M r → d z r = row z (name lab r)) ∧
      (∀ z x y, Need M x y → G.Adj (d z x) (d z y)) ∧
      (∀ z w x y, Priv M x → Priv M y → d z x = d w y → x = y ∧ z = w) ∧
      ∀ z x, Priv M x → ∀ w y, d z x ≠ base w y := by
  classical
  choose draw anchor clean edges using cert
  let U := {r : Role a k // Priv M r}
  let cand (z : Fin t) (j : Fin old) : U ↪ V :=
    ⟨fun u ↦ draw z j u.val, fun u v he ↦
      Subtype.ext (clean z j j _ _ (Or.inr u.property) (Or.inr v.property) he).1⟩
  have sep (z : Fin t) (j l : Fin old) (hn : j ≠ l) (u v : U) : cand z j u ≠ cand z l v := by
    intro he
    rcases (clean z j l _ _ (Or.inr u.property) (Or.inr v.property) he).2 with ha | eq
    · exact ha.not_priv_of_subset Subset.rfl u.property
    · exact hn eq
  let slots := univ.image (fun p : Fin t × Role a k ↦ base p.1 p.2)
  have hs : Fintype.card ↥slots ≤ t * Fintype.card (Role a k) := calc
    Fintype.card ↥slots = slots.card := Fintype.card_coe _
    _ ≤ (univ : Finset (Fin t × Role a k)).card := card_image_le
    _ = _ := by rw [card_univ,Fintype.card_prod,Fintype.card_fin]
  have hu : Fintype.card U ≤ Fintype.card (Role a k) := Fintype.card_subtype_le _
  have budget : Fintype.card ↥slots + ∑ _ : Fin t, Fintype.card U < old := calc
    _ = Fintype.card ↥slots + t * Fintype.card U := by simp
    _ ≤ t * Fintype.card (Role a k) + t * Fintype.card (Role a k) :=
      Nat.add_le_add hs (Nat.mul_le_mul_left _ hu)
    _ ≤ (2*t+1)*Fintype.card (Role a k) := by simp [two_mul,Nat.add_mul]
    _ < _ := room
  obtain ⟨pick,e,onBase,onBlock⟩ := reserve_blocks (fun _ : Fin t ↦ U)
    (Function.Embedding.subtype (fun v ↦ v ∈ slots)) cand sep budget
  refine ⟨fun z ↦ draw z (pick z),fun z ↦ anchor z (pick z),fun z ↦ edges z (pick z),?_,?_⟩
  · intro z w x y hx hy he
    let u : U := ⟨x,hx⟩
    let v : U := ⟨y,hy⟩
    have eq : (⟨z,u⟩ : Σ _ : Fin t, U) = ⟨w,v⟩ := Sum.inr.inj (e.injective
      ((onBlock z u).trans (he.trans (onBlock w v).symm)))
    exact ⟨congrArg (fun s : Σ _ : Fin t, U ↦ s.2.val) eq,congrArg Sigma.fst eq⟩
  · intro z x hx w y he
    let u : U := ⟨x,hx⟩
    let b : ↥slots := ⟨base w y,mem_image_of_mem _ (mem_univ (w,y))⟩
    exact Sum.inr_ne_inl (e.injective ((onBlock z u).trans (he.trans (onBase b).symm)))

end Erdos571.Hub.Mark
