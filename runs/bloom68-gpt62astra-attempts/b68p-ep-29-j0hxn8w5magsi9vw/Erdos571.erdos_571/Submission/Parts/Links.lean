import Submission.Parts.LinksThin

namespace ET

/-- Rich/light link dichotomy. A full path includes the two spokes, so with `k`
internal connector vertices the count uses `k+3` edges. -/
theorem linkLemma : LinkLemma := by
  classical
  intro k s K hs hK
  obtain ⟨B,hB,hclean⟩ := LinkProof.clean_or_full k s K hs hK k (le_refl _)
  let q := B+k*(B*B)
  let C := B+B*q
  refine ⟨C,by dsimp [C]; omega,?_⟩
  intro V inst G da c _ d hd hn hg
  have hd' : 0 < d := by dsimp [C] at hd; omega
  rcases hclean G c d (by dsimp [C] at hd; omega) hn hg with ⟨L,hL⟩ | ⟨P,tag,hwalk,hl,hthin,hcnt⟩
  · exact ⟨L,Or.inl hL⟩
  · have hp : P.Nonempty := Finset.card_pos.mp (by
      by_contra! e; rw [Nat.eq_zero_of_le_zero e,mul_zero] at hcnt
      have := Nat.mul_pos hn (pow_pos hd' (k+3)); omega)
    obtain ⟨L,hsize,hed⟩ := LinkProof.sparse_extract G c (fun v => (hg v).2) P hwalk tag hl hp hthin
    refine ⟨L,Or.inr ⟨by simpa [Nat.mul_assoc] using hsize,?_⟩⟩
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ hn
    calc Fintype.card V * d^(k+3) ≤ B*P.card := hcnt
         _ ≤ B*((Fintype.card V*Fintype.card V)*(q*L.edges.card)) := Nat.mul_le_mul_left _ hed
         _ = Fintype.card V*((B*q)*Fintype.card V*L.edges.card) := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [C]; omega)))

end ET
