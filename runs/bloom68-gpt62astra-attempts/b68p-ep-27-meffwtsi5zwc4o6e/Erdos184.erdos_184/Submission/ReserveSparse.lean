import Submission.ReserveGrid

/-!
# The integer-scale Kővári–Sós–Turán bound

At order `n ≤ b^h`, a grid-free graph has a vertex of degree at most
`2*h*b^(h-1)`. Count each `h`-subset of a neighborhood once at each common
center; a set has strictly fewer than `h` centers. Peel low-degree vertices.
-/

namespace EG.Reserve

open Thin

private lemma lowDegree {S : VS} {E : ES} {b h : ℕ} (hb : 0 < b) (hh : 0 < h)
    (hn : S.Nonempty) (hv : Valid S E) (hg : GridFree h E) (hs : S.card ≤ b^h) :
    ∃ x ∈ S, deg E x ≤ 2*h*b^(h-1) := by
  classical
  by_contra! hlarge
  let g := 2*h*b^(h-1)
  let T := S.powersetCard h
  let r := fun x (A : VS) ↦ A ⊆ nb E x S
  have above (x : ℕ) (hx : x ∈ S) : g.choose h ≤ (T.bipartiteAbove r x).card := by
    have eqn : T.bipartiteAbove r x = (nb E x S).powersetCard h := by
      ext A
      change A ∈ T.filter (r x) ↔ _
      simp only [T, r, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ha ↦ ⟨ha.2, ha.1.2⟩, fun ha ↦ ⟨⟨ha.1.trans (Finset.filter_subset ..), ha.2⟩, ha.1⟩⟩
    rw [eqn, Finset.card_powersetCard]
    apply Nat.choose_le_choose h
    apply (hlarge x hx).le.trans
    rw [deg, star_eq hv]; exact Finset.card_image_le
  have below (A : VS) (hA : A ∈ T) : (S.bipartiteBelow r A).card ≤ h-1 := by
    by_contra! hcount
    obtain ⟨B, hB, hc⟩ := Finset.exists_subset_card_eq (show h ≤ (S.bipartiteBelow r A).card by omega)
    apply hg B A hc (Finset.mem_powersetCard.mp hA).2
    intro x hx y hy
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp (hB hx)).2 hy)).2
  have count := Finset.card_mul_le_card_mul r above below
  change S.card * g.choose h ≤ (S.powersetCard h).card * (h-1) at count
  rw [Finset.card_powersetCard] at count
  let z := h*b^(h-1)
  have hp : 0 < b^(h-1) := pow_pos hb _
  have hz : h ≤ z := Nat.le_mul_of_pos_right h hp
  have hgz : z ≤ g+1-h := by dsimp only [g,z] at *; rw [Nat.mul_assoc]; omega
  have main : S.card*z^h ≤ S.card^h * (h-1) := calc
    _ ≤ S.card*g.descFactorial h := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hgz _).trans (Nat.pow_sub_le_descFactorial ..))
    _ = h.factorial*(S.card*g.choose h) := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ h.factorial*(S.card.choose h*(h-1)) := Nat.mul_le_mul_left _ count
    _ = S.card.descFactorial h*(h-1) := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow ..)
  have hstep : h-1+1 = h := by omega
  have hpow := pow_succ S.card (h-1)
  rw [hstep] at hpow
  rw [hpow, mul_right_comm (S.card^(h-1)) S.card] at main
  have up := Nat.le_of_mul_le_mul_left (main.trans_eq (Nat.mul_comm ..)) (Finset.card_pos.mpr hn)
  have h₁ : S.card^(h-1) ≤ (b^(h-1))^h :=
    (Nat.pow_le_pow_left hs _).trans_eq (by rw [← pow_mul, ← pow_mul, Nat.mul_comm h])
  have h₂ : h-1 < h^h := (show h-1 < h by omega).trans_le (by simpa using Nat.pow_le_pow_right hh hh)
  have strict : S.card^(h-1)*(h-1) < z^h := by
    dsimp only [z]; rw [mul_pow, Nat.mul_comm (h^h)]
    exact (Nat.mul_le_mul_right _ h₁).trans_lt (Nat.mul_lt_mul_of_pos_left h₂ (pow_pos hp _))
  exact strict.not_ge up

/-- KST in integer scale. It applies unchanged to every subgraph, with its own
vertex set; no minimum degree is required in this version. -/
theorem kst {h b : ℕ} (hh : 0 < h) (hb : 0 < b) (S : VS) (E : ES)
    (hv : Valid S E) (hg : GridFree h E) (hs : S.card ≤ b^h) :
    E.card ≤ S.card * (2*h*b^(h-1)) := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨x, hx, hd⟩ := lowDegree hb hh hn hv hg hs
    let star := E.filter (x ∈ ·)
    let F := E \ star
    have hF : Valid (S.erase x) F := by
      refine ⟨Finset.biUnion_subset.mpr ?_, fun _ he ↦ hv.2 _ (Finset.mem_sdiff.mp he).1⟩
      intro e he y hy
      obtain ⟨heE, hnot⟩ := Finset.mem_sdiff.mp he
      refine Finset.mem_erase.mpr ⟨?_, ends hv heE hy⟩
      rintro rfl; exact hnot (Finset.mem_filter.mpr ⟨heE, Sym2.mem_toFinset.mp hy⟩)
    have hsize := Finset.card_erase_add_one hx
    have ih := kst hh hb (S.erase x) F hF (hg.mono Finset.sdiff_subset) (by omega)
    have eqn : F.card + deg E x = E.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
    rw [← hsize, Nat.add_mul, Nat.one_mul, ← eqn]; exact Nat.add_le_add ih hd
  · have he := card_edges hv
    have hz : S.card = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa [hz] using he
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hx

end EG.Reserve
