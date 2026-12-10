import Submission.RegularBase

/-! A bounded cover of the edges touching high-degree vertices. -/
namespace E571.Regular
open Finset SimpleGraph

variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

private def inside (s : Finset W) := G.edgeFinset.filter (fun e => e.toFinset ⊆ s)

private lemma card_inside (s : Finset W) : (inside G s).card = edges (G.induce (s : Set W)) := by
  rw [edges_eq]
  exact card_filter_edgeFinset_toFinset_subset _

/-- Every edge is entirely outside `S`, or is seen in `S ∪ p` for some cell `p`. -/
lemma cover_edges (S : Finset W) (P : Finpartition (univ : Finset W)) :
    edges G ≤ edges (G.induce (↑(Sᶜ) : Set W)) + ∑ p ∈ P.parts, edges (G.induce (↑(S ∪ p) : Set W)) := by
  let z (p : Finset W) := inside G (S ∪ p)
  have h : G.edgeFinset ⊆ inside G Sᶜ ∪ P.parts.biUnion z := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro hab
      by_cases ha : a ∈ S
      · obtain ⟨p,hp,hb⟩ := P.exists_mem (mem_univ b)
        apply mem_union_right; apply mem_biUnion.mpr ⟨p,hp,?_⟩
        exact mem_filter.mpr ⟨hab, by simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, ha, hb]⟩
      · by_cases hb : b ∈ S
        · obtain ⟨p,hp,ha'⟩ := P.exists_mem (mem_univ a)
          apply mem_union_right; apply mem_biUnion.mpr ⟨p,hp,?_⟩
          exact mem_filter.mpr ⟨hab, by simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, ha', hb]⟩
        · apply mem_union_left
          exact mem_filter.mpr ⟨hab, by simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, ha, hb]⟩
  calc edges G = G.edgeFinset.card := edges_eq _
       _ ≤ _ := card_le_card h
       _ ≤ _ := card_union_le ..
       _ ≤ _ := Nat.add_le_add_left card_biUnion_le _
       _ = _ := by simp only [z, card_inside]

/-- The vertices above `t` times the average degree. -/
noncomputable def high (t : ℕ) := univ.filter (fun w => 2 * t * edges G < Fintype.card W * G.degree w)

omit [DecidableEq W] in
lemma card_high_mul (t : ℕ) (he : 0 < edges G) : (high G t).card * t ≤ Fintype.card W := by
  let S := high G t
  have hs : S.card * (2*t*edges G) ≤ Fintype.card W * ∑ w ∈ S, G.degree w := by
    rw [Finset.mul_sum]
    simpa using sum_le_sum fun w (hw : w ∈ S) => (mem_filter.mp hw).2.le
  have hd : ∑ w ∈ S, G.degree w ≤ 2 * edges G := by
    rw [← degree_sum]; exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right (c := 2*edges G) _ (by omega)
  calc S.card * t * (2*edges G) = S.card * (2*t*edges G) := by ring
       _ ≤ _ := hs
       _ ≤ _ := Nat.mul_le_mul_left _ hd

lemma degree_low (t : ℕ) (w : W) (hw : w ∈ (high G t)ᶜ) :
    Fintype.card W * G.degree w ≤ 2*t*edges G := by simpa [high] using hw

/-- When every smaller vertex restriction satisfies the density bound, the deletion
of the high-degree vertices leaves strictly more than half of the edges. -/
theorem trim_mass {β a : ℝ} {t : ℕ} (hβ : 0 ≤ 1+β) (ha : 0 ≤ a)
    (ht : 4 ≤ t) (htn : t ≤ Fintype.card W)
    (hscale : ∀ n : ℝ, 0 ≤ n → (t:ℝ) * (3*n/t)^(1+β) ≤ n^(1+β)/2)
    (hdense : a * (Fintype.card W : ℝ)^(1+β) < edges G)
    (hsmall : ∀ s : Finset W, s.card < Fintype.card W →
      (edges (G.induce (s : Set W)) : ℝ) ≤ a * (s.card : ℝ)^(1+β)) :
    (edges G : ℝ)/2 < edges (G.induce (↑((high G t)ᶜ) : Set W)) := by
  let n := Fintype.card W
  let S := high G t
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hn : 0 < n := by dsimp [n]; omega
  have he : 0 < edges G := Nat.cast_pos.mp ((by positivity : (0:ℝ) ≤ a * (Fintype.card W:ℝ)^(1+β)).trans_lt hdense)
  obtain ⟨P, hp, hPt⟩ := Finpartition.exists_equipartition_card_eq (univ : Finset W)
    (by omega : t ≠ 0) (by simpa using htn)
  have hs : S.card * t ≤ n := card_high_mul G t he
  have hq (p : Finset W) (h : p ∈ P.parts) : (S ∪ p).card * t ≤ 3*n := by
    have hp' : p.card ≤ n/t+1 := by simpa [hPt, n] using hp.card_part_le_average_add_one h
    calc (S ∪ p).card * t ≤ (S.card+p.card)*t := Nat.mul_le_mul_right _ (card_union_le ..)
         _ = S.card*t + p.card*t := add_mul ..
         _ ≤ n + (n/t+1)*t := Nat.add_le_add hs (Nat.mul_le_mul_right _ hp')
         _ ≤ _ := by rw [add_mul, one_mul]; have := Nat.div_mul_le_self n t; change t ≤ n at htn; omega
  have hpart (p : Finset W) (h : p ∈ P.parts) :
      (edges (G.induce (↑(S ∪ p) : Set W)) : ℝ) ≤ a * (3*(n:ℝ)/t)^(1+β) := by
    have hlt : (S ∪ p).card < n := by
      by_contra! hh
      have := calc n*4 ≤ n*t := Nat.mul_le_mul_left _ ht
                   _ ≤ (S ∪ p).card*t := Nat.mul_le_mul_right _ hh
                   _ ≤ _ := hq p h
      omega
    apply (hsmall _ hlt).trans
    apply mul_le_mul_of_nonneg_left _ ha
    apply Real.rpow_le_rpow (by positivity) _ hβ
    apply (le_div_iff₀ ht').mpr
    exact_mod_cast hq p h
  have hsum : ∑ p ∈ P.parts, (edges (G.induce (↑(S ∪ p) : Set W)) : ℝ) ≤
      a * (n:ℝ)^(1+β) / 2 := by
    calc _ ≤ ∑ _p ∈ P.parts, a * (3*(n:ℝ)/t)^(1+β) := sum_le_sum hpart
         _ = a * ((t:ℝ) * (3*(n:ℝ)/t)^(1+β)) := by simp [hPt]; ring
         _ ≤ a * ((n:ℝ)^(1+β)/2) := mul_le_mul_of_nonneg_left (hscale _ (by positivity)) ha
         _ = _ := by ring
  have hh : (edges G : ℝ) ≤ edges (G.induce (↑(Sᶜ) : Set W)) +
      ∑ p ∈ P.parts, (edges (G.induce (↑(S ∪ p) : Set W)) : ℝ) := by exact_mod_cast cover_edges G S P
  change a * (n:ℝ)^(1+β) < _ at hdense
  change _ < (edges (G.induce (↑(Sᶜ) : Set W)) : ℝ)
  linarith

end E571.Regular
