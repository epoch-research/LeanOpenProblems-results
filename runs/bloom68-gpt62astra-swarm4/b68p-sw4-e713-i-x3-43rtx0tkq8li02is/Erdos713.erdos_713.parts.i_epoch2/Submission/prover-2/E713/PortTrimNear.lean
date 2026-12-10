import Submission.E713.PortTrimHered

/-! # Near partners in an ordinary biclique-free host

For every `h`-subset `Q` of `N(x)`, the labels adjacent to all of `Q`
already include `x`. The near partners counted below exclude that diagonal.
There is no bipartition assumption on the host or on its labels. -/

open Finset SimpleGraph Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Any bipartite graph on at most `h` labels embeds (as an ordinary copy) in `K_{h,h}`. -/
theorem trim_bipartite_contained {A : Type*} [Fintype A] {F : SimpleGraph A} {h : ℕ}
    (hb : F.IsBipartite) (hs : Fintype.card A ≤ h) : F ⊑ completeBipartiteGraph (Fin h) (Fin h) := by
  classical
  obtain ⟨c⟩ := hb
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin h) (by simpa using hs)
  let f := fun a : A => if c a = 0 then Sum.inl (g a) else Sum.inr (g a)
  have crop (a : A) : Sum.elim id id (f a) = g a := by dsimp only [f]; split <;> rfl
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro a b e
    have ne := c.valid e
    by_cases ha : c a = 0 <;> by_cases hb : c b = 0
    · exact False.elim (ne (ha.trans hb.symm))
    · simp [f,ha,hb]
    · simp [f,ha,hb]
    · exact False.elim (ne (by omega))
  · intro a b he
    change f a = f b at he
    apply g.injective
    rw [←crop a,←crop b,he]

omit [Fintype V] in
/-- Transfer ordinary bipartite-pattern freeness to the hypothesis of the count. -/
theorem trim_biclique_free {A : Type*} [Fintype A] {F : SimpleGraph A} {h : ℕ}
    (hb : F.IsBipartite) (hs : Fintype.card A ≤ h) (hf : F.Free G) :
    (completeBipartiteGraph (Fin h) (Fin h)).Free G :=
  fun hk => hf ((trim_bipartite_contained hb hs).trans hk)

/-- A column bound with the anchor `x` accounted for as an *additional* common label. -/
theorem trim_near_fiber (G : SimpleGraph V) {h : ℕ} (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G)
    (x : V) (T : ℕ) {Q : Finset V} (hQ : Q ∈ (G.neighborFinset x).powersetCard h) :
    ((nearF G x T).filter (fun b => Q ⊆ G.neighborFinset b)).card + 1 < h := by
  classical
  let U := (nearF G x T).filter (fun b => Q ⊆ G.neighborFinset b)
  have hx : x ∉ U := by simp [U,nearF]
  by_contra! hn
  have hn' : h ≤ (insert x U).card := by rwa [card_insert_of_notMem hx]
  obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq hn'
  apply hf (completeBipartiteGraph_isContained_iff.mpr ⟨A,Q,by simpa using hcard,
    by simpa using (mem_powersetCard.mp hQ).2,?_⟩)
  intro a ha z hz
  rcases mem_insert.mp (hA ha) with rfl|h
  · exact (G.mem_neighborFinset _ _).mp ((mem_powersetCard.mp hQ).1 hz)
  · exact (G.mem_neighborFinset _ _).mp ((mem_filter.mp h).2 hz)

/-- Exact binomial double count. The coefficient `h-2` on the right suffices. -/
theorem trim_near_count_sharp (G : SimpleGraph V) {h : ℕ}
    (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G) (x : V) (T : ℕ) :
    (nearF G x T).card * T.choose h ≤ (h-2) * (G.degree x).choose h := by
  classical
  let A := (G.neighborFinset x).powersetCard h
  let R := fun (b : V) (Q : Finset V) => Q ⊆ G.neighborFinset b
  have hm (b : V) (hb : b ∈ nearF G x T) : T.choose h ≤ (A.bipartiteAbove R b).card := by
    let N := G.neighborFinset x ∩ G.neighborFinset b
    have hs : N.powersetCard h ⊆ A.bipartiteAbove R b := by
      intro Q hQ
      obtain ⟨hQN,hQh⟩ := mem_powersetCard.mp hQ
      exact (mem_bipartiteAbove R).mpr ⟨mem_powersetCard.mpr ⟨hQN.trans inter_subset_left,hQh⟩,
        hQN.trans inter_subset_right⟩
    calc
      _ ≤ N.card.choose h := Nat.choose_le_choose h (mem_filter.mp hb).2.2
      _ = (N.powersetCard h).card := (card_powersetCard ..).symm
      _ ≤ _ := card_le_card hs
  have hn (Q : Finset V) (hQ : Q ∈ A) : ((nearF G x T).bipartiteBelow R Q).card ≤ h-2 := by
    have hb := trim_near_fiber G hf x T hQ
    change ((nearF G x T).filter (fun b => Q ⊆ G.neighborFinset b)).card ≤ h-2
    omega
  have hc := card_mul_le_card_mul R hm hn
  simpa only [A,card_powersetCard,card_neighborFinset_eq_degree,mul_comm ((G.degree x).choose h) (h-2)] using hc

/-- Convenient weakened double count, valid even at `T<h`. -/
theorem trim_near_count (G : SimpleGraph V) {h : ℕ}
    (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G) (x : V) (T : ℕ) :
    (nearF G x T).card * T.choose h ≤ h * (G.degree x).choose h :=
  (trim_near_count_sharp G hf x T).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- Once `η D ≥ 2h`, the bound is independent of scale `D` and of host order. -/
theorem trim_near_scaled {h : ℕ} (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G)
    (x : V) {U η D : ℝ} (hD : 0 < D) (hη : 0 < η) (hdeg : (G.degree x : ℝ) ≤ U*D)
    (hlarge : 2*(h : ℝ) ≤ η*D) :
    ((nearF G x ⌈η*D⌉₊).card : ℝ) ≤ h*(2*U/η)^h := by
  let t := ⌈η*D⌉₊
  let m := (nearF G x t).card
  let k := G.degree x
  have hc := trim_near_count G hf x t
  have hpow : m*(t+1-h)^h ≤ h*k^h := calc
    _ ≤ m*t.descFactorial h := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
    _ = h.factorial*(m*t.choose h) := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ h.factorial*(h*k.choose h) := Nat.mul_le_mul_left _ hc
    _ = h*k.descFactorial h := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)
  have hr : (m : ℝ)*((t+1-h : ℕ) : ℝ)^h ≤ h*(k : ℝ)^h := by exact_mod_cast hpow
  have hceil : η*D ≤ (t : ℝ) := Nat.le_ceil _
  have hht : h ≤ t := by exact_mod_cast (show (h : ℝ) ≤ t by linarith [Nat.cast_nonneg (α := ℝ) h])
  have hcut : η*D/2 ≤ ((t+1-h : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith
  have hprod : (2*U/η)*(η*D/2) = U*D := by field_simp
  apply le_of_mul_le_mul_right (a := (η*D/2)^h) _ (by positivity)
  calc
    (m : ℝ)*(η*D/2)^h ≤ m*((t+1-h : ℕ) : ℝ)^h := by gcongr
    _ ≤ h*(k : ℝ)^h := hr
    _ ≤ h*(U*D)^h := by gcongr
    _ = _ := by rw [mul_assoc,←mul_pow,hprod]

/-- One explicit bound even for small orders. There is no rate restriction on `η`. -/
theorem trim_near_sqrt {h : ℕ} (hf : (completeBipartiteGraph (Fin h) (Fin h)).Free G)
    (x : V) {U η : ℝ} (hη : 0 < η) (hdeg : (G.degree x : ℝ) ≤ U*Real.sqrt (Fintype.card V)) :
    (nearF G x ⌈η*Real.sqrt (Fintype.card V)⌉₊).card ≤
      ⌈max (h*(2*U/η)^h) ((2*h/η)^2)⌉₊ := by
  let n : ℝ := Fintype.card V
  let d := Real.sqrt n
  have hd : 0 < d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩))
  have hg : ((nearF G x ⌈η*d⌉₊).card : ℝ) ≤ max (h*(2*U/η)^h) ((2*h/η)^2) := by
    by_cases hc : 2*(h : ℝ) ≤ η*d
    · exact le_max_of_le_left (trim_near_scaled hf x hd hη hdeg hc)
    · apply le_max_of_le_right
      have hlt : d ≤ 2*h/η := (le_div_iff₀ hη).mpr (by linarith)
      calc
        _ ≤ n := Nat.cast_le.mpr (card_le_univ _)
        _ = d^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ _ := by gcongr
  exact Nat.cast_le.mp (hg.trans (Nat.le_ceil _))

/-- Directly supplies `hnear` in the probe and macro-live APIs. No large-order
assumption is needed because `trim_near_sqrt` also treats the small orders. -/
theorem trim_near_eventually {I : Type*} {l : Filter I} {n : I → ℕ}
    (G : (i : I) → SimpleGraph (Fin (n i))) {h : ℕ} {U : ℝ}
    (hf : ∀ᶠ i in l, (completeBipartiteGraph (Fin h) (Fin h)).Free (G i))
    (hdeg : ∀ᶠ i in l, ∀ x, ((G i).degree x : ℝ) ≤ U*Real.sqrt (n i)) :
    ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ᶠ i in l, ∀ x, (nearF (G i) x ⌈η*Real.sqrt (n i)⌉₊).card ≤ B := by
  intro η hη
  refine ⟨⌈max (h*(2*U/η)^h) ((2*h/η)^2)⌉₊,?_⟩
  filter_upwards [hf,hdeg] with i hi hdi x
  simpa only [Fintype.card_fin] using trim_near_sqrt (U := U) hi x hη (by simpa only [Fintype.card_fin] using hdi x)

end E713.Port
