import Submission.DenseBounds

/-! # The minimum degree case

The key threshold is `3N/8` (Häggkvist). In a saturated triangle-free graph with a
pentagon, failure of an exact pentagon labeling would give eight vertices (counted
with multiplicity), each outside vertex adjacent to at most three of them.
-/
open SimpleGraph Finset
namespace Erdos23.Pentagon
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Saturated := ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

omit [Fintype V] in
lemma edge_extension {x y : V} (h : G.CliqueFree 3)
    (hn : ¬∃ z, G.Adj x z ∧ G.Adj y z) : (G ⊔ edge x y).CliqueFree 3 := by
  classical
  let H := G ⊔ edge x y
  have he {u v w : V} (a : (edge x y).Adj u v) (b : H.Adj u w) (c : H.Adj v w) : False := by
    have hw := b.ne
    have hw' := c.ne
    simp only [H,sup_adj,edge_adj] at a b c
    rcases a.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hn ⟨w,b.resolve_right (by tauto),c.resolve_right (by tauto)⟩
    · exact hn ⟨w,c.resolve_right (by tauto),b.resolve_right (by tauto)⟩
  intro s hs
  obtain ⟨u,v,w,a,b,c,_⟩ := is3Clique_iff.mp hs
  rcases (sup_adj _ _ _ _).mp a with ha|ha
  · rcases (sup_adj _ _ _ _).mp b with hb|hb
    · rcases (sup_adj _ _ _ _).mp c with hc|hc
      · exact no_three G h ha hb hc
      · exact he hc a.symm b.symm
    · exact he hb a c.symm
  · exact he ha b c

lemma saturate (h : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ Saturated H := by
  let P : Set (SimpleGraph V) := {H | G ≤ H ∧ H.CliqueFree 3}
  obtain ⟨H,hH⟩ := P.toFinite.exists_maximal (show P.Nonempty from ⟨G,le_rfl,h⟩)
  have h0 : G ≤ H ∧ H.CliqueFree 3 := hH.1
  refine ⟨H,h0.1,h0.2,?_⟩
  intro x y hn hx
  by_contra hbad
  have he : H ⊔ edge x y ∈ P := ⟨h0.1.trans le_sup_left,edge_extension H h0.2 hbad⟩
  have hle : H ⊔ edge x y ≤ H := hH.2 he le_sup_left
  apply hx
  apply le_iff_adj.mp hle
  simp [sup_adj,edge_adj,hn]

lemma deg_mono {H : SimpleGraph V} (h : G ≤ H) (x : V) : d G x ≤ d H x := by
  refine sum_le_sum fun y _ => ?_
  by_cases he : G.Adj x y
  · simp [a,he,le_iff_adj.mp h _ _ he]
  · rw [show a G x y = 0 by simp [a,he]]; exact a_nonneg _ _ _

omit [Fintype V] in
lemma link_no_triangle : ∀ i j k, link i j → link i k → link j k → False := by
  unfold link; decide

def standard (c : I → V) := cell G (fun _ => True) c

section
variable (h : G.CliqueFree 3) (c : I → V) (hc : ∀ i, G.Adj (c i) (c (i+1)))
include h hc

omit [Fintype V] in
lemma count_at (w : V) : (∑ i, a G (c i) w) + ind (gap (standard G c) w) ≤ 2 := by
  simpa [standard] using cycle_count G h (fun _ => True) c hc w

lemma sum_cycle : (∑ i, d G (c i)) + sz (gap (standard G c)) ≤ 2 * Fintype.card V := by
  have he := sum_le_sum (s:=univ) fun w _ => count_at G h c hc w
  rw [sum_add_distrib,sum_comm,sum_const,card_univ,nsmul_eq_mul,mul_comm] at he
  unfold sz d
  linarith only [he]

/-- Two consecutive cells cannot have a common neighbor unless the eight-term
degree bound holds. -/
lemma eight {x y z : V} {i j : I} (hij : link i j)
    (hy : standard G c i y) (hz : standard G c j z) (hxy : G.Adj x y) (hxz : G.Adj x z) :
    (∑ i, d G (c i)) + d G x + d G y + d G z ≤ 3 * Fintype.card V := by
  have hw (w : V) : (∑ i, a G (c i) w) + a G x w + a G y w + a G z w ≤ 3 := by
    have h1 := count_at G h c hc w
    have h2 := zero_ind (gap (standard G c) w)
    by_cases ha : G.Adj x w
    · have hb : ¬ G.Adj y w := no_three G h hxy ha
      have hd : ¬ G.Adj z w := no_three G h hxz ha
      rw [show a G x w = 1 by simp [a,ha],show a G y w = 0 by simp [a,hb],
        show a G z w = 0 by simp [a,hd]]
      linarith only [h1,h2]
    · rw [show a G x w = 0 by simp [a,ha]]
      by_cases hb : G.Adj y w
      · by_cases hd : G.Adj z w
        · have hg : gap (standard G c) w := by
            rintro ⟨k,hk⟩
            have hjk : link j k := cell_edge G h _ c z w j k hz hk hd
            have hik : link i k := cell_edge G h _ c y w i k hy hk hb
            exact link_no_triangle i j k hij hik hjk
          rw [yes hg] at h1
          linarith only [h1,a_le G y w,a_le G z w]
        · rw [show a G z w = 0 by simp [a,hd]]
          linarith only [h1,h2,a_le G y w]
      · rw [show a G y w = 0 by simp [a,hb]]
        linarith only [h1,h2,a_le G z w]
  have he := sum_le_sum (s:=univ) fun w _ => hw w
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  rw [sum_comm (f:=fun w i => a G (c i) w)] at he
  unfold d
  linarith only [he]

lemma eight' {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hn : ∀ w, G.Adj y w → G.Adj z w → gap (standard G c) w) :
    (∑ i, d G (c i)) + d G x + d G y + d G z ≤ 3 * Fintype.card V := by
  have hw (w : V) : a G x w + a G y w + a G z w ≤ 1 + ind (gap (standard G c) w) := by
    have hp := zero_ind (gap (standard G c) w)
    by_cases ha : G.Adj x w
    · have hb : ¬ G.Adj y w := no_three G h hxy ha
      have hd : ¬ G.Adj z w := no_three G h hxz ha
      simp [a,ha,hb,hd,hp]
    · by_cases hb : G.Adj y w
      · by_cases hd : G.Adj z w
        · rw [yes (hn w hb hd)]; norm_num [a,ha,hb,hd]
        · simp [a,ha,hb,hd,hp]
      · rw [show a G x w = 0 by simp [a,ha], show a G y w = 0 by simp [a,hb]]
        linarith only [hp,a_le G z w]
  have he := sum_le_sum (s:=univ) fun w _ => hw w
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  have hs := sum_cycle G h c hc
  unfold d sz at *
  linarith only [he,hs]

/-- Local version of the minimum-degree criterion. -/
lemma exact_label (hsat : Saturated G)
    (hd : ∀ x y z, G.Adj x y → G.Adj x z → 3 * (Fintype.card V : ℝ) <
      (∑ i, d G (c i)) + d G x + d G y + d G z) :
    ∃ f : V → I, ∀ x y, G.Adj x y → link (f x) (f y) := by
  have hm (y : V) : ∃ i, standard G c i y := by
    let P (i : I) := ∃ w, standard G c i w ∧ G.Adj y w
    have hP : ∀ i j, link i j → P i → ¬P j := by
      rintro i j hij ⟨v,hv,hyv⟩ ⟨w,hw,hyw⟩
      exact (hd y _ _ hyv hyw).not_ge (eight G h c hc hij hv hw hyv hyw)
    obtain ⟨i,hi⟩ := cover P hP
    have hj (j : I) (hij : link i j) : G.Adj y (c j) := by
      by_cases he : y = c j
      · have h1 : standard G c j y := he.symm ▸ in_cell G _ c hc (fun _ => trivial) j
        exfalso
        have h2 : ∀ k, link j k → link i k := by
          intro k hk
          exact hi k ⟨c k,in_cell G _ c hc (fun _ => trivial) k,(cell_link G _ _ h1 hk).symm⟩
        have hr : ∀ i j, link i j → (∀ k, link j k → link i k) → False := by unfold link; decide
        exact hr i j hij h2
      by_contra hn
      obtain ⟨x,hxy,hxj⟩ := hsat y (c j) he hn
      apply (hd x y (c j) hxy.symm hxj.symm).not_ge
      apply eight' G h c hc hxy.symm hxj.symm
      rintro w hyw hjw ⟨k,hk⟩
      have hjk : link j k := cell_edge G h _ c _ w j k
        (in_cell G _ c hc (fun _ => trivial) j) hk hjw
      exact link_no_triangle _ _ _ hij (hi k ⟨w,hk,hyw⟩) hjk
    exact ⟨i,trivial,(hj _ ((alt _ _).mpr (.inl rfl))).symm,
      (hj _ ((alt _ _).mpr (.inr rfl))).symm⟩
  choose f hf using hm
  exact ⟨f,fun x y he => cell_edge G h _ c _ _ _ _ (hf x) (hf y) he⟩
end
end
end Erdos23.Pentagon

namespace Erdos23
open Pentagon
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The conjectured budget holds if the minimum degree exceeds `3N/8`. -/
theorem minimum_degree (n : ℕ) (hv : Fintype.card V = 5*n) (h : G.CliqueFree 3)
    (hd : ∀ x, 15*(n:ℝ)/8 < d G x) : CanDelete G (n^2) := by
  by_contra hn
  have hb := bad_of_not_canDelete G n hv h hn
  obtain ⟨c,_,hc⟩ := high_cycle G n hb (fun _ => True) (by simp [sz]; positivity)
    (fun x _ => (hd x).le)
  obtain ⟨H,hGH,hH,hsat⟩ := saturate G h
  have hs (x : V) := (hd x).trans_le (deg_mono G hGH x)
  have hh : ∀ i, H.Adj (c i) (c (i+1)) := fun i => le_iff_adj.mp hGH _ _ (hc i)
  obtain ⟨f,hf⟩ := exact_label H hH c hh hsat (by
    intro x y z _ _
    have he := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty fun i _ => hs (c i)
    rw [sum_const,card_univ,nsmul_eq_mul] at he
    rw [hv]
    push_cast
    norm_num [I] at he
    linarith only [he,hs x,hs y,hs z])
  exact hn (of_pentagon_map G n hv f (fun x y he => hf _ _ (le_iff_adj.mp hGH _ _ he)))

end Erdos23
