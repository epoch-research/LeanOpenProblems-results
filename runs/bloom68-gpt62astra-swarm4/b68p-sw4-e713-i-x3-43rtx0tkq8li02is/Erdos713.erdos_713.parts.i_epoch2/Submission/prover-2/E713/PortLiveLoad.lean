import Submission.E713.PortLiveWhole

/-! # Upper load of endpoint fibers

The entire fiber of a nonarc has one taboo, enlarged by the two endpoints.
For a far taboo label the possible second coordinates adjacent to it are in a
small common neighborhood. `sum_common_hereditary` handles exceptional first
coordinates of large codegree with that label.
-/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port.LiveProof
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem fiber_le {T k t B : ℕ} (hB : ∀ v, (nearF G v T).card ≤ B) (x y : V) :
    (fiber G T k t x y).card ≤ B*G.degree y := by
  classical
  let P := fiber G T k t x y
  have hP : P ⊆ Live G T k := filter_subset ..
  have h : P ⊆ P.filter fun p => p.1 ∈ G.neighborFinset y := fun p hp =>
    mem_filter.mpr ⟨hp,(G.mem_neighborFinset ..).mpr (ports_adj (mem_filter.mp hp).2.1).1⟩
  exact (card_le_card h).trans (fst_bound hB hP _)

theorem fiber_nonarc {T k t B : ℕ} (hB : ∀ v, (nearF G v T).card ≤ B)
    {u H : ℝ} (hu : 0 < u) (hk : 2*(M : ℝ)*(1+u) < k) (hH : 0 ≤ H)
    (hher : ∀ y w, (∑ a ∈ G.neighborFinset y, (C G a w : ℝ)) ≤ H)
    (x y : V) (hn : ¬Arc G x y) :
    ((fiber G T k t x y).card : ℝ) ≤ M*B*(2+t+H/u) := by
  classical
  let P := fiber G T k t x y
  have hP : P ⊆ Live G T k := filter_subset ..
  rcases P.eq_empty_or_nonempty with he|⟨p,hp⟩
  · change (P.card : ℝ) ≤ _; rw [he,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hxy,_⟩ := (mem_filter.mp (mem_filter.mp hp).2.2).2
  have hno : ¬∀ W : Finset V, W.card ≤ taboo → Nonempty (Whole (G := G) x y W) := fun h => hn ⟨hxy,h⟩
  push Not at hno
  obtain ⟨W,hW,hno⟩ := hno
  let U := insert x (insert y W)
  have hU : U.card ≤ M := by
    have h₁ := card_insert_le x (insert y W)
    have h₂ := card_insert_le y W
    dsimp only [U,M]; omega
  have hwU : W ⊆ U := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  let A (w : V) := (G.neighborFinset y).filter fun a => u < (C G a w : ℝ)
  let D (w : V) := if w ∈ close G t y then ∅ else matchCommon G y w
  let bad (w : V) := (P.filter fun p => p.1 ∈ ({w} : Finset V)) ∪
    (P.filter fun p => p.2 ∈ ({w} : Finset V)) ∪ (P.filter fun p => p.2 ∈ D w) ∪
    (P.filter fun p => p.1 ∈ A w)
  have hsub : P ⊆ U.biUnion bad := by
    rintro ⟨a,b⟩ h
    by_contra hh
    have hout (w : V) (hw : w ∈ U) : (a,b) ∉ bad w := fun hi => hh (mem_biUnion.mpr ⟨w,hw,hi⟩)
    have hc (w : V) (hw : w ∈ U) : a ≠ w ∧ b ≠ w ∧ b ∉ D w ∧ a ∉ A w := by
      simpa only [bad,mem_union,mem_filter,mem_singleton,h,true_and,not_or,and_assoc] using hout w hw
    obtain ⟨hl,hy,hx⟩ := mem_filter.mp h
    obtain ⟨_,z,hz,hxz⟩ := (mem_filter.mp hx).2
    obtain ⟨hya,hyb⟩ := ports_adj hy
    apply hno.false
    apply (whole_of_clear hu.le hk hl hy hz hxz hwU (by simp [U]) (by simp [U]) hU
      (fun ha => (hc _ ha).1 rfl) (fun hb => (hc _ hb).2.1 rfl) ?_).some
    intro w hw hn'
    refine ⟨fun hwb => (hc w hw).2.2.1 ?_,le_of_not_gt fun hC => (hc w hw).2.2.2 ?_⟩
    · simpa only [D,if_neg hn',mem_matchCommon] using And.intro hyb hwb
    · exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hya,hC⟩
  have hA (w : V) : ((A w).card : ℝ) ≤ H/u := by
    apply (le_div_iff₀ hu).mpr
    calc
      _ = ∑ _ ∈ A w, u := by simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ A w, (C G a w : ℝ) := sum_le_sum fun a ha => (mem_filter.mp ha).2.le
      _ ≤ ∑ a ∈ G.neighborFinset y, (C G a w : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ H := hher ..
  have hD (w : V) : (D w).card ≤ t := by
    dsimp only [D]; split_ifs with h
    · simp
    · exact C_le_of_not_close h
  have hbad (w : V) : ((bad w).card : ℝ) ≤ B*(2+t+H/u) := by
    have h₁ := fst_bound hB hP {w}
    have h₂ := snd_bound hB hP {w}
    have h₃ := (snd_bound hB hP (D w)).trans (Nat.mul_le_mul_left _ (hD w))
    have h₄ := fst_bound hB hP (A w)
    simp only [card_singleton,mul_one] at h₁ h₂
    have h : (bad w).card ≤ B + B + B*t + B*(A w).card :=
      (card_union_le ..).trans (add_le_add ((card_union_le ..).trans
        (add_le_add ((card_union_le ..).trans (add_le_add h₁ h₂)) h₃)) h₄)
    have hr : ((bad w).card : ℝ) ≤ B+B+(B:ℝ)*t+B*(A w).card := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg (α := ℝ) B)]
  have hc := (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ ∑ w ∈ U, ((bad w).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _ ∈ U, (B : ℝ)*(2+t+H/u) := sum_le_sum fun w _ => hbad w
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (by positivity)

theorem upper {T k t B : ℕ} (hB : ∀ v, (nearF G v T).card ≤ B)
    {L hi u : ℝ} (hu : 0 < u) (hk : 2*(M : ℝ)*(1+u) < k) (hL : 0 ≤ L) (hhi : 0 ≤ hi)
    (hher : HereditaryBound G L) (hd : ∀ v, (G.degree v : ℝ) ≤ hi) :
    (∑ q : V×V, ((fiber G T k t q.1 q.2).card : ℝ)) ≤
      (Fintype.card V : ℝ)^2*(M*B*(2+t+(L*(2*hi)*Real.sqrt (2*hi))/u)) + arcCount G*(B*hi) := by
  classical
  let e := (M:ℝ)*B*(2+t+(L*(2*hi)*Real.sqrt (2*hi))/u)
  calc
    _ ≤ ∑ q : V×V, (e + if Arc G q.1 q.2 then (B:ℝ)*hi else 0) := by
      apply sum_le_sum
      intro q _
      by_cases h : Arc G q.1 q.2
      · rw [if_pos h]
        have hh : ((fiber G T k t q.1 q.2).card : ℝ) ≤ B*(G.degree q.2 : ℝ) := by exact_mod_cast fiber_le hB q.1 q.2
        exact hh.trans ((mul_le_mul_of_nonneg_left (hd _) (by positivity)).trans
          (le_add_of_nonneg_left (by dsimp only [e]; positivity)))
      · rw [if_neg h,add_zero]
        exact fiber_nonarc hB hu hk (by positivity) (sum_common_hereditary G hL hher hd) _ _ h
    _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [arcCount,e,nsmul_eq_mul,sq]

end E713.Port.LiveProof
