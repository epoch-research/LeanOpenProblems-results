import Submission.ClustersDefs
import Submission.ReservePool
import Submission.ReserveRounding

/-! Reserve intercluster edges outside a large set of eligible vertices. -/
namespace EG
namespace ReserveAux

/-- The saturated vertices cost at most a quarter of `t`, and four times the
rounding loss costs at most another quarter. -/
private lemma size_budget {q t s h a : ℕ} (hq : 2^120 ≤ q) (hs : q^100 ≤ 10*t)
    (hsplit : h + s = t) (hsat : h * q^40 ≤ 2 * (q^20 * (20*t)))
    (hround : s ≤ 4*a + 4*(q^20+1)) : t ≤ 8*a := by
  have hqpos : 0 < q := by omega
  have hlarge : 320 ≤ q^20 := (show 320 ≤ q by omega).trans (Nat.le_self_pow (by decide) q)
  have hL : 160*q^20 ≤ q^40 := by
    calc
      _ ≤ q^20*q^20 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hheavy : 4*h ≤ t := by
    apply Nat.le_of_mul_le_mul_right (c := 40*q^20) _ (by positivity)
    calc
      _ = h*(160*q^20) := by ring
      _ ≤ h*q^40 := Nat.mul_le_mul_left _ hL
      _ ≤ 2 * (q^20 * (20*t)) := hsat
      _ = _ := by ring
  have hcost : 160*(q^20+1) ≤ 10*t := by
    calc
      _ ≤ 320*q^20 := by omega
      _ ≤ q*q^20 := Nat.mul_le_mul_right _ (by omega)
      _ = q^21 := by ring
      _ ≤ q^100 := Nat.pow_le_pow_right hqpos (by decide)
      _ ≤ _ := hs
  omega

/-- Round the pool's incidence weights on the eligible vertices. For a key
outside the finite color square its fiber is empty, so no constraint is needed. -/
private lemma chooseVertices {E B : ES} {U : VS} {c : ℕ → ℕ} {q : ℕ} (hq : 2^120 ≤ q)
    (hs : q^100 ≤ 10*U.card) (hc : ∀ x ∈ U, c x < q^10) (hB : B ⊆ source E U c)
    (hcap : ∀ p, (fiber B c p).card ≤ 20*U.card) :
    ∃ A ⊆ eligible B U (q^40), U.card ≤ 8*A.card ∧
      ∀ p, 2 * (∑ x ∈ A, degree (fiber B c p) x) ≤ (fiber B c p).card := by
  let P := grid (q^10)
  let S := eligible B U (q^40)
  have hP : P.card = q^20 := by simp [P, grid, ← pow_add]
  obtain ⟨A, hA, hr, hw⟩ := roundQuarter S P (fun p => degree (fiber B c p))
  have htot : B.card ≤ P.card * (20*U.card) := card_pool_le hB hc hcap
  rw [hP] at htot hr
  have hS : S ⊆ U := Finset.filter_subset _ _
  refine ⟨A, hA, size_budget hq hs (Finset.card_sdiff_add_card_eq_card hS)
    ((saturated_bound B U (q^40)).trans (Nat.mul_le_mul_left 2 htot)) hr, ?_⟩
  intro p
  by_cases hp : p ∈ P
  · have h := hw p hp
    have h' := sum_degree_le (fiber B c p) S
    omega
  · have hempty : fiber B c p = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      obtain ⟨heB, hk⟩ := Finset.mem_filter.mp he
      have heU := (Finset.mem_filter.mp (Finset.mem_filter.mp (hB heB)).1).2
      apply hp
      rw [← hk]
      exact key_mem_grid hc heU.1 heU.2
    simp [hempty, degree]

end ReserveAux

open ReserveAux in
/-- A bounded-degree reserve on `U \ A` matching every pair of distinct colors
inside `A`, up to the threshold `10 * U.card`. -/
theorem reserve {E : ES} {T U : VS} {q : ℕ} (hq : 2^120 ≤ q) (hu : U ⊆ T) (hon : On E T)
    (hs : q^100 ≤ 10*U.card) (c : ℕ → ℕ) (hc : ∀ x ∈ U, c x < q^10) :
    ∃ (A : VS) (F : ES), A ⊆ U ∧ U.card ≤ 8*A.card ∧ F ⊆ ind E (U \ A) ∧
      (∀ x ∈ U, (nb F U x).card ≤ q^40) ∧ (∀ i j, i ≠ j →
        min (10*U.card) ((pairE E A c i j).card) ≤ (pairE F (U \ A) c i j).card) := by
  obtain ⟨B, hB, hdeg, hcap, hmax⟩ := maxPool E U c (q^40) (20*U.card)
  obtain ⟨A, hA, hsize, hload⟩ := chooseVertices hq hs hc hB hcap
  have hAU : A ⊆ U := hA.trans (Finset.filter_subset _ _)
  have hBU : B ⊆ ind E U := hB.trans (Finset.filter_subset _ _)
  let C := U \ A
  have hFB : ind B C ⊆ B := Finset.filter_subset _ _
  have hBE : B ⊆ E := hBU.trans (Finset.filter_subset _ _)
  have honB : On B T := hon.mono hBE (fun _ hx => hx)
  refine ⟨A, ind B C, hAU, hsize, Finset.filter_subset_filter _ hBE, ?_, ?_⟩
  · intro x _
    have hsub : nb (ind B C) U x ⊆ nb B T x := fun _ hy =>
      Finset.mem_filter.mpr ⟨hu (Finset.mem_filter.mp hy).1, hFB (Finset.mem_filter.mp hy).2⟩
    exact (Finset.card_le_card hsub).trans ((card_nb_eq_degree honB x).le.trans (hdeg x))
  intro i j hij
  rw [pairE_ind]
  let p := ed i j
  let Q := fiber B c p
  change min (10*U.card) (pairE E A c i j).card ≤ (ind Q C).card
  have hends (e : Edge) (he : e ∈ Q) : e.1 ∈ U ∧ e.2 ∈ U :=
    (Finset.mem_filter.mp (hBU (Finset.mem_filter.mp he).1)).2
  have hdel : (Q \ ind Q C).card ≤ ∑ x ∈ A, degree Q x := loss_bound A hends
  have hhalf : 2 * (∑ x ∈ A, degree Q x) ≤ Q.card := hload p
  have hsplit := Finset.card_sdiff_add_card_eq_card (show ind Q C ⊆ Q from Finset.filter_subset _ _)
  by_cases hfull : 20*U.card ≤ Q.card
  · -- At capacity, at least `10*t` edges survive.
    exact (min_le_left _ _).trans (by omega)
  · -- Below capacity, maximality puts every internal edge in the deleted part.
    have hsub : pairE E A c i j ⊆ Q \ ind Q C := by
      intro e he
      obtain ⟨heA, hk⟩ := Finset.mem_filter.mp he
      obtain ⟨heE, h₁, h₂⟩ := Finset.mem_filter.mp heA
      have hs₁ := (Finset.mem_filter.mp (hA h₁)).2
      have hs₂ := (Finset.mem_filter.mp (hA h₂)).2
      have hav : e ∈ source E U c := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨heE, hAU h₁, hAU h₂⟩, different_of_key hk hij⟩
      have hkey : key c e = p := hk
      have heB := hmax e hav hs₁ hs₂ (by rw [hkey]; exact lt_of_not_ge hfull)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨heB, hkey⟩, ?_⟩
      intro hkeep
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hkeep).2.1).2 h₁
    have hcount := Finset.card_le_card hsub
    exact (min_le_right _ _).trans (by omega)

end EG
