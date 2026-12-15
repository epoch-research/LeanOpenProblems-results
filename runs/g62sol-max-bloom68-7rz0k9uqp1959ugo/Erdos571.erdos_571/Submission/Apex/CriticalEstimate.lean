import Submission.Apex.TransferInterfaces

/-! From the finite shrub layout to critical-path bounds in a degree window. -/

namespace Apex

open Finset SimpleGraph Erdos571Rooted
open scoped Classical

set_option autoImplicit false

/-- The three shrubs can be extracted in order, preserving a common left
reservoir and reserving the pivot and all vertices of each earlier shrub. -/
theorem badEmbedding_of_shrubAssembly {V : Type*} [Fintype V]
    {F : SimpleGraph V} {χ : ProperColoring F} {k j a : ℕ}
    (hAs : ShrubAssembly F χ k j) (hj : 0 < j) (hjk : j + 1 ≤ k + 1) (ha : 0 < a) :
    BadEmbedding F χ k j a := by
  classical
  obtain ⟨s, N, Wmax, hN, assemble⟩ := hAs
  let t := j + 1
  let iB := (k + 1) % t + 1
  let h := (2 * (2 * a)) * (k + 1) * (s - 1) + 1
  let q (i : ℕ) := (2 * (2 * a)) * Fintype.card (Pruning h s i)
  let b := max (Site.size s iB) (Site.size s 1)
  let Q := max 1 (max (q iB) (q 1))
  let T₀ := max (Shrub.threshold h iB) (Shrub.threshold h 1)
  -- The factory sees at most two prior shrubs and the pivot. The separate
  -- budget Wmax comes from the layout and is for the interior-avoidance oracle.
  let M := (2 * a) * (t * (1 + 2 * b) + T₀)
  let need (z : ℕ) : ℕ := Nat.rec N (fun _ n ↦ Q * (n + b)) z
  have hQ : 0 < Q := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hneed (z : ℕ) : 0 < need z := by
    induction z with
    | zero => exact hN
    | succ z ih => exact Nat.mul_pos hQ (Nat.add_pos_left ih b)
  have depth_bounds (i : ℕ) (hi : i = iB ∨ i = 1) :
      0 < i ∧ i ≤ t ∧ Site.size s i ≤ b ∧ q i ≤ Q ∧ Shrub.threshold h i ≤ T₀ := by
    rcases hi with rfl | rfl
    · exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt _ (Nat.succ_pos j)),
        le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), le_max_left _ _⟩
    · exact ⟨Nat.zero_lt_one, Nat.le_succ_of_le (Nat.succ_le_of_lt hj),
        le_max_right _ _, (le_max_right _ _).trans (le_max_right _ _), le_max_right _ _⟩
  refine ⟨a * need 3, M, Wmax, ?_⟩
  intro W _ G _ Δ hΔ hD hdegree w X Y R hX hsize hY hmin hpack
  have extract (i z : ℕ) (hi : i = iB ∨ i = 1) (U Z : Finset W)
      (hUX : U ⊆ X) (hU : need (z + 1) ≤ U.card) (hZ : Z.card ≤ 2 * b)
      (hdis : Disjoint U (insert w Z)) :
      ∃ S : Shrub G s i, ∃ U' : Finset W, Disjoint S.used (insert w Z) ∧ U' ⊆ U ∧
        Disjoint U' (insert w (S.used ∪ Z)) ∧ need z ≤ U'.card ∧
        ∀ u x, x ∈ U' → R x (S.leaf u) := by
    obtain ⟨hi₀, hit, hib, hiQ, hiT⟩ := depth_bounds i hi
    have hwide : (2 * (2 * a)) * i * (s - 1) < h :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hit.trans hjk))).trans_lt (Nat.lt_succ_self _)
    have hZ' : (insert w Z).card ≤ 1 + 2 * b :=
      (card_insert_le w Z).trans (by simpa only [Nat.add_comm 1] using Nat.add_le_add_right hZ 1)
    have hM : (2 * a) * (t * (insert w Z).card + Shrub.threshold h i) ≤ M :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hZ') hiT)
    obtain ⟨S, U', hS, hsub, hdisS, hthin, hrel⟩ :=
      Shrub.exists_of_dense_bad_relation (j := t) (h := h) (s := s) (C := a) (M := M)
        hΔ hdegree hi₀ hit hwide U Y (insert w Z) (card_pos.mp ((hneed (z + 1)).trans_le hU))
        hY hdis R (fun x hx ↦ hmin x (hUX hx)) (fun x _ y _ hxy ↦ by
          obtain ⟨P, hP, hp, _⟩ := hpack x y hxy
          exact ⟨P, hP, hp⟩) hM
    have hremain : need z ≤ U'.card := by
      apply Nat.le_of_add_le_add_right (b := b)
      apply Nat.le_of_mul_le_mul_left _ hQ
      calc
        Q * (need z + b) = need (z + 1) := rfl
        _ ≤ U.card := hU
        _ ≤ q i * (U'.card + Site.size s i) := hthin
        _ ≤ Q * (U'.card + b) := Nat.mul_le_mul hiQ (Nat.add_le_add_left hib _)
    refine ⟨S, U', hS, hsub, ?_, hremain, fun u x hx ↦ (hrel u).2 x hx⟩
    rw [← union_insert]
    exact disjoint_union_right.mpr ⟨hdisS, hdis.mono_left hsub⟩
  have hw : w ∉ X := fun hw ↦ G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (hX hw))
  have hsize₀ : need 3 ≤ X.card := Nat.le_of_mul_le_mul_left (hD.trans hsize) ha
  obtain ⟨TB, X₁, hsepB, hsubB, hdis₁, hsize₁, hrelB⟩ :=
    extract iB 2 (Or.inl rfl) X ∅ Subset.rfl hsize₀ (by simp) (by simp [hw])
  rw [union_empty] at hdis₁
  have hcardB : TB.used.card ≤ b := TB.card_used.trans_le (le_max_left _ _)
  obtain ⟨TA, X₂, hsepA, hsubA, hdis₂, hsize₂, hrelA⟩ :=
    extract 1 1 (Or.inr rfl) X₁ TB.used hsubB hsize₁
      (hcardB.trans (by rw [two_mul]; exact Nat.le_add_right b b)) hdis₁
  have hcardBA : (TA.used ∪ TB.used).card ≤ 2 * b := calc
    _ ≤ TA.used.card + TB.used.card := card_union_le _ _
    _ ≤ b + b := Nat.add_le_add (TA.card_used.trans_le (le_max_right _ _)) hcardB
    _ = _ := (two_mul b).symm
  obtain ⟨TJ, X₃, hsepJ, hsubJ, hdis₃, hsize₃, hrelJ⟩ :=
    extract 1 0 (Or.inr rfl) X₂ (TA.used ∪ TB.used) (hsubA.trans hsubB) hsize₂ hcardBA hdis₂
  refine assemble G w X₃ R TB TA TJ hsize₃
    (fun x hx ↦ (G.mem_neighborFinset w x).mp (hX (hsubB (hsubA (hsubJ hx)))))
    (by simpa using hsepB) hsepA hsepJ hdis₃
    (fun u x hx ↦ hrelB u x (hsubA (hsubJ hx))) (fun u x hx ↦ hrelA u x (hsubJ hx)) hrelJ ?_
  intro x y hxy W₀ hW₀
  obtain ⟨P, _, hP, havoid⟩ := hpack x y hxy
  obtain ⟨p, hp, hd⟩ := havoid W₀ hW₀
  exact ⟨p, (hP p hp).1, (hP p hp).2, hd⟩

/-- Splitting off the pivot is cardinality preserving on positive-length paths. -/
private theorem criticalPaths_as_triples {W : Type*} [Fintype W] (G : SimpleGraph W)
    (Good : ℕ → W → List W → Prop) (j cut : ℕ) :
    ∃ P : Finset (W × W × List W), P.card = (criticalPaths G Good (j + 1) cut).card ∧
      ∀ p ∈ P, CriticalFamily.Admissible G Good (j + 1) p.1 (p.2.1 :: p.2.2) ∧
        cut < (CriticalFamily.fibre (CriticalFamily.Admissible G Good) (j + 1)
          p.1 (p.2.2.getLastD p.2.1)).card := by
  classical
  let A := criticalPaths G Good (j + 1) cut
  let split (p : W × List W) : W × W × List W := (p.1, p.2.headD p.1, p.2.tail)
  let join (p : W × W × List W) : W × List W := (p.1, p.2.1 :: p.2.2)
  have hjoin (p : W × List W) (hp : p ∈ A) : join (split p) = p := by
    obtain ⟨x, q⟩ := p
    have hlen := (mem_criticalPaths.mp hp).1.1.length_eq
    cases q with
    | nil => simp at hlen
    | cons w q => rfl
  refine ⟨A.image split, card_image_of_injOn ?_, ?_⟩
  · intro p hp q hq e
    exact (hjoin p hp).symm.trans ((congrArg join e).trans (hjoin q hq))
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    have hm : join (split q) ∈ A := ((hjoin q hq).symm ▸ hq)
    simpa only [join, List.getLastD_cons] using (mem_criticalPaths.mp hm)

/-- A surplus of critical paths produces a dense relation and hence a copy
of the enlarged graph. Only a maximum-degree bound on the host is needed. -/
theorem criticalEstimate_of_badEmbedding {V : Type*} [Fintype V]
    {F : SimpleGraph V} {χ : ProperColoring F} {k : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (hBad : ∀ j a : ℕ, 0 < j → j + 1 ≤ k + 1 → 0 < a → BadEmbedding F χ k j a) :
    CriticalEstimate (BalanceEnlarged F χ k) (k + 1) K := by
  classical
  intro t ht htL B hB ε hε
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = j + 1 := ⟨t - 1, by omega⟩
  have hj : 0 < j := by omega
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let C := ⌈2 * K ^ (j + 1) / ε⌉₊
  have hC : 0 < C := Nat.ceil_pos.mpr (by positivity)
  have hCE : 2 * K ^ (j + 1) ≤ (C : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  let a := 2 * (C * B)
  have ha : 0 < a := Nat.mul_pos (by decide) (Nat.mul_pos hC hB)
  obtain ⟨D, M, Wmax, embed⟩ := hBad j a hj htL ha
  let cut := max M (Wmax * j * B ^ 2)
  let d₀ := max (max 1 (D : ℝ)) (2 / ε)
  have hd₀ : (1 : ℝ) ≤ d₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨cut, d₀, zero_lt_one.trans_le hd₀, ?_⟩
  intro W _ _ G _ hfree d hd hdegree Good hcap
  have hd1 : 1 ≤ d := hd₀.trans hd
  have hdpos : 0 < d := zero_lt_one.trans_le hd1
  have hdK : d ≤ K * d := le_mul_of_one_le_left hdpos.le hK
  let Δ := ⌊K * d⌋₊
  have hΔ : 0 < Δ := by
    change 1 ≤ ⌊K * d⌋₊
    exact Nat.le_floor (by simpa using hd1.trans hdK)
  have hD : D ≤ Δ := Nat.le_floor
    ((le_max_right 1 (D : ℝ)).trans ((le_max_left _ _).trans (hd.trans hdK)))
  have hdeg (v : W) : G.degree v ≤ Δ := Nat.le_floor (hdegree v)
  let m := ⌊ε * d ^ (j + 1)⌋₊
  have hm2 : 2 ≤ ε * d ^ (j + 1) := calc
    _ ≤ d * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hd)
    _ = ε * d := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hd1 (Nat.succ_ne_zero _)) hε.le
  have hm_upper : (m : ℝ) ≤ ε * d ^ (j + 1) := Nat.floor_le (by positivity)
  have hm_lower : ε * d ^ (j + 1) ≤ 2 * (m : ℝ) := by
    have hlt : ε * d ^ (j + 1) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hm2, hlt]
  have hscale : Δ ^ (j + 1) ≤ C * m := by
    have hscaled : 2 * (K ^ (j + 1) * d ^ (j + 1)) ≤ 2 * ((C : ℝ) * (m : ℝ)) := calc
      _ = (2 * K ^ (j + 1)) * d ^ (j + 1) := (mul_assoc ..).symm
      _ ≤ ((C : ℝ) * ε) * d ^ (j + 1) := mul_le_mul_of_nonneg_right hCE (by positivity)
      _ = (C : ℝ) * (ε * d ^ (j + 1)) := mul_assoc ..
      _ ≤ (C : ℝ) * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hm_lower (Nat.cast_nonneg _)
      _ = _ := by ring
    have hreal : (Δ : ℝ) ^ (j + 1) ≤ (C : ℝ) * (m : ℝ) := calc
      _ ≤ (K * d) ^ (j + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = K ^ (j + 1) * d ^ (j + 1) := mul_pow ..
      _ ≤ _ := le_of_mul_le_mul_left hscaled (by norm_num)
    exact_mod_cast hreal
  by_contra! hmany
  obtain ⟨P, hcard, hcritical⟩ := criticalPaths_as_triples G Good j cut
  have hmass_real : (Fintype.card W : ℝ) * (m : ℝ) ≤ (P.card : ℝ) := calc
    _ ≤ (Fintype.card W : ℝ) * (ε * d ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left hm_upper (Nat.cast_nonneg _)
    _ = ε * (Fintype.card W : ℝ) * d ^ (j + 1) := by ring
    _ ≤ _ := by rw [hcard]; exact hmany.le
  have hmass : Fintype.card W * m ≤ P.card := by exact_mod_cast hmass_real
  have hm_pos : 0 < m := by
    change 1 ≤ ⌊ε * d ^ (j + 1)⌋₊
    exact Nat.le_floor (by simpa using (by norm_num : (1 : ℝ) ≤ 2).trans hm2)
  have hP : P.Nonempty := card_pos.mp ((Nat.mul_pos Fintype.card_pos hm_pos).trans_le hmass)
  obtain ⟨w, X, Y, R, hX, hsize, hY, hmin, hpack⟩ :=
    BadRelation.exists_of_many_critical hj hΔ hdeg hcap P hP hcritical hmass hscale
      (le_max_left _ _) (le_max_right _ _)
  exact hfree (embed G Δ hΔ hD hdeg w X Y R hX hsize hY hmin hpack)

end Apex
