import Submission.Normalize

/-!
# A triangular grid for the new row of a product pattern

We test the level just past all the indices of the anchor. Every product
contributing to the shift is then active, and the multiplier of the new
entry is already determined by the earlier choices. The positive powers
in the active directions also supply the congruences for the CRT step.
-/

namespace Erdos172.Tri
open Grid Finset

variable {n C : ℕ}

/-- Realize a list of allowed summands by a grid vector supported on
coordinates active at one level. `x₀` indexes the color of the anchor. -/
private lemma query {A : Finset ℕ} (hA : A ⊆ range n) {c : ℕ} (hp : 0 < c) (hc : c ≤ C)
    {T : Finset (Finset ℕ)} (hne : T.Nonempty) (hT : ∀ B ∈ T, Allowed n A B)
    {d : Finset ℕ → ℕ} (hd : ∀ B ∈ T, d B ≤ C) :
    ∃ i < n, ∃ x₀ : Dir n C, x₀.A = A ∧ x₀.c = c ∧ A ⊆ range i ∧
      ∃ v ∈ shifts n C, (∀ x, weight i x = 0 → v x = 0) ∧
        ∀ (g : Dir n C → ℤ) (G : Finset ℕ → ℤ),
          (∀ x, x.A = A → x.c = c → g x = G x.B) →
          ∑ x, v x * g x = ∑ B ∈ T, (d B:ℤ) * G B := by
  classical
  let i := A.sup Nat.succ
  have hai : A ⊆ range i := fun _ ha ↦ mem_range.mpr (le_sup (f := Nat.succ) ha)
  have ahead (B : Finset ℕ) (hb : B ∈ T) : ∃ b ∈ B, i ≤ b := by
    have hpos : 0 < B.card := by have := (hT B hb).2.1; omega
    obtain ⟨b, h⟩ := card_pos.mp hpos
    exact ⟨b, h, Finset.sup_le (fun a ha ↦ (hT B hb).2.2 a ha b h)⟩
  obtain ⟨B₀, h₀⟩ := hne
  obtain ⟨b, hb, hib⟩ := ahead B₀ h₀
  have hi : i < n := hib.trans_lt (mem_range.mp ((hT _ h₀).1 hb))
  let P (x : Dir n C) := x.A = A ∧ x.c = c ∧ x.B ∈ T
  let v (x : Dir n C) : ℤ := if P x then (d x.B:ℤ) else 0
  refine ⟨i, hi, ⟨A,B₀,c,hA,hT _ h₀,hp,hc⟩, rfl, rfl, hai, v, ?_, ?_, ?_⟩
  · refine Fintype.mem_piFinset.mpr fun x ↦ ?_
    by_cases h : P x
    · exact mem_image.mpr ⟨d x.B, mem_range.mpr (Nat.lt_succ_of_le (hd _ h.2.2)),
        (if_pos h).symm⟩
    · exact mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos C), by simp [v, h]⟩
  · exact fun x hx ↦ if_neg (fun h : P x ↦ (active i x).mpr (ahead _ h.2.2) hx)
  · intro g G hg
    calc
      _ = ∑ x ∈ univ.filter P, v x * g x := by
        symm
        refine sum_subset (filter_subset _ _) fun x h h' ↦ ?_
        have hx : ¬ P x := fun hx ↦ h' (mem_filter.mpr ⟨h,hx⟩)
        simp [v,hx]
      _ = _ := by
        refine sum_bij (fun x _ ↦ x.B) (fun _ hx ↦ (mem_filter.mp hx).2.2.2) ?_ ?_ ?_
        · intro x hx y hy he
          have px := (mem_filter.mp hx).2
          have py := (mem_filter.mp hy).2
          exact Dir.ext (px.1.trans py.1.symm) he (px.2.1.trans py.2.1.symm)
        · intro B hb
          exact ⟨⟨A,B,c,hA,hT _ hb,hp,hc⟩, mem_filter.mpr ⟨mem_univ _,rfl,rfl,hb⟩,rfl⟩
        · intro x hx
          have px := (mem_filter.mp hx).2
          simp only [v, if_pos px, hg x px.1 px.2.1]

/-- Polynomial degree bound in any one block of labels. -/
private lemma low_direction (x : Dir n C) (s : ℤ) (m : Lab → ℕ → ℕ)
    (hm : ∀ i < n, Low 1 (fun u ↦ (m u i:ℤ))) :
    Low (n*n) (fun u ↦ s * scale n weight (m u) x) := by
  have h (i : ℕ) (hi : i ∈ range n) : Low n (fun u ↦ (m u i:ℤ) ^ weight i x) := by
    refine Low.mono ?_ (weight_le i x)
    simpa only [card_range, mul_one, prod_const] using
      Low.prod (range (weight i x)) (fun _ u ↦ (m u i:ℤ)) (fun _ _ ↦ hm i (mem_range.mp hi))
  simpa only [scale, zero_add, card_range] using
    (Low.const (d := 0) s).mul (Low.prod (range n) (fun i u ↦ (m u i:ℤ) ^ weight i x) h)

/-- For each anchor, color the position multiplied by its known prefix product.
The truncation makes this a prefix-dependent table even on unused entries. -/
private def score {K : Type} (χ : ℤ → K) (D i : ℕ) (y : ℕ → ℤ) (z : ℤ)
    (x : Dir n C) : K := χ (coeff y (x.A ∩ range i) x.c * ((D:ℤ) * z))

/-- Each coordinate in the shift is normalized by its anchor product.
Multiplying a grid comparison back out recovers the required sum. -/
private lemma force_next {K : Type} (χ : ℤ → K) (D : ℕ) (y : ℕ → ℤ) (z : ℤ)
    (F G : Dir n C → ℤ)
    (hn : ∀ x, coeff y x.A x.c * (D:ℤ) * (F x * G x) = ∏ b ∈ x.B, y b)
    (hw : ∀ i < n, ∀ v ∈ shifts n C, (∀ x, weight i x = 0 → v x = 0) →
      score (n:=n) (C:=C) χ D i y z = score χ D i y (z + ∑ x, F x * (v x * G x))) :
    Next n C χ y ((D:ℤ) * z) := by
  intro A hA c hp hc T hT d hd
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨i, hi, x₀, h₁, h₂, hai, v, hv, hx, hsum⟩ := query hA hp hc hne hT hd
  let a := coeff y A c
  have he : a * (D:ℤ) * (∑ x, F x * (v x * G x)) = ∑ B ∈ T, coeff y B (d B) := by
    rw [mul_sum]
    calc
      _ = ∑ x, v x * (a * (D:ℤ) * (F x * G x)) := sum_congr rfl fun x _ ↦ by ring
      _ = _ := hsum _ (fun B ↦ ∏ b ∈ B, y b) (by
        intro x hA' hc'
        simpa only [hA',hc'] using hn x)
  have h := congrFun (hw i hi v hv hx) x₀
  simp only [score, h₁, h₂, inter_eq_left.mpr hai] at h
  refine Eq.trans (congrArg χ ?_) h.symm
  rw [← he]
  unfold a
  ring

/-- The earlier entries of a rescaled tuple are known from the earlier
label blocks alone. -/
private lemma old_same (D : ℕ) (k : ℕ → ℕ) (t m : Lab → ℕ → ℕ)
    (ht : ∀ u v i, u i = v i → t u i = t v i)
    (hm : ∀ i < n, ∀ u v, Same i u v → m u i = m v i)
    {i : ℕ} (hi : i < n) {u v : Lab} (huv : Same i u v) {j : ℕ} (hj : j < i) :
    pattern D (grow k (t u)) (m u) j = pattern D (grow k (t v)) (m v) j := by
  have he (l : ℕ) (hl : l ∈ range (j+1)) : l < i := (mem_range.mp hl).trans_le hj
  have ht' : run (t u) j = run (t v) j :=
    prod_congr rfl (fun l hl ↦ ht u v l (huv l (he l hl)))
  have hm' : run (m u) j = run (m v) j :=
    prod_congr rfl (fun l hl ↦ hm l ((he l hl).trans hi) u v (huv.mono (he l hl).le))
  simp only [pattern, grow, ht', hm']

/-- Choose a single finite box with bounded rescalings. For any required
modulus and bound on the old scalar coefficients, a sufficiently divisible
common factor `D` then makes the desired test a `Cube.Window`. -/
theorem product_grid (n C : ℕ) (K : Type) [Fintype K] [Nonempty K] :
    ∃ (box : Finset Lab) (_ : box.Nonempty) (t : Lab → ℕ → ℕ) (R : ℕ),
      0 < R ∧ (∀ u i, i < n → 0 < t u i ∧ t u i ≤ R) ∧
      ∀ (L H : ℕ), 0 < L → 0 < H → ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ D : ℕ, 0 < D → D₀ ∣ D → ∀ k : ℕ → ℕ, (∀ i < n, 0 < k i ∧ k i ≤ H) →
      ∀ χ : ℤ → K, Cube.Window n L box (fun u m q ↦
        Next n C χ (pattern D (grow k (t u)) m)
          ((D:ℤ) * (((∏ i ∈ range n, m i) : ℕ) * (q:ℤ)))) := by
  classical
  obtain ⟨box, hb, t, R, hR, hp, ht, hloc, hgrid⟩ :=
    grid n (n*n) (Dir n C) (Dir n C → K) weight inactive (shifts n C)
  refine ⟨box, hb, t, R, hR, fun u i hi ↦ ⟨hp u i, ht u i hi⟩, ?_⟩
  intro L H hL hH
  obtain ⟨D₀, hD₀, hnorm⟩ := normalize n C L H hL hH
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD hd k hk χ m hlow hfix
  obtain ⟨s, hs, he⟩ := hnorm D hD hd k hk
  let F (x : Dir n C) (u : Lab) := s x * scale n weight (m u) x
  obtain ⟨U, hU, hmod, hwin⟩ := hgrid F (fun x ↦ low_direction x (s x) m hlow)
  refine ⟨U, fun u _ ↦ hU _ (fun x _ ↦ dvd_mul_of_dvd_left (hs x) _) u, ?_, ?_⟩
  · -- Inactive terms are already fixed; active terms all contain `m u i`.
    intro i hi u _ v _ huv
    refine hmod i hi u v huv (m u i:ℤ) ?_ ?_
    · intro x hx a ha
      refine congrArg (s x * ·) (prod_congr rfl ?_)
      intro j hj
      by_cases hji : j < i
      · rw [hfix j (mem_range.mp hj) u a (ha.mono hji.le)]
      · rw [inactive i j (not_lt.mp hji) x hx, pow_zero, pow_zero]
    · intro x hx a ha
      rw [hfix i hi u a ha]
      exact dvd_mul_of_dvd_right ((dvd_pow_self _ hx).trans
        (dvd_prod_of_mem (fun j ↦ (m a j:ℤ) ^ weight j x) (mem_range.mpr hi))) _
  · intro z
    let y (u : Lab) := pattern D (grow k (t u)) (m u)
    let f (i : ℕ) (u : Lab) (r : ℤ) := score (n:=n) (C:=C) χ D i (y u) (z+r)
    have hf (i) (hi : i < n) (u v) (huv : Same i u v) : f i u = f i v := by
      funext r x
      have hprod : ∏ j ∈ x.A ∩ range i, y u j = ∏ j ∈ x.A ∩ range i, y v j :=
        prod_congr rfl fun _ hj ↦ old_same D k t m hloc hfix hi huv (mem_range.mp (mem_inter.mp hj).2)
      simp only [f, score, coeff, hprod]
    obtain ⟨u, hu, hw⟩ := hwin f hf
    refine ⟨u, hu, ?_⟩
    intro q hq
    rw [hq]
    refine force_next χ D (y u) (z + U u) (fun x ↦ F x u) (scale n weight (t u))
      (fun x ↦ he x (t u) (m u)) ?_
    intro i hi v hv hwv
    simpa only [f, add_assoc] using hw i hi v hv hwv

end Erdos172.Tri
