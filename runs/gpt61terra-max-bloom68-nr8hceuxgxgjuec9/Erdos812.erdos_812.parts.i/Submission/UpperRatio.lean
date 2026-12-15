import Submission.NewProfileAverage
import Submission.StrongAdditive
import Submission.Exponential

/-!
# An upper bound for consecutive diagonal graph Ramsey numbers

These estimates run in the **opposite** direction to Erdős 812.  They do not
establish a uniform lower gap.  The strategy counts the vertices with few
blue incidences to a red top clique and bounds the remaining incidences by
Ramsey's theorem.  The cutoff 1/64 is deliberately much less sharp than the
one in the accompanying combinatorial note.
-/

open Combinatorics Erdos812Gap Erdos812StrongAdditive Erdos812NewProfile
open scoped BigOperators

namespace Erdos812UpperRatio

/-- A weighted-binomial estimate; the numerical base is chosen for easy
comparison with the exponential lower bound for the diagonal Ramsey numbers. -/
theorem choose_sixtyfive (k : ℕ) : Nat.choose (65 * k) k ≤ 256 ^ k := by
  have hk : k ∈ Finset.range (65 * k + 1) := by
    simp only [Finset.mem_range]
    omega
  have hterm : Nat.choose (65 * k) k * 64 ^ (64 * k) ≤ 65 ^ (65 * k) := by
    have hle := Finset.single_le_sum
      (s := Finset.range (65 * k + 1))
      (f := fun i : ℕ => (1 : ℕ) ^ i * 64 ^ (65 * k - i) * Nat.choose (65 * k) i)
      (fun _ _ => Nat.zero_le _) hk
    calc
      Nat.choose (65 * k) k * 64 ^ (64 * k) =
          (1 : ℕ) ^ k * 64 ^ (65 * k - k) * Nat.choose (65 * k) k := by
            have he : 65 * k - k = 64 * k := by omega
            rw [he]
            simp only [one_pow, one_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ Finset.range (65 * k + 1),
          (1 : ℕ) ^ i * 64 ^ (65 * k - i) * Nat.choose (65 * k) i := hle
      _ = (1 + 64 : ℕ) ^ (65 * k) := (add_pow 1 64 (65 * k)).symm
      _ = 65 ^ (65 * k) := by norm_num
  have hb : (65 : ℕ) ^ 65 ≤ 256 * 64 ^ 64 := by norm_num
  have hpow : 65 ^ (65 * k) ≤ 256 ^ k * 64 ^ (64 * k) := by
    calc
      65 ^ (65 * k) = (65 ^ 65) ^ k := by rw [pow_mul]
      _ ≤ (256 * 64 ^ 64) ^ k := Nat.pow_le_pow_left hb k
      _ = 256 ^ k * 64 ^ (64 * k) := by rw [mul_pow, pow_mul]
  exact Nat.le_of_mul_le_mul_right (hterm.trans hpow) (by positivity)

/-- All small binomial coefficients in a row of length at most `64*k` have
a common exponential bound. -/
theorem choose_small (n i k : ℕ) (hi : i ≤ k) (hn : n ≤ 64 * k) :
    Nat.choose n i ≤ 256 ^ k := by
  calc
    Nat.choose n i ≤ Nat.choose (64 * k + i) i :=
      Nat.choose_le_choose i (by omega)
    _ = Nat.choose (64 * k + i) (64 * k) :=
      (Nat.choose_symm_add (a := 64 * k) (b := i)).symm
    _ ≤ Nat.choose (64 * k + k) (64 * k) :=
      Nat.choose_le_choose (64 * k) (by omega)
    _ = Nat.choose (65 * k) k := by
      have he : 64 * k + k = 65 * k := by omega
      rw [← he]
      exact Nat.choose_symm_add
    _ ≤ 256 ^ k := choose_sixtyfive k

/-- A crude elementary comparison of a linear function with a power of two. -/
theorem linear_le_pow_two (q : ℕ) (hq : 12 ≤ q) : 32 * (q + 1) ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [pow_succ]
    nlinarith

/-- The polynomial factor in the low-incidence bound is absorbed by a
power of two; no real entropy estimates are needed. -/
theorem exception_scale (n : ℕ) (hn : 192 ≤ n) :
    (2 * n + 1) * 2 ^ (16 * (n / 64 + 1)) ≤ 2 ^ (n / 2) := by
  have hlin : 2 * n + 1 ≤ 2 ^ (n / 16) := by
    calc
      2 * n + 1 ≤ 32 * (n / 16 + 1) := by omega
      _ ≤ 2 ^ (n / 16) := linear_le_pow_two _ (by omega)
  have hexp : n / 16 + 16 * (n / 64 + 1) ≤ n / 2 := by omega
  calc
    (2 * n + 1) * 2 ^ (16 * (n / 64 + 1)) ≤
        2 ^ (n / 16) * 2 ^ (16 * (n / 64 + 1)) := Nat.mul_le_mul_right _ hlin
    _ = 2 ^ (n / 16 + 16 * (n / 64 + 1)) := by rw [pow_add]
    _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by decide) hexp

/-- Uniform arithmetic estimate for the exceptional pattern budget. -/
theorem exceptional_budget (n : ℕ) (hn : 192 ≤ n) :
    (∑ i ∈ Finset.range (n / 64 + 1), Nat.choose (n - 1) i) *
        (Nat.choose (n + (n / 64 + 1)) (n / 64 + 1) - 1) + n ≤ 2 ^ (n / 2) := by
  let k := n / 64 + 1
  have hnk : n ≤ 64 * k := by dsimp [k]; omega
  have hsum : (∑ i ∈ Finset.range k, Nat.choose (n - 1) i) ≤ k * 256 ^ k := by
    calc
      _ ≤ ∑ _i ∈ Finset.range k, 256 ^ k := by
        apply Finset.sum_le_sum
        intro i hi
        exact choose_small (n - 1) i k (by simpa using (Finset.mem_range.mp hi).le) (by omega)
      _ = _ := by simp
  have hchoose : Nat.choose (n + k) k ≤ 256 ^ k := by
    calc
      _ ≤ Nat.choose (65 * k) k := Nat.choose_le_choose k (by omega)
      _ ≤ 256 ^ k := choose_sixtyfive k
  have hbudget : (∑ i ∈ Finset.range k, Nat.choose (n - 1) i) *
      (Nat.choose (n + k) k - 1) ≤ k * 2 ^ (16 * k) := by
    calc
      _ ≤ (k * 256 ^ k) * 256 ^ k :=
        Nat.mul_le_mul hsum (by omega)
      _ = k * 2 ^ (16 * k) := by
        have hh : (256 : ℕ) ^ k = 2 ^ (8 * k) := by
          rw [pow_mul]
          norm_num
        rw [hh, mul_assoc, ← pow_add]
        congr 2
        omega
  have hk : k ≤ n + 1 := by dsimp [k]; omega
  have hp : 1 ≤ 2 ^ (16 * k) := by
    have hp0 : 0 < 2 ^ (16 * k) := by positivity
    omega
  have hfinal : k * 2 ^ (16 * k) + n ≤ (2 * n + 1) * 2 ^ (16 * k) := by
    nlinarith
  exact (Nat.add_le_add_right hbudget n).trans (hfinal.trans (by simpa [k] using exception_scale n hn))

/-- The blue neighbors of one vertex, as a finite set. -/
noncomputable def blueNeighbors {M : ℕ} (G : SimpleGraph (Fin M)) (a : Fin M) :
    Finset (Fin M) := by
  classical
  exact Finset.univ.filter (fun y => Gᶜ.Adj a y)

/-- The blue neighborhood of any vertex in an `(n,n+1)`-free graph has
fewer than `R(n)` vertices. -/
theorem blue_neighborhood_lt {M n : ℕ} (G : SimpleGraph (Fin M))
    (hred : G.CliqueFree n) (hblue : Gᶜ.CliqueFree (n + 1)) (a : Fin M) :
    (blueNeighbors G a).card < R n := by
  classical
  change ((Finset.univ : Finset (Fin M)).filter (fun y => Gᶜ.Adj a y)).card < R n
  let N := (Finset.univ : Finset (Fin M)).filter (fun y => Gᶜ.Adj a y)
  by_contra h
  change ¬ N.card < R n at h
  have hN : R n ≤ N.card := by omega
  obtain ⟨T, hTN, hTcard⟩ := Finset.exists_subset_card_eq hN
  obtain ⟨C, hCT, hCcard, hc⟩ := Erdos812Rewire.ramsey_subset G T hTcard
  rcases hc with hc | hc
  · exact hred C ⟨hc, hCcard⟩
  · have hadj : ∀ x ∈ ({a} : Finset (Fin M)), ∀ y ∈ N, Gᶜ.Adj x y := by
      intro x hx y hy
      have hx' : x = a := Finset.mem_singleton.mp hx
      subst x
      exact (Finset.mem_filter.mp hy).2
    exact (Erdos812Rewire.core_clique_free Gᶜ N {a} (Finset.singleton_nonempty a)
      hadj hblue C (hCT.trans hTN) hCcard) hc

/-- Vertices outside a red `(n-1)`-clique with at most `n/64` blue neighbors
on it have cardinality bounded by the explicit pattern budget. -/
theorem few_blue_exceptions {M n : ℕ} (G : SimpleGraph (Fin M))
    (A : Finset (Fin M)) (hn : 1 ≤ n)
    (hA : G.IsClique A) (hcard : A.card = n - 1)
    (hred : G.CliqueFree n) (hblue : Gᶜ.CliqueFree (n + 1)) :
    (lowRedProfiles Gᶜ A (Finset.univ \ A) (n / 64)).card ≤
      (∑ i ∈ Finset.range (n / 64 + 1), Nat.choose (n - 1) i) *
        (Nat.choose (n + (n / 64 + 1)) (n / 64 + 1) - 1) := by
  classical
  have hA' : (Gᶜ)ᶜ.IsClique A := by simpa using hA
  have hcard' : A.card + 0 = n - 1 := by simpa using hcard
  have hdis : Disjoint A ((Finset.univ : Finset (Fin M)) \ A) := by
    exact Finset.disjoint_sdiff
  have hr : Gᶜ.CliqueFree (n - 1 + 2) := by
    have heq : n - 1 + 2 = n + 1 := by omega
    simpa only [heq] using hblue
  have hb : (Gᶜ)ᶜ.CliqueFree (n - 1 + 2) := by
    have heq : n - 1 + 2 = n + 1 := by omega
    simpa only [heq, compl_compl] using hred.mono (by omega : n ≤ n + 1)
  have h := low_red_profile_bound (m := n - 1) (a := 0) (h := n / 64)
    Gᶜ A (Finset.univ \ A) hA' hcard' hdis hr hb
  have heq : n - 1 + 1 = n := by omega
  simpa [hcard, heq, Nat.add_comm] using h

/-- Double-count the blue incidences from an arbitrary set of vertices to a
red top clique.  All but the exceptional vertices contribute at least
`n/64+1`, while each anchor has fewer than `R(n)` blue neighbors. -/
theorem top_incidence_bound {M n : ℕ} (G : SimpleGraph (Fin M))
    (A : Finset (Fin M)) (hcard : A.card = n - 1)
    (hred : G.CliqueFree n) (hblue : Gᶜ.CliqueFree (n + 1)) :
    M ≤ A.card + (lowRedProfiles Gᶜ A (Finset.univ \ A) (n / 64)).card + 64 * R n := by
  classical
  let Y := (Finset.univ : Finset (Fin M)) \ A
  let E := lowRedProfiles Gᶜ A Y (n / 64)
  let Z := Y \ E
  let k := n / 64 + 1
  have hEY : E ⊆ Y := by
    intro y hy
    exact (Finset.mem_filter.mp hy).1
  have hZdegree : ∀ y ∈ Z, k ≤ blueDegreeTo G A y := by
    intro y hy
    have hyY : y ∈ Y := (Finset.mem_sdiff.mp hy).1
    have hyE : y ∉ E := (Finset.mem_sdiff.mp hy).2
    have hnot : ¬ (redExceptions Gᶜ A y).card ≤ n / 64 := by
      intro he
      exact hyE (Finset.mem_filter.mpr ⟨hyY, he⟩)
    rw [blueExceptions_card_eq] at hnot
    dsimp [k]
    omega
  have hcount : (∑ y ∈ Z, blueDegreeTo G A y) =
      ∑ a ∈ A, (Z.filter (fun y => Gᶜ.Adj a y)).card := by
    simpa [blueDegreeTo] using
      (pair_count A ({()} : Finset Unit) Z
        (fun a y => Gᶜ.Adj a y) (fun (_ : Unit) (_ : Fin M) => True))
  have hlow : k * Z.card ≤ ∑ y ∈ Z, blueDegreeTo G A y := by
    calc
      _ = ∑ _y ∈ Z, k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hZdegree
  have hupper : (∑ y ∈ Z, blueDegreeTo G A y) ≤ A.card * R n := by
    rw [hcount]
    calc
      _ ≤ ∑ _a ∈ A, R n := by
        apply Finset.sum_le_sum
        intro a ha
        have hsub : Z.filter (fun y => Gᶜ.Adj a y) ⊆ blueNeighbors G a := by
          intro y hy
          change y ∈ (Finset.univ : Finset (Fin M)).filter (fun y => Gᶜ.Adj a y)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
        exact (Finset.card_le_card hsub).trans (blue_neighborhood_lt G hred hblue a).le
      _ = _ := by simp
  have hAk : A.card ≤ 64 * k := by rw [hcard]; dsimp [k]; omega
  have hZ : Z.card ≤ 64 * R n := by
    apply Nat.le_of_mul_le_mul_left (c := k) _ (by dsimp [k]; omega)
    calc
      k * Z.card ≤ A.card * R n := hlow.trans hupper
      _ ≤ (64 * k) * R n := Nat.mul_le_mul_right _ hAk
      _ = k * (64 * R n) := by ring
  have hYcard : Y.card = M - A.card := by
    simp [Y, Finset.card_sdiff_of_subset]
  have hZcard : Z.card = Y.card - E.card := Finset.card_sdiff_of_subset hEY
  have hEA : E.card ≤ Y.card := Finset.card_le_card hEY
  have hAM : A.card ≤ M := by simpa using Finset.card_le_univ A
  change M ≤ A.card + E.card + 64 * R n
  omega

/-- A finite structural result valid for every `(n,n+1)`-free graph
containing a red `(n-1)`-clique, not just a critical graph. -/
theorem order_bound_with_top {M n : ℕ} (G : SimpleGraph (Fin M))
    (A : Finset (Fin M)) (hn : 192 ≤ n)
    (hA : G.IsClique A) (hcard : A.card = n - 1)
    (hred : G.CliqueFree n) (hblue : Gᶜ.CliqueFree (n + 1)) :
    M + 1 ≤ 65 * R n := by
  have hE := few_blue_exceptions G A (by omega) hA hcard hred hblue
  have hbudget := exceptional_budget n hn
  have hscale := ExponentialRamsey.two_pow_half_lt_ramsey n (by omega)
  have hinc := top_incidence_bound G A hcard hred hblue
  change 2 ^ (n / 2) < R n at hscale
  omega

/-- The off-diagonal transition `R(n,n+1) ≤ 65 R(n,n)`, for all `n ≥ 192`. -/
theorem off_diagonal_upper (n : ℕ) (hn : 192 ≤ n) :
    R₂ n (n + 1) ≤ 65 * R n := by
  obtain ⟨G, hred, hblue⟩ := offCritical_graph (s := n) (t := n + 1) (by omega) (by omega)
  obtain ⟨A, hA⟩ := offCritical_contains_top_red (s := n) (t := n + 1)
    (by omega) (by omega) G hred hblue
  have horder := order_bound_with_top G A hn hA.isClique hA.card_eq hred hblue
  have hpos := offRamsey_pos (s := n) (t := n + 1) (by omega) (by omega)
  omega

/-- The graph off-diagonal Ramsey number supplies the corresponding
Boolean-colouring Ramsey property on every sufficiently large vertex set.
The graph convention uses true for red and false for blue. -/
theorem off_ramsey_property (s t : ℕ) :
    Diagonal.HasRamseyProperty (R₂ t s) s t := by
  classical
  intro m c V hV
  obtain ⟨U, hUV, hUcard⟩ := Finset.exists_subset_card_eq hV
  let e : U ≃ Fin (R₂ t s) := Finset.equivFinOfCardEq hUcard
  let f : Fin (R₂ t s) ↪ Fin m :=
    ⟨fun i => (e.symm i).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  let c' : Finset (Fin (R₂ t s)) → Bool := fun S => c (S.map f)
  have hsub (S : Finset (Fin (R₂ t s))) : S.map f ⊆ V := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hUV (e.symm i).property
  have hmap {S : Finset (Fin (R₂ t s))} {b : Bool}
      (hmono : ∀ e ⊆ S, e.card = 2 → c' e = b) :
      ∀ e ⊆ S.map f, e.card = 2 → c e = b := by
    intro E hE hEcard
    obtain ⟨E', hE'S, heq⟩ := Finset.subset_map_iff.mp hE
    have hE'card : E'.card = 2 := by simpa [heq] using hEcard
    simpa [c', heq] using hmono E' hE'S hE'card
  rcases offGood_at_ramsey t s (colorGraph c') with htrue | hfalse
  · obtain ⟨S, hS⟩ := not_forall.mp htrue
    have hS : (colorGraph c').IsNClique t S := Classical.not_not.mp hS
    refine Or.inr ⟨S.map f, hsub S, by simpa using hS.card_eq, ?_⟩
    exact hmap ((mono_true_iff_clique c' S).mpr hS.isClique)
  · obtain ⟨S, hS⟩ := not_forall.mp hfalse
    have hS : (colorGraph c')ᶜ.IsNClique s S := Classical.not_not.mp hS
    refine Or.inl ⟨S.map f, hsub S, by simpa using hS.card_eq, ?_⟩
    exact hmap ((mono_false_iff_clique_compl c' S).mpr hS.isClique)

/-- The usual Ramsey recurrence, specialized to adjacent diagonal levels. -/
theorem diagonal_recurrence (n : ℕ) (hn : 1 ≤ n) :
    R (n + 1) ≤ 2 * R₂ n (n + 1) := by
  have hs : Diagonal.HasRamseyProperty (R₂ (n + 1) n) n (n + 1) :=
    off_ramsey_property n (n + 1)
  rw [offRamsey_symm (n + 1) n] at hs
  have ht : Diagonal.HasRamseyProperty (R₂ n (n + 1)) (n + 1) n :=
    off_ramsey_property (n + 1) n
  have hpos : 1 ≤ R₂ n (n + 1) := by
    have h := offRamsey_pos (s := n) (t := n + 1) (by omega) (by omega)
    omega
  have hstep : Diagonal.HasRamseyProperty (R₂ n (n + 1) + R₂ n (n + 1))
      (n + 1) (n + 1) := Diagonal.HasRamseyProperty.step hs ht hpos
  have hgood : Good (n + 1) (R₂ n (n + 1) + R₂ n (n + 1)) := by
    intro c
    rcases hstep c Finset.univ (by simp) with ⟨S, _, hS, hmono⟩ | ⟨S, _, hS, hmono⟩
    · exact ⟨S, hS, false, hmono⟩
    · exact ⟨S, hS, true, hmono⟩
  simpa only [two_mul] using ramsey_le_of_good hgood

/-- An explicit upper ratio for the actual diagonal graph Ramsey numbers.
It is not a lower bound on their ratios. -/
theorem upper_ratio_explicit (n : ℕ) (hn : 192 ≤ n) :
    hypergraphRamsey 2 (n + 1) ≤ 130 * hypergraphRamsey 2 n := by
  change R (n + 1) ≤ 130 * R n
  calc
    R (n + 1) ≤ 2 * R₂ n (n + 1) := diagonal_recurrence n (by omega)
    _ ≤ 2 * (65 * R n) := Nat.mul_le_mul_left 2 (off_diagonal_upper n hn)
    _ = 130 * R n := by ring

/-- The actual diagonal graph Ramsey numbers have a bounded eventual upper
ratio.  This is the opposite direction from the question in Erdős 812. -/
theorem hypergraphRamsey_two_eventual_upper_ratio :
    ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      hypergraphRamsey 2 (n + 1) ≤ C * hypergraphRamsey 2 n := by
  refine ⟨130, Filter.eventually_atTop.mpr ⟨192, ?_⟩⟩
  exact upper_ratio_explicit

end Erdos812UpperRatio

#print axioms Erdos812UpperRatio.choose_sixtyfive
#print axioms Erdos812UpperRatio.exceptional_budget
#print axioms Erdos812UpperRatio.top_incidence_bound
#print axioms Erdos812UpperRatio.order_bound_with_top
#print axioms Erdos812UpperRatio.off_diagonal_upper
#print axioms Erdos812UpperRatio.diagonal_recurrence
#print axioms Erdos812UpperRatio.upper_ratio_explicit
#print axioms Erdos812UpperRatio.hypergraphRamsey_two_eventual_upper_ratio
