import Submission.ClosedSlopes

/-!
# Generic good slopes for Erdős 972, conditional on prime-ratio density

This file does not prove or disprove Erdős 972.  Its only number-theoretic
hypothesis is the explicitly quantified proposition `PrimeRatioDense`: for
any cutoff and any open interval above one, the ratio of two primes, with the
input prime above the cutoff, lies in that interval.

A floor window is left-closed and right-open.  The genuinely open windows used
for Baire's theorem exclude their lower endpoints.  Nevertheless, over all
cutoffs, the intersection of those open-window unions is *exactly* the set of
slopes above one with infinitely many prime inputs.  The endpoint discrepancy
is removed using the unique-denominator results of `ClosedSlopes`.
-/

namespace Erdos972.GenericSlopes

open Erdos972.ClosedSlopes

/-- The original slope domain, equipped with its subspace topology. -/
abbrev Slope := Set.Ioi (1 : ℝ)

/-- Prime ratios with input prime greater than `N` meet every open interval
above one.  This is an explicit hypothesis, not an axiom or a proved fact. -/
def PrimeRatioDense : Prop :=
  ∀ (N : ℕ) (a b : ℝ), 1 ≤ a → a < b →
    ∃ p q : ℕ, p.Prime ∧ N < p ∧ q.Prime ∧
      a < (q : ℝ) / (p : ℝ) ∧ (q : ℝ) / (p : ℝ) < b

/-- Prime ratios with input prime beyond the specified cutoff. -/
def primeRatios (N : ℕ) : Set ℝ :=
  {x | ∃ p q : ℕ, p.Prime ∧ N < p ∧ q.Prime ∧ x = (q : ℝ) / (p : ℝ)}

/-- Those ratios which lie in the original slope domain, with its topology. -/
def primeRatiosRel (N : ℕ) : Set Slope :=
  ((↑) : Slope → ℝ) ⁻¹' primeRatios N

/-- All good slopes, as a subset of the real line. -/
def goodSlopes : Set ℝ := {α | 1 < α ∧ (primeSet α).Infinite}

/-- All good slopes, as a subset of the original slope domain. -/
def goodSlopesRel : Set Slope := {α | (primeSet (α : ℝ)).Infinite}

/-- Irrational good slopes, as a subset of the real line. -/
def irrationalGoodSlopes : Set ℝ :=
  {α | 1 < α ∧ Irrational α ∧ (primeSet α).Infinite}

/-- Irrational good slopes, with the relative topology on `(1,∞)`. -/
def irrationalGoodSlopesRel : Set Slope :=
  {α | Irrational (α : ℝ) ∧ (primeSet (α : ℝ)).Infinite}

/-- The exact floor condition is left-closed and right-open. -/
theorem mem_primeSet_iff_floor_window {α : ℝ} (hα : 1 < α) {p : ℕ}
    (hp : p.Prime) :
    p ∈ primeSet α ↔ ∃ q : ℕ, q.Prime ∧
      (q : ℝ) / (p : ℝ) ≤ α ∧ α < ((q : ℝ) + 1) / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hprod : 0 ≤ α * (p : ℝ) := by positivity
  constructor
  · intro hmem
    have hf := (Nat.floor_eq_iff hprod).1 rfl
    exact ⟨⌊α * (p : ℝ)⌋₊, hmem.2,
      (div_le_iff₀ hp0).2 hf.1, (lt_div_iff₀ hp0).2 hf.2⟩
  · rintro ⟨q, hq, hlo, hhi⟩
    have hf : ⌊α * (p : ℝ)⌋₊ = q := (Nat.floor_eq_iff hprod).2
      ⟨(div_le_iff₀ hp0).1 hlo, (lt_div_iff₀ hp0).1 hhi⟩
    exact ⟨hp, by simpa only [hf] using hq⟩

/-- The lower endpoint itself has the prime output; it is not in its own
*strict* open window.  Other windows may of course contain that point. -/
theorem prime_ratio_lower_endpoint {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    p ∈ primeSet ((q : ℝ) / (p : ℝ)) ∧
      (q : ℝ) / (p : ℝ) ∉
        Set.Ioo ((q : ℝ) / (p : ℝ)) (((q : ℝ) + 1) / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hf : ⌊((q : ℝ) / (p : ℝ)) * (p : ℝ)⌋₊ = q := by
    rw [div_mul_cancel₀ _ hp0, Nat.floor_natCast]
  exact ⟨⟨hp, by simpa only [hf] using hq⟩, by simp⟩

/-- At the upper endpoint the floor has already increased to `q + 1`;
it may, separately, be the lower endpoint of another window. -/
theorem floor_at_prime_window_upper_endpoint {p q : ℕ} (hp : p.Prime) :
    ⌊(((q : ℝ) + 1) / (p : ℝ)) * (p : ℝ)⌋₊ = q + 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [div_mul_cancel₀ _ hp0, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]

/-- After taking all cutoffs, the strict-window test is equivalent to actual
infinitude, even at rational slopes.  The reverse implication uses the fact
that a survivor of any closed surrogate belongs to a literal tail after moving
the cutoff past its possible unique lower-endpoint input. -/
theorem infinite_iff_all_primeWindows {α : ℝ} (hα : 1 < α) :
    (primeSet α).Infinite ↔ ∀ N : ℕ, α ∈ primeWindows N := by
  constructor
  · intro hinf N
    by_contra hn
    have hc : α ∈ closedSlopes N := hn
    obtain ⟨M, ht⟩ := closedSlopes_mem_some_tail hα hc
    obtain ⟨p, hp, hpM⟩ := (Set.infinite_iff_exists_gt.1 hinf) M
    exact ht.2 p hp.1 hpM hp.2
  · intro hw
    apply Set.infinite_iff_exists_gt.2
    intro N
    obtain ⟨p, q, hp, hpN, hq, hlo, hhi⟩ := (mem_primeWindows_iff N α).1 (hw N)
    exact ⟨p, prime_of_window hp hq hlo hhi, hpN⟩

/-- Thus the entire good-slope set, not just a subset, is an intersection of
open sets (independently of any prime-ratio density hypothesis). -/
theorem goodSlopes_eq_windows :
    goodSlopes = Set.Ioi (1 : ℝ) ∩ ⋂ N : ℕ, primeWindows N := by
  ext α
  simp only [goodSlopes, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_iInter]
  exact and_congr_right fun hα => infinite_iff_all_primeWindows hα

theorem goodSlopes_isGδ : IsGδ goodSlopes := by
  rw [goodSlopes_eq_windows]
  exact isOpen_Ioi.isGδ.inter (IsGδ.iInter_of_isOpen primeWindows_isOpen)

/-- Restriction of a strict prime-window union to `(1,∞)`. -/
def windowRel (N : ℕ) : Set Slope :=
  ((↑) : Slope → ℝ) ⁻¹' primeWindows N

theorem windowRel_isOpen (N : ℕ) : IsOpen (windowRel N) :=
  (primeWindows_isOpen N).preimage continuous_subtype_val

theorem goodSlopesRel_eq_windows : goodSlopesRel = ⋂ N : ℕ, windowRel N := by
  ext α
  simp only [goodSlopesRel, Set.mem_ofPred_eq, Set.mem_iInter, windowRel, Set.mem_preimage]
  exact infinite_iff_all_primeWindows α.property

theorem goodSlopesRel_isGδ : IsGδ goodSlopesRel := by
  rw [goodSlopesRel_eq_windows]
  exact IsGδ.iInter_of_isOpen windowRel_isOpen

/-- A prime ratio in an interval can be moved strictly to the right while
remaining both in that interval and in its corresponding open prime window. -/
theorem primeWindows_meet_interval (h : PrimeRatioDense) (N : ℕ) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a < b) :
    ∃ α ∈ primeWindows N, a < α ∧ α < b := by
  obtain ⟨p, q, hp, hpN, hq, hlo, hhi⟩ := h N a b ha hab
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hwidth : (q : ℝ) / (p : ℝ) < ((q : ℝ) + 1) / (p : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hp0
  let α : ℝ := ((q : ℝ) / (p : ℝ) + min b (((q : ℝ) + 1) / (p : ℝ))) / 2
  have hmin : (q : ℝ) / (p : ℝ) < min b (((q : ℝ) + 1) / (p : ℝ)) :=
    lt_min hhi hwidth
  have hαlo : (q : ℝ) / (p : ℝ) < α := by dsimp [α]; linarith
  have hαmin : α < min b (((q : ℝ) + 1) / (p : ℝ)) := by dsimp [α]; linarith
  have hαb : α < b := lt_of_lt_of_le hαmin (min_le_left _ _)
  have hαhi : α < ((q : ℝ) + 1) / (p : ℝ) :=
    lt_of_lt_of_le hαmin (min_le_right _ _)
  refine ⟨α, (mem_primeWindows_iff N α).2 ⟨p, q, hp, hpN, hq, hαlo, hαhi⟩, ?_, hαb⟩
  exact lt_trans hlo hαlo

/-- A set meeting every bounded interval above one is dense in the open
subspace.  Padding it with `(−∞,1)` gives an ambient dense set, which is then
pulled back along the open embedding of the slope domain. -/
private theorem dense_restriction_of_between {s : Set ℝ}
    (h : ∀ a b : ℝ, 1 ≤ a → a < b → ∃ x ∈ s, a < x ∧ x < b) :
    Dense (((↑) : Slope → ℝ) ⁻¹' s) := by
  have hd : Dense (s ∪ Set.Iio (1 : ℝ)) := by
    apply dense_of_exists_between
    intro a b hab
    by_cases ha : a < 1
    · let t : ℝ := min b 1
      have hat : a < t := lt_min hab ha
      have hmidlo : a < (a + t) / 2 := by linarith
      have hmidhi : (a + t) / 2 < t := by linarith
      refine ⟨(a + t) / 2, ?_, hmidlo, ?_⟩
      · exact Or.inr (lt_of_lt_of_le hmidhi (min_le_right b 1))
      · exact lt_of_lt_of_le hmidhi (min_le_left b 1)
    · obtain ⟨x, hx, hlo, hhi⟩ := h a b (not_lt.1 ha) hab
      exact ⟨x, Or.inl hx, hlo, hhi⟩
  have hd' : Dense (((↑) : Slope → ℝ) ⁻¹' (s ∪ Set.Iio (1 : ℝ))) :=
    hd.preimage (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).isOpenMap_subtype_val
  apply hd'.mono
  intro α hα
  change (α : ℝ) ∈ s ∪ Set.Iio (1 : ℝ) at hα
  rcases hα with hs | hl
  · exact hs
  · have hα1 : (1 : ℝ) < α := α.property
    exact (not_lt_of_ge hα1.le hl).elim

/-- The interval formulation is equivalent to density of the ratio set in the
subspace topology. -/
theorem primeRatioDense_iff_dense_ratios :
    PrimeRatioDense ↔ ∀ N : ℕ, Dense (primeRatiosRel N) := by
  constructor
  · intro h N
    apply dense_restriction_of_between
    intro a b ha hab
    obtain ⟨p, q, hp, hpN, hq, hlo, hhi⟩ := h N a b ha hab
    exact ⟨(q : ℝ) / (p : ℝ), ⟨p, q, hp, hpN, hq, rfl⟩, hlo, hhi⟩
  · intro h N a b ha hab
    let U : Set Slope := ((↑) : Slope → ℝ) ⁻¹' Set.Ioo a b
    have hUopen : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
    have hmid1 : 1 < (a + b) / 2 := by linarith
    have hmidlo : a < (a + b) / 2 := by linarith
    have hmidhi : (a + b) / 2 < b := by linarith
    have hUne : U.Nonempty := ⟨⟨(a + b) / 2, hmid1⟩, hmidlo, hmidhi⟩
    obtain ⟨x, hxU, hxratio⟩ := (h N).inter_open_nonempty U hUopen hUne
    change ∃ p q : ℕ, p.Prime ∧ N < p ∧ q.Prime ∧
      (x : ℝ) = (q : ℝ) / (p : ℝ) at hxratio
    obtain ⟨p, q, hp, hpN, hq, heq⟩ := hxratio
    change a < (x : ℝ) ∧ (x : ℝ) < b at hxU
    exact ⟨p, q, hp, hpN, hq, heq ▸ hxU.1, heq ▸ hxU.2⟩

theorem windowRel_dense (h : PrimeRatioDense) (N : ℕ) : Dense (windowRel N) :=
  dense_restriction_of_between (fun _ _ ha hab => primeWindows_meet_interval h N ha hab)

/-- Baire's theorem on the open subspace `(1,∞)` gives relative density. -/
theorem goodSlopesRel_dense (h : PrimeRatioDense) : Dense goodSlopesRel := by
  let : BaireSpace Slope := (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).baireSpace
  rw [goodSlopesRel_eq_windows]
  exact dense_iInter_of_isOpen_nat windowRel_isOpen (windowRel_dense h)

/-- Conditional topological Baire implication for the full set of good slopes. -/
theorem goodSlopesRel_dense_Gδ (h : PrimeRatioDense) :
    IsGδ goodSlopesRel ∧ Dense goodSlopesRel :=
  ⟨goodSlopesRel_isGδ, goodSlopesRel_dense h⟩

/-- The same Baire implication with the hypothesis stated directly as
topological density in the subtype `(1,∞)`. -/
theorem goodSlopesRel_dense_Gδ_of_dense_ratios
    (h : ∀ N : ℕ, Dense (primeRatiosRel N)) :
    IsGδ goodSlopesRel ∧ Dense goodSlopesRel :=
  goodSlopesRel_dense_Gδ (primeRatioDense_iff_dense_ratios.2 h)

/-- Even after imposing irrationality, the good slopes are a relative Gδ. -/
theorem irrationalGoodSlopesRel_isGδ : IsGδ irrationalGoodSlopesRel := by
  have hi : IsGδ {α : Slope | Irrational (α : ℝ)} :=
    IsGδ.setOfPred_irrational.preimage continuous_subtype_val
  have heq : irrationalGoodSlopesRel =
      {α : Slope | Irrational (α : ℝ)} ∩ goodSlopesRel := by rfl
  rw [heq]
  exact hi.inter goodSlopesRel_isGδ

/-- Under prime-ratio density, irrational good slopes are also dense in the
original slope domain. -/
theorem irrationalGoodSlopesRel_dense (h : PrimeRatioDense) :
    Dense irrationalGoodSlopesRel := by
  let : BaireSpace Slope := (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).baireSpace
  have hi : IsGδ {α : Slope | Irrational (α : ℝ)} :=
    IsGδ.setOfPred_irrational.preimage continuous_subtype_val
  have hid : Dense {α : Slope | Irrational (α : ℝ)} :=
    dense_irrational.preimage
      (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).isOpenMap_subtype_val
  have heq : irrationalGoodSlopesRel =
      {α : Slope | Irrational (α : ℝ)} ∩ goodSlopesRel := by rfl
  rw [heq]
  exact hid.inter_of_Gδ hi goodSlopesRel_isGδ (goodSlopesRel_dense h)

theorem irrationalGoodSlopesRel_dense_Gδ (h : PrimeRatioDense) :
    IsGδ irrationalGoodSlopesRel ∧ Dense irrationalGoodSlopesRel :=
  ⟨irrationalGoodSlopesRel_isGδ, irrationalGoodSlopesRel_dense h⟩

/-- Every nonempty real open interval meeting `(1,∞)` contains uncountably
many irrational good slopes. -/
theorem irrationalGoodSlopes_uncountable_in_interval (h : PrimeRatioDense)
    {a b : ℝ} (hab : a < b) (hb : 1 < b) :
    ¬ (Set.Ioo a b ∩ irrationalGoodSlopes).Countable := by
  let : BaireSpace Slope := (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).baireSpace
  intro hc
  let S : Set ℝ := Set.Ioo a b ∩ irrationalGoodSlopes
  have hc' : S.Countable := hc
  have hcompG : IsGδ (((↑) : Slope → ℝ) ⁻¹' Sᶜ) :=
    hc'.isGδ_compl.preimage continuous_subtype_val
  have hcompD : Dense (((↑) : Slope → ℝ) ⁻¹' Sᶜ) :=
    (hc'.dense_compl ℝ).preimage
      (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).isOpenMap_subtype_val
  have hboth : Dense (irrationalGoodSlopesRel ∩ (((↑) : Slope → ℝ) ⁻¹' Sᶜ)) :=
    (irrationalGoodSlopesRel_dense h).inter_of_Gδ
      irrationalGoodSlopesRel_isGδ hcompG hcompD
  let U : Set Slope := ((↑) : Slope → ℝ) ⁻¹' Set.Ioo a b
  have hUopen : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hl : max a 1 < b := max_lt hab hb
  have h1 : 1 < (max a 1 + b) / 2 := by have := le_max_right a (1 : ℝ); linarith
  have ha : a < (max a 1 + b) / 2 := by have := le_max_left a (1 : ℝ); linarith
  have hupper : (max a 1 + b) / 2 < b := by linarith
  have hUne : U.Nonempty := ⟨⟨(max a 1 + b) / 2, h1⟩, ha, hupper⟩
  obtain ⟨α, hαU, hαgood, hαnot⟩ := hboth.inter_open_nonempty U hUopen hUne
  apply hαnot
  exact ⟨hαU, α.property, hαgood.1, hαgood.2⟩

/-- In particular, there are uncountably many irrational slopes above one
whose prime set is infinite. -/
theorem irrationalGoodSlopes_uncountable (h : PrimeRatioDense) :
    ¬ irrationalGoodSlopes.Countable := by
  intro hc
  exact (irrationalGoodSlopes_uncountable_in_interval h
    (a := 1) (b := 2) (by norm_num) (by norm_num))
      (hc.mono Set.inter_subset_right)

/-- A single usable implication with the hypothesis directly in topological
form.  The conclusion includes the dense Gδ properties of the complete good
set and its irrational part, as well as local and global uncountability. -/
theorem genericSlopes_of_dense_ratios (h : ∀ N : ℕ, Dense (primeRatiosRel N)) :
    IsGδ goodSlopesRel ∧ Dense goodSlopesRel ∧
    IsGδ irrationalGoodSlopesRel ∧ Dense irrationalGoodSlopesRel ∧
    (¬ irrationalGoodSlopes.Countable) ∧
    ∀ a b : ℝ, a < b → 1 < b →
      ¬ (Set.Ioo a b ∩ irrationalGoodSlopes).Countable := by
  have h' : PrimeRatioDense := primeRatioDense_iff_dense_ratios.2 h
  exact ⟨goodSlopesRel_isGδ, goodSlopesRel_dense h',
    irrationalGoodSlopesRel_isGδ, irrationalGoodSlopesRel_dense h',
    irrationalGoodSlopes_uncountable h',
    fun _ _ hab hb => irrationalGoodSlopes_uncountable_in_interval h' hab hb⟩

-- Audit the definitions involving floors/endpoints and the principal results.
#print axioms mem_primeSet_iff_floor_window
#print axioms prime_ratio_lower_endpoint
#print axioms floor_at_prime_window_upper_endpoint
#print axioms infinite_iff_all_primeWindows
#print axioms goodSlopes_isGδ
#print axioms primeRatioDense_iff_dense_ratios
#print axioms primeWindows_meet_interval
#print axioms goodSlopesRel_dense_Gδ
#print axioms goodSlopesRel_dense_Gδ_of_dense_ratios
#print axioms irrationalGoodSlopesRel_dense_Gδ
#print axioms irrationalGoodSlopes_uncountable_in_interval
#print axioms irrationalGoodSlopes_uncountable
#print axioms genericSlopes_of_dense_ratios

end Erdos972.GenericSlopes
