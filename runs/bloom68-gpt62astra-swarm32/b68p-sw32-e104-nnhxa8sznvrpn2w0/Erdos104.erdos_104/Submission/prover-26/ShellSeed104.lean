import Submission.RealLens104

/-! Radial arithmetic bootstrap. A finite static uniform twin estimate and a supply of
predecessors in geometric shells give a single finitely generated real coordinate field. -/
namespace Erdos104.ShellSeed

open RealLens Filter Asymptotics

variable {K V M : Type*} [Field K]

/-- The true primary labels of `s` whose coordinate pair is not in the indicated subfield. -/
noncomputable def off (F : Subfield K) (p : V → Pt K) (s : Finset V) : Finset V := by
  classical exact s.filter fun i => ¬ Based F (p i)

@[simp] lemma mem_off {F : Subfield K} {p : V → Pt K} {s : Finset V} {i : V} :
    i ∈ off F p s ↔ i ∈ s ∧ ¬ Based F (p i) := by classical exact Finset.mem_filter

/-- A shell lists actual predecessor triples on fresh hubs, with both remaining
labels in the earlier shell. Distinct marks on the same hub have distinct centers. -/
structure Patch (p : V → Pt K) (old fresh : Finset V) (M : Type*) where
  bad : Finset V
  pred : V → Finset M
  a : M → V
  b : M → V
  q : M → Pt K
  ends : ∀ i ∈ fresh, ∀ m ∈ pred i, a m ∈ old ∧ b m ∈ old
  proper : ∀ i ∈ fresh, ∀ m ∈ pred i, p (a m) ≠ p (b m)
  incs : ∀ i ∈ fresh, ∀ m ∈ pred i,
    Inc (p (a m)) (q m) ∧ Inc (p (b m)) (q m) ∧ Inc (q m) (p i)
  inj : ∀ i ∈ fresh, Set.InjOn q (↑(pred i) : Set M)
  pairCap : ∀ i ∈ fresh, ∀ v ∈ old, ∀ s ⊆ pred i,
    (∀ m ∈ s, a m = v ∨ b m = v) → s.card ≤ 2

variable {p : V → Pt K} {old fresh : Finset V}

/-- Marks compatible with the genuine opposite lens and a prescribed distinct guest. -/
noncomputable def Patch.compat (P : Patch p old fresh M) (i : V) (d : Pt K) : Finset M := by
  classical
  exact (P.pred i).filter (fun m =>
    d ≠ p i ∧ Inc (flip (p (P.a m)) (p (P.b m)) (P.q m)) d)

@[simp] theorem Patch.mem_compat {P : Patch p old fresh M} {i : V} {d : Pt K} {m : M} :
    m ∈ P.compat i d ↔ m ∈ P.pred i ∧ d ≠ p i ∧
    Inc (flip (p (P.a m)) (p (P.b m)) (P.q m)) d := by
  classical exact Finset.mem_filter

private lemma spoil_bound {a b : M → V} (s : Finset M) (U : Finset V)
    (hcap : ∀ v ∈ U, ∀ u ⊆ s, (∀ m ∈ u, a m = v ∨ b m = v) → u.card ≤ 2) :
    ∃ good ⊆ s, (∀ m ∈ good, a m ∉ U ∧ b m ∉ U) ∧ s.card ≤ good.card + 2 * U.card := by
  classical
  let good := s.filter fun m => a m ∉ U ∧ b m ∉ U
  let rem (v : V) := s.filter fun m => a m = v ∨ b m = v
  have cover : s ⊆ good ∪ U.biUnion rem := by
    intro m hm
    by_cases ha : a m ∈ U
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,ha,Finset.mem_filter.mpr ⟨hm,Or.inl rfl⟩⟩)
    by_cases hb : b m ∈ U
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hb,Finset.mem_filter.mpr ⟨hm,Or.inr rfl⟩⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,ha,hb⟩)
  refine ⟨good,Finset.filter_subset ..,fun _ hm => (Finset.mem_filter.mp hm).2,?_⟩
  have hr (v) (hv : v ∈ U) : (rem v).card ≤ 2 := hcap v hv _ (Finset.filter_subset ..)
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  calc s.card ≤ (good ∪ U.biUnion rem).card := Finset.card_le_card cover
       _ ≤ good.card + (U.biUnion rem).card := Finset.card_union_le ..
       _ ≤ good.card + ∑ v ∈ U, (rem v).card := Nat.add_le_add_left Finset.card_biUnion_le _
       _ ≤ good.card + ∑ _v ∈ U, 2 := Nat.add_le_add_left (Finset.sum_le_sum hr) _
       _ = good.card + 2*U.card := by simp [Nat.mul_comm]

variable [LinearOrder K] [IsStrictOrderedRing K]

set_option linter.style.existsImplication false in
/-- One shell, without asymptotics. No choice of twin depends on the neighboring mark.
`H` is any upper bound on the number of actual compatible marks for a choice of one twin
per target label. If the earlier unresolved count is `U`, each nondeficient nonrational
fresh label contributes at least `D−2U−2` such actual marks. -/
theorem shell_bound (P : Patch p old fresh M) (D H : ℝ)
    (rich : ∀ i ∈ fresh, i ∉ P.bad → D ≤ (P.pred i).card)
    (upper : ∀ d : V → Pt K, ((∑ i ∈ fresh, (P.compat i (d i)).card : ℕ) : ℝ) ≤ H)
    (F : Subfield K) (room : 2*((off F p old).card : ℝ)+2 < D) :
    ((off F p fresh).card : ℝ) ≤ P.bad.card + H/(D-2*(off F p old).card-2) := by
  classical
  let U := off F p old
  let A := off F p fresh
  let G := A \ P.bad
  let L : ℝ := D - 2 * (U.card : ℝ) - 2
  have hL : 0 < L := by change 0 < D - 2 * ((off F p old).card : ℝ) - 2; linarith
  have ex (i : V) : ∃ d : Pt K, i ∈ G → L ≤ (P.compat i d).card := by
    by_cases hi : i ∈ G
    · obtain ⟨hiA,hgood⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hif,hout⟩ := mem_off.mp hiA
      obtain ⟨T,hTP,hTE,hTc⟩ := @spoil_bound _ _ P.a P.b (P.pred i) U
        (fun v hv => P.pairCap i hif v (mem_off.mp hv).1)
      have hD := rich i hif hgood
      have ht : 2 < T.card := by
        change 2*(U.card:ℝ)+2 < D at room
        have hcT : ((P.pred i).card:ℝ) ≤ T.card + 2*(U.card:ℝ) := by exact_mod_cast hTc
        exact_mod_cast (by linarith : (2:ℝ) < T.card)
      have mr (m) (hm : m ∈ T) := P.incs i hif m (hTP hm)
      have eA (m) (hm : m ∈ T) : Based F (p (P.a m)) := by
        by_contra ha; exact (hTE m hm).1 (mem_off.mpr ⟨(P.ends i hif m (hTP hm)).1,ha⟩)
      have eB (m) (hm : m ∈ T) : Based F (p (P.b m)) := by
        by_contra hb; exact (hTE m hm).2 (mem_off.mpr ⟨(P.ends i hif m (hTP hm)).2,hb⟩)
      obtain ⟨d,hd,S,hST,hSc,hSd⟩ := (rational_or_twin T ht F (p ∘ P.a) (p ∘ P.b) P.q (p i)
        (fun m hm => P.proper i hif m (hTP hm)) eA eB (fun m hm => (mr m hm).1)
        (fun m hm => (mr m hm).2.1) (fun m hm => (mr m hm).2.2) ((P.inj i hif).mono hTP)).resolve_left hout
      have cover : T ⊆ S ∪ P.compat i d := by
        intro m hm
        by_cases hs : m ∈ S
        · exact Finset.mem_union_left _ hs
        · exact Finset.mem_union_right _ (Patch.mem_compat.mpr ⟨hTP hm,hd,hSd m hm hs⟩)
      have hbound := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
      have hz : (P.pred i).card ≤ (P.compat i d).card + 2*U.card + 2 := by omega
      refine ⟨d,fun _ => ?_⟩
      have hz' : ((P.pred i).card:ℝ) ≤ (P.compat i d).card + 2*(U.card:ℝ) + 2 := by exact_mod_cast hz
      dsimp [L]; linarith
    · exact ⟨p i,fun h => (hi h).elim⟩
  choose d hd using ex
  have total : (G.card : ℝ)*L ≤ H := calc
    (G.card:ℝ)*L = ∑ _i ∈ G, L := by simp
    _ ≤ ∑ i ∈ G, ((P.compat i (d i)).card : ℝ) := Finset.sum_le_sum hd
    _ ≤ ∑ i ∈ fresh, ((P.compat i (d i)).card : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => (mem_off.mp (Finset.mem_sdiff.mp hi).1).1) (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ H := by simpa using upper d
  have hne : (A.card:ℝ) ≤ G.card + (P.bad.card:ℝ) := by
    have cover : A ⊆ G ∪ P.bad := by
      intro i hi; by_cases hb : i ∈ P.bad
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hb⟩)
    exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have hdiv := (le_div_iff₀ hL).mpr total
  change (A.card:ℝ) ≤ P.bad.card + H/L
  linarith

/-- The coordinate field generated by an actual finite subarray of primaries. -/
noncomputable def seedField (p : V → Pt K) (s : Finset V) : Subfield K := by
  classical exact Subfield.closure ((s.image (fun v => (p v).1) ∪ s.image (fun v => (p v).2) : Finset K) : Set K)

omit [IsStrictOrderedRing K] in
private theorem based_seedField {i : V} {s : Finset V} (hi : i ∈ s) : Based (seedField p s) (p i) := by
  classical
  exact ⟨Subfield.subset_closure (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)),
         Subfield.subset_closure (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem off_increment [DecidableEq V] (F : Subfield K) (S T : Finset V) :
    (off F p T).card ≤ (off F p S).card + (off F p (T\S)).card := by
  classical
  apply (Finset.card_le_card _).trans (Finset.card_union_le ..)
  intro i hi
  obtain ⟨hit,hnf⟩ := mem_off.mp hi
  by_cases his : i ∈ S
  · exact Finset.mem_union_left _ (mem_off.mpr ⟨his,hnf⟩)
  · exact Finset.mem_union_right _ (mem_off.mpr ⟨Finset.mem_sdiff.mpr ⟨hit,his⟩,hnf⟩)

/-- Deterministic finite-seed extraction on geometric scales. `r` is the factor of radius
growth; the hypotheses say that all but `o(r^n)` new labels have `κr^n` actual spokes to
older labels, and every compatible real-twin array on this shell has `o(r^(2n))` marks.
The initial seed is chosen once; the subfield in the conclusion does not vary with `n`. -/
theorem cofull_seed [DecidableEq V] (r κ : ℝ) (hr : 1 < r) (hκ : 0 < κ)
    (p : V → Pt K) (S : ℕ → Finset V) (B : ∀ n, Patch p (S n) (S (n+1) \ S n) M)
    (rich : ∀ n, ∀ i ∈ S (n+1) \ S n, i ∉ (B n).bad → κ * r^n ≤ ((B n).pred i).card)
    (fails : (fun n => ((B n).bad.card : ℝ)) =o[atTop] (fun n => r^n))
    (H : ℕ → ℝ) (small : H =o[atTop] (fun n => (r^n)^2))
    (upper : ∀ n, ∀ d : V → Pt K, ((∑ i ∈ S (n+1) \ S n, ((B n).compat i (d i)).card : ℕ) : ℝ) ≤ H n) :
    ∃ n₀ : ℕ, (fun n => ((off (seedField p (S n₀)) p (S n)).card : ℝ)) =o[atTop] (fun n => r^n) := by
  classical
  have hrr : 0 < r := lt_trans zero_lt_one hr
  have lim := tendsto_pow_atTop_atTop_of_one_lt hr
  let U (F : Subfield K) (n : ℕ) : ℝ := (off F p (S n)).card
  have increment (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ∀ F : Subfield K, U F n ≤ κ*r^n/8 → U F (n+1) ≤ U F n + ε*r^n := by
    have hf := isLittleO_iff.1 fails (show 0 < ε/2 by positivity)
    have ht := isLittleO_iff.1 small (show 0 < ε*κ/4 by positivity)
    filter_upwards [hf, ht, lim.eventually_ge_atTop (8/κ)] with n hb hs hn
    simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hrr,
      abs_of_nonneg (show 0 ≤ ((B n).bad.card:ℝ) from Nat.cast_nonneg _)] at hb hs
    have hH : H n ≤ (ε*κ/4)*(r^n)^2 := (le_abs_self _).trans hs
    intro F hU
    have hn' : 8 ≤ κ * r ^ n := by simpa [mul_comm] using (div_le_iff₀ hκ).mp hn
    have hd : 2*U F n+2 < κ*r^n := by linarith
    have hd' : 0 < κ*r^n - 2*U F n - 2 := by linarith
    have hdk : κ*r^n/2 ≤ κ*r^n - 2*U F n - 2 := by linarith
    have hu := shell_bound (B n) (κ*r^n) (H n) (rich n) (upper n) F hd
    have hquot : H n/(κ*r^n - 2*U F n - 2) ≤ ε*r^n/2 := by
      apply (div_le_iff₀ hd').mpr
      calc H n ≤ (ε*κ/4)*(r^n)^2 := hH
           _ = (ε*r^n/2)*(κ*r^n/2) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hdk (by positivity)
    have hinc : U F (n+1) ≤ U F n + ((off F p (S (n+1)\S n)).card : ℝ) := by
      dsimp only [U]; exact_mod_cast off_increment (p:=p) F (S n) (S (n+1))
    change ((off F p (S (n+1)\S n)).card : ℝ) ≤ ((B n).bad.card:ℝ) + H n/(κ*r^n - 2*U F n - 2) at hu
    linarith
  obtain ⟨n₀,hstep⟩ := eventually_atTop.1 (increment ((r-1)*κ/8) (by positivity))
  let F := seedField p (S n₀)
  have hz : U F n₀ = 0 := by
    have he : off F p (S n₀) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      (mem_off.mp hi).2 (based_seedField (mem_off.mp hi).1)
    simp [U,he]
  have keep (n : ℕ) (hn : n₀ ≤ n) : U F n ≤ κ*r^n/8 := by
    induction n, hn using Nat.le_induction with
    | base => rw [hz]; positivity
    | succ k hk ih =>
      have hh := hstep k hk F ih
      rw [pow_succ]; linarith
  refine ⟨n₀, isLittleO_iff.2 ?_⟩
  intro ε hε
  obtain ⟨n₁,h₁⟩ := eventually_atTop.1 (increment (ε*(r-1)/2) (by positivity))
  let j := max n₀ n₁
  have hm (n : ℕ) (hn : j ≤ n) : U F n ≤ U F j + ε/2*r^n := by
    induction n, hn using Nat.le_induction with
    | base => linarith [show 0 ≤ ε/2*r^j by positivity]
    | succ k hk ih =>
      have h0 := le_trans (le_max_left _ _) hk
      have h1 := le_trans (le_max_right _ _) hk
      have hh := h₁ k h1 F (keep k h0)
      rw [pow_succ]; linarith
  have lim' := lim.eventually_ge_atTop (U F j / (ε/2))
  filter_upwards [eventually_ge_atTop j,lim'] with n hn hh
  have hf := (div_le_iff₀ (by positivity : 0 < ε/2)).mp hh
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hrr,
    abs_of_nonneg (show 0 ≤ ((off (seedField p (S n₀)) p (S n)).card:ℝ) from Nat.cast_nonneg _)]
  change U F n ≤ ε*r^n
  linarith [hm n hn]

end Erdos104.ShellSeed
