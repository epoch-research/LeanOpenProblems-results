import Submission.Proof.Grid15ActualBox

/-! # The signed extension sum to raw common-band fits

Finite interface between the rank calculation and the independent entropy,
shape and score estimates. All parameters used by the decoder are integers or
fixed functions of the externally fixed `L,k`. The finite set on which the
answer is assessed can be any superset of the specified prime band.
-/

namespace Actual15
open Finset Filter Real Grid15 Grid15.Box Box8 Pass31

abbrev Word := (s : ℕ) → ZMod s
noncomputable def microT (k : ℕ) := 100*(k:ℝ)
def needArity (k : ℕ) := 120*k+4
noncomputable def capArity (B : ℝ) (k : ℕ) := ⌈3*B/microT k⌉₊
noncomputable def boxOnset (k : ℕ) := (1.1*(2:ℝ)^(needArity k)+1)*microT k

/-- The signed forest sum in the true integer-translated interval. -/
noncomputable def errSum (L : ℝ) (k M w : ℕ) (x : ℤ) : ℝ :=
  let s : State := ⟨M,w,false⟩
  ∑ ps ∈ s.targetPaths (microT k*Real.log L), ∑ qs ∈ (extendLower s (L^k) ps).paths,
    (-1:ℝ)^qs.length * discrepancy M x ps qs.prod

/-- The proposed word is correct at these actual offsets modulo the target. -/
def hits (S : Finset ℕ) (W : Word) (x : ℤ) : Finset ℕ := S.filter (fun p => W p = -(x : ZMod p))

def HasBand (S : Finset ℕ) (L : ℝ) (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → L^(40*(k:ℝ)) ≤ (p:ℝ) → (p:ℝ) ≤ L^(60*(k:ℝ)) → p∈S

/-- A single word works for every set containing the whole common prime band. -/
def RawFit (cat : Finset Word) (L : ℝ) (k : ℕ) (x : ℤ) : Prop :=
  ∃ W ∈ cat, ∀ S, HasBand S L k → L^(-3*(k:ℝ)) ≤ ∑ p ∈ hits S W x, 1/(p:ℝ)

/-- The signature, integer cutoff, cofactor, sign, rank and sampled pairs index one
label-free model. Coefficients are NOT additional fields in the tag. -/
noncomputable def modelWord (L : ℝ) (k M w : ℕ) (g : Tuple) (j : ℕ) (b : Bool)
    (u rank : ℕ) (D : Fin g.n → Finset (ℕ × ℕ)) : Word :=
  wordOfNames (names M w k L (microT k)) muLength M g j b u rank D

/-- Finite capacity, stated only for actual bounded tags. The target and sample
dyads are full bins, not label-dependent selections. -/
def Admits (cat : Finset Word) (L B : ℝ) (k H : ℕ) : Prop :=
  ∀ M w : ℕ, 2 ≤ M → (M:ℝ) ≤ 2*L^(1.1*B) → w ≤ M →
    ∀ g : Tuple, g.n ≤ H →
    ∀ j : ℕ, 0 < j → j ≤ M^2 → ∀ b : Bool, ∀ rank : ℕ, rank ≤ 2*M →
    ∀ G : Fin g.n → Finset ℕ, (∀ i, (G i).card = ⌊Real.sqrt L⌋₊) →
    (∀ i p, p ∈ G i → p ≤ M) → ∀ x : ℤ,
      (∀ i p, p ∈ G i → 0 < p) → modelWord L k M w g j b (x : ZMod j).val rank (honestGraph G x) ∈ cat

lemma BoxShape_target_subset {g : Tuple} {M Hmin H k : ℕ} {L : ℝ} (S : Finset ℕ)
    (hS : HasBand S L k) (h : BoxShape L (microT k) Hmin H M g) : g.target ⊆ S := by
  intro p hp
  obtain ⟨hl,hr⟩ := (mem_Ico.mp (mem_filter.mp hp).1)
  have h₁ : (2:ℝ)^g.last ≤ p := by exact_mod_cast hl
  have h₂ : (p:ℝ) ≤ (2:ℝ)^(g.last+1) := by exact_mod_cast hr.le
  have hl' : 0.40*microT k = 40*(k:ℝ) := by unfold microT; ring
  have hr' : 0.60*microT k = 60*(k:ℝ) := by unfold microT; ring
  exact hS p (Grid15.Box.mem_primeDyad.mp hp).1 (hl' ▸ h.last_lo.trans h₁) (hr' ▸ h₂.trans h.last_hi)

/-- Elementary real/natural geometry of one all-cell grid. The cofactor cap includes
INVALID tuples, as required by the energy argument. -/
structure Geo (L : ℝ) (M H j : ℕ) (g : Tuple) : Prop where
  j_bound : j ≤ M^2
  sample_pos : 0 < ⌊Real.sqrt L⌋₊
  sample_le : ∀ i, ⌊Real.sqrt L⌋₊ ≤ (g.axes i).card
  target_le : g.target.card ≤ ⌊Real.sqrt L⌋₊^g.n
  height : ∀ t∈Fintype.piFinset g.axes, shiftStep j t ≤ M^(H+2)

/-- The finite square-energy to harmonic-score scalar, in the form needed by
`RawFit`. Both the alphabet and the actual prime dyad vary. -/
def Recalls (L : ℝ) (M H k : ℕ) (x : ℤ) (g : Tuple) : Prop :=
  ∀ W : Word,
  let J : ℝ := Nat.log 2 (2*M^(H+2))
  (L^(-1.1*(k:ℝ)) * g.target.card)^2 ≤ ↑(hits g.target W x).card *
        (alphabet g * (1+Real.log (alphabet g))^3 * (J+J^g.n)) →
    L^(-3*(k:ℝ)) ≤ ∑ p ∈ hits g.target W x, 1/(p:ℝ)

/-- Finite application on one actually selected box, then enlarge to the prescribed
common prime band. The catalog, geometry, scalar recall and achieved bias are
separate so none can use the hidden origin to choose a new dictionary. -/
theorem rawFitOfBox {L B Q : ℝ} {M w Hmin H k j : ℕ} {g : Tuple} {b : Bool} {x : ℤ}
    {cat : Finset Word} (hL : 0 < L) (hM : 2 ≤ M) (hMcap : (M:ℝ) ≤ 2*L^(1.1*B))
    (hw : w ≤ M) (hcat : Admits cat L B k H)
    (h : HasBox (names M w k L (microT k)) muLength M Hmin H k L (microT k) Q x g j b)
    (hb : L^(-1.1*(k:ℝ)) ≤ bias M H k L Q g.last)
    (hgeo : Geo L M H j g) (hrec : Recalls L M H k x g) : RawFit cat L k x := by
  obtain ⟨G,hG,hcard,rank,hr,hrc⟩ := rankOfBox h hgeo.sample_pos hgeo.sample_le
    hgeo.target_le hgeo.height (rpow_nonneg hL.le _) hb
  let W := modelWord L k M w g j b (x : ZMod j).val rank (honestGraph G x)
  have hr' : rank ≤ 2*M := (mem_Icc.mp hr).2.trans (alphabet_le_two_M h.shape h.volume_pos)
  refine ⟨W,hcat M w hM hMcap hw g (Nat.le_of_succ_le h.shape.arity_hi) j h.cofactor_pos hgeo.j_bound b
    rank hr' G hcard (fun i p hp => h.shape.axis_cap i p (hG i hp)) x
    (fun i p hp => (Grid15.Box.mem_primeDyad.mp (hG i hp)).1.pos), ?_⟩
  intro S hS
  have h₁ := hrec W (by simpa only [W,modelWord,hits] using hrc)
  apply h₁.trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  exact filter_subset_filter _ (BoxShape_target_subset S hS h.shape)

/-- Verifier-facing fixed-logarithmic-parameter predicate. The word list is
fixed before every row, and the choice of the successful word comes before
the choice of the common-band evaluation set. -/
def CatalogAt (L B : ℝ) (k : ℕ) : Prop :=
  ∃ cat : Finset Word, (cat.card:ℝ) ≤ Real.exp (L^(0.6:ℝ)) ∧
    ∀ M w : ℕ, ∀ x : ℤ, (State.mk M w false).Good →
      L^B/2 ≤ (M:ℝ) → (M:ℝ) ≤ 2*L^(1.1*B) →
      (M:ℝ)/(Real.log M)^2 ≤ |errSum L k M w x| → RawFit cat L k x

/-- Exact finite occurrence of the extension selector. Reusable for any `Q`
with the stated forcing strength. -/
theorem boxOfErr {L B : ℝ} {k M w : ℕ} (x : ℤ) (hk : 0 < k) (hL : 1 ≤ L)
    (hlarge : Real.exp (25*Real.log 2/microT k) ≤ L) (hB : boxOnset k ≤ B)
    (hs : (State.mk M w false).Good) (hlo : L^B/2 ≤ (M:ℝ)) (hhi : (M:ℝ) ≤ 2*L^(1.1*B))
    {Q : ℝ} (hQ : 0 < Q) (herr : Q ≤ |errSum L k M w x|) :
    ∃ g j b, HasBox (names M w k L (microT k)) muLength M (needArity k) (capArity B k) k L
      (microT k) Q x g j b := by
  let s : State := ⟨M,w,false⟩
  have hM : 0 < M := by
    have hw : w ≤ M := Nat.cast_le.mp (show (w:ℝ) ≤ M from hs.2)
    exact zero_lt_two.trans_le (hs.1.trans hw)
  have ht : 0 < microT k := by unfold microT; positivity
  exact select_extension_box (s := s) x hM (zero_lt_one.trans_le hL) hQ (one_le_pow₀ hL)
    (by change (M:ℝ) ≤ M+1; linarith) le_rfl
    (fun _ hp => micro_gridPathShape ht hB hlarge hs hlo hhi hp) herr

/-- Fixed-scale composition: all the quantified obligations in this lemma concern
only entropy, full dyads, real scalar room; no independent main asymptotic, sieve
or inverse hypotheses are hidden between the input forest error and actual words. -/
theorem catalogAt_of_bounds {k : ℕ} (hk : 0 < k) {B : ℝ} (hB₀ : 0 ≤ B) (hB : boxOnset k ≤ B)
    (hcat : ∀ᶠ L:ℝ in atTop, ∃ cat : Finset Word,
      (cat.card:ℝ) ≤ Real.exp (L^(0.6:ℝ)) ∧ Admits cat L B k (capArity B k))
    (hgeo : ∀ᶠ L:ℝ in atTop, ∀ M : ℕ, L^B/2 ≤ (M:ℝ) → (M:ℝ) ≤ 2*L^(1.1*B) →
      ∀ (g : Tuple) (j : ℕ), BoxShape L (microT k) (needArity k) (capArity B k) M g →
        (j:ℝ)*g.scale ≤ (M:ℝ)*L^k → Geo L M (capArity B k) j g)
    (hrec : ∀ᶠ L:ℝ in atTop, ∀ M : ℕ, 2 ≤ M → (M:ℝ) ≤ 2*L^(1.1*B) →
      ∀ (g : Tuple), BoxShape L (microT k) (needArity k) (capArity B k) M g → ∀ x : ℤ,
        Recalls L M (capArity B k) k x g) : ∀ᶠ L : ℝ in atTop, CatalogAt L B k := by
  filter_upwards [hcat,hgeo,hrec,eventually_bias_micro k (capArity B k) hk hB₀,
    eventually_ge_atTop (1:ℝ), eventually_ge_atTop (Real.exp (25*Real.log 2/microT k))]
    with L h₁ h₂ h₃ h₄ hL hlarge
  obtain ⟨cat,hc,hcat'⟩ := h₁
  refine ⟨cat,hc,?_⟩
  intro M w x hs hlo hhi herr
  have hw : w ≤ M := Nat.cast_le.mp (show (w:ℝ) ≤ M from hs.2)
  have hM := hs.1.trans hw
  have hm : 0 < M := zero_lt_two.trans_le hM
  have hlog := log_pos (show (1:ℝ) < M by exact_mod_cast hM)
  let Q := (M:ℝ)/(Real.log M)^2
  have hQ : 0 < Q := div_pos (Nat.cast_pos.mpr hm) (sq_pos_of_pos hlog)
  obtain ⟨g,j,b,h⟩ := boxOfErr x hk hL hlarge hB hs hlo hhi hQ herr
  have hl' : 0.40*microT k = 40*(k:ℝ) := by unfold microT; ring
  have hb := h₄ M hm hhi Q (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos hlog)
    (pow_le_pow_left₀ hlog.le (show Real.log M ≤ 2*(1+Real.log M) by linarith) 2)) g.last (hl' ▸ h.shape.last_lo)
  exact rawFitOfBox (zero_lt_one.trans_le hL) hM hhi hw hcat' h hb (h₂ M hlo hhi g j h.shape h.cofactor_scale)
    (h₃ M hM hhi g h.shape x)

end Actual15
