import Submission.R970.AnnularEuler10

/-! # Sieve of the physical rows on each off-source column -/
namespace Erdos970.Annulus
open Fundamental Finset Filter Real Topology
noncomputable section

/-- `start=0` gives `[0,H)`, `start=1` gives `(0,H]`. -/
def lane (start H d r : ℕ) := (Ico start (start+H)).filter (fun n => n ≡ r [MOD d])

def hitMask (P : Finset ℕ) (b : ℕ → ℕ) (n : ℕ) := P.filter fun p => n ≡ b p [MOD p]

def markedSites (start H d r : ℕ) (b : ℕ → ℕ) (F E : Finset ℕ) := (lane start H d r).filter
  (fun n => (∀ p ∈ F, ¬ n ≡ b p [MOD p]) ∧ ∃ p ∈ E, n ≡ b p [MOD p])

def joint (start H d r : ℕ) (b : ℕ → ℕ) (h : ℕ) :=
  (lane start H d r).filter fun n => ∀ p ∈ h.primeFactors, n ≡ b p [MOD p]

lemma miss_mask {P F : Finset ℕ} (hF : F ⊆ P) (b : ℕ → ℕ) (n : ℕ) :
    Disjoint F (hitMask P b n) ↔ ∀ p ∈ F, ¬n ≡ b p [MOD p] := by
  simp only [disjoint_left,hitMask,mem_filter]
  exact ⟨fun hf p hp hh => hf hp ⟨hF hp,hh⟩,fun hf p hp hh => hf p hp hh.2⟩

lemma hit_mask {P F : Finset ℕ} (hF : F ⊆ P) (b : ℕ → ℕ) (n : ℕ) :
    F ⊆ hitMask P b n ↔ ∀ p ∈ F, n ≡ b p [MOD p] :=
  ⟨fun h _p hp => (mem_filter.mp (h hp)).2, fun h p hp => mem_filter.mpr ⟨hF hp,h p hp⟩⟩

private theorem total_marked {γ : Type*} (G : Finset γ) (d r : γ → ℕ) (start H : ℕ)
    (b : ℕ → ℕ) (F E : Finset ℕ) :
    weighted (G.sigma fun g => lane start H (d g) (r g)) (fun _ => 1)
        (fun i => hitMask (F∪E) b i.2) (marked F E) =
      ∑ g ∈ G, ((markedSites start H (d g) (r g) b F E).card:ℝ) := by
  rw [weighted,Finset.sum_sigma]
  simp only [one_mul,marked,
    miss_mask (subset_union_left : F ⊆ F ∪ E), miss_mask (subset_union_right : E ⊆ F ∪ E),
    not_forall, exists_prop, not_not, Finset.sum_boole, markedSites]

private theorem total_joint {γ : Type*} (G : Finset γ) (d r : γ → ℕ) (start H : ℕ)
    (b : ℕ → ℕ) (P : Finset ℕ) (h : ℕ) (hh : h.primeFactors ⊆ P) :
    forced (G.sigma fun g => lane start H (d g) (r g)) (fun _ => 1)
        (fun i => hitMask P b i.2) h = ∑ g ∈ G, ((joint start H (d g) (r g) b h).card:ℝ) := by
  classical
  rw [forced,weighted,Finset.sum_sigma]
  simp only [one_mul,allHit,hit_mask hh,sum_boole,joint]

/-- Mean over true residue counts on a complete column. No assertions about
how the rows behave individually. Empty meshes are permitted. -/
def Discrepancy {γ : Type*} (G : Finset γ) (start H : ℕ) (d r : γ → ℕ) (b : ℕ → ℕ)
    (P : Finset ℕ) (D : ℕ) (err : ℝ) : Prop :=
  ∀ h, Squarefree h → h.primeFactors ⊆ P → h ≤ D →
    |(∑ g ∈ G, ((joint start H (d g) (r g) b h).card : ℝ)) -
      ∑ g ∈ G, (H:ℝ) / (d g * h : ℕ)| ≤ G.card*err

/-- The transfer itself before choosing the analytic scale; signed site
polynomials and forced counts are over one common, unaltered residue word. -/
theorem column_transfer {γ : Type*} {G : Finset γ} {d r : γ → ℕ} {start H : ℕ}
    {b : ℕ → ℕ} {F E : Finset ℕ} {D : ℕ} {eps err : ℝ}
    (B : Bracket F D eps) (U : Bracket (F∪E) D eps) (he : 0 ≤ err)
    (herr : Discrepancy G start H d r b (F∪E) D err) :
    (∑ g ∈ G, (H:ℝ)/d g) * ((1-eps)*euler F - (1+eps)*euler (F∪E)) -
        2 * D * (G.card*err) ≤ ∑ g ∈ G, ((markedSites start H (d g) (r g) b F E).card:ℝ) := by
  let A := G.sigma fun g => lane start H (d g) (r g)
  let hit := fun i : Sigma (fun _ : γ => ℕ) => hitMask (F∪E) b i.2
  let X := ∑ g ∈ G, (H:ℝ)/d g
  have hX : 0 ≤ X := sum_nonneg (fun _ _ => by positivity)
  have h := B.transfer_marked (A:=A) (hit:=hit) (w:=fun _ => 1) U (fun _ _ => zero_le_one)
    hX (mul_nonneg (Nat.cast_nonneg G.card) he)
  rw [← total_marked]
  apply h
  intro j hsq hfac hj
  rw [total_joint G d r start H b (F∪E) j hfac]
  have hsum : X/j = ∑ g ∈ G, (H:ℝ)/(d g * j : ℕ) := by
    simp [X,sum_div,Nat.cast_mul,div_div]
  simpa only [hsum] using herr j hsq hfac hj

/-- On every sufficiently large micro-slab the same fixed exponent in the
forced-class discrepancy implies an absolute positive rate for the actual
marks. Both constants precede the choice of micro-slab and all column data. -/
theorem off_column {γ : Type*} : ∃ J : ℕ, ∃ c > (0:ℝ), ∀ᶠ Q : ℝ in atTop,
    ∀ (G : Finset γ) (start H : ℕ) (d r : γ → ℕ) (b : ℕ → ℕ),
    (∀ g ∈ G, Q ≤ (H:ℝ)/d g) →
    Discrepancy G start H d r b (inner Q ∪ marks Q) (⌊Q⌋₊^J) ((Q^J)⁻¹) →
    c*(Q/log Q)*G.card ≤ ((∑ g ∈ G, (markedSites start H (d g) (r g) b (inner Q) (marks Q)).card : ℕ):ℝ) := by
  obtain ⟨η,hη,J,hJ⟩ := eventually_brackets
  refine ⟨J,η/2,by positivity,?_⟩
  filter_upwards [hJ,eventually_ge_atTop (2:ℝ),
    (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).bound (c:=η/4) (by positivity)]
    with Q hB hQ hgrowth
  obtain ⟨B,U,hgain⟩ := hB
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < log Q := log_pos (by linarith)
  have hsize : 2*log Q ≤ (η/2)*Q := by
    simp only [rpow_one,Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos hQ0] at hgrowth
    linarith only [hgrowth]
  intro G start H d r b hrow herr
  have hX : (G.card:ℝ)*Q ≤ ∑ g ∈ G, (H:ℝ)/d g := by
    simpa using sum_le_sum hrow
  have hp := column_transfer B U (inv_nonneg.mpr (pow_nonneg hQ0.le J)) herr
  let gain := (1-1/1000)*euler (inner Q) - (1+1/1000)*euler (inner Q ∪ marks Q)
  change η/log Q ≤ gain at hgain
  have hgood := mul_le_mul hX hgain (div_pos hη hlog).le
    (sum_nonneg (s:=G) (f:=fun g => (H:ℝ)/d g) (fun _ _ => by positivity))
  have herr' : (⌊Q⌋₊^J:ℕ)*(Q^J)⁻¹ ≤ (1:ℝ) := by
    rw [Nat.cast_pow,← div_eq_mul_inv,div_le_one (pow_pos hQ0 _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hQ0.le) J
  have he : 2*(⌊Q⌋₊^J:ℕ)*(G.card*(Q^J)⁻¹) ≤ 2*G.card := by
    calc
      _ = 2*G.card*((⌊Q⌋₊^J:ℕ)*(Q^J)⁻¹) := by ring
      _ ≤ 2*G.card*1 := mul_le_mul_of_nonneg_left herr' (by positivity)
      _ = _ := by ring
  have hh : 2 ≤ (η/2)*(Q/log Q) := by
    rw [← mul_div_assoc,le_div_iff₀ hlog]; linarith only [hsize]
  push_cast
  refine le_trans ?_ hp
  change _ ≤ _ * gain - _
  have hr := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg G.card)
  simp only [div_eq_mul_inv] at hgood hr ⊢
  linarith only [hgood,hr,he]

end
end Erdos970.Annulus
