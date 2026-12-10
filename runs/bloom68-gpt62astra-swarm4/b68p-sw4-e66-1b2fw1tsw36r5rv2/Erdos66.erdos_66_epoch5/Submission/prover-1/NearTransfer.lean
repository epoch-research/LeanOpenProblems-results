import Submission.PeriodMean
import Submission.NearRange

/-! Transfer full-block estimates for a frozen gate to the actual ordered
stage pair. Both estimates include the incomplete boundary block. -/

noncomputable section
namespace Erdos66.NearMean
open Filter Finset Topology Schedule
variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable {S : Ladder P a r F c pad} {A : Geom.Layout} {lag : ℕ}

def repCount (A : Geom.Layout) (s t n : ℕ) : ℕ := (reps A s t n).card

open Classical in
/-- Weighted mass within the stage pair with a specified gate on the first
endpoint. The weight always uses the two actual global keys. -/
def weighted (S : Ladder P a r F c pad) (lag : ℕ) (A : Geom.Layout) (s t n : ℕ) (Q : ℕ → Prop) : ℝ :=
  ∑ x ∈ (slice A s t n).filter Q, keyWeight S lag A n x

def smoothSum (A : Geom.Layout) (s t n : ℕ) : ℝ := ∑ x ∈ slice A s t n, smooth n x

theorem smoothSum_le (A : Geom.Layout) (s t n : ℕ) : smoothSum A s t n ≤ Real.log n :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ smooth_nonneg ..)).trans (Kernel.rho_convolution_le n)

theorem weighted_mono {s t n : ℕ} {Q R : ℕ → Prop} (h : ∀ x ∈ slice A s t n, Q x → R x) :
    weighted S lag A s t n Q ≤ weighted S lag A s t n R := by
  classical exact sum_le_sum_of_subset_of_nonneg (fun x hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1,h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩) (fun _ _ _ ↦ keyWeight_nonneg ..)

/-- Bridge to a graph on actual ordered edges. Instantiate `T` by the two
`liveAt` gates to use the usual `Layout.mem_edges`, or include more tests to
sum a subgraph. No multiplicities are lost by projection to the first term. -/
theorem sum_edges_eq_weighted {s t n : ℕ} (E : Finset (ℕ × ℕ)) (T : ℕ × ℕ → Prop)
    (hE : ∀ z, z ∈ E ↔ z.1+z.2=n ∧ A.stage z.1=s ∧ A.stage z.2=t ∧ T z) :
    ∑ z ∈ E, (S.keyProb lag A (A.keyAt s z.1):ℝ)*S.keyProb lag A (A.keyAt t z.2) =
      weighted S lag A s t n (fun x ↦ T (x,n-x)) := by
  classical
  symm; unfold weighted
  apply sum_bij (fun x _ ↦ (x,n-x))
  · intro x hx; obtain ⟨h,hg⟩ := mem_filter.mp hx; obtain ⟨hxn,hs,ht⟩ := mem_slice.mp h
    exact (hE _).2 ⟨by dsimp; omega,hs,ht,hg⟩
  · intro x hx y hy he; exact Prod.mk.inj he |>.1
  · rintro ⟨u,v⟩ h; obtain ⟨hn,hs,ht,hg⟩ := (hE _).1 h
    change u+v=n at hn
    have he : n-u=v := by omega
    exact ⟨u,mem_filter.mpr ⟨mem_slice.mpr ⟨by omega,hs,he ▸ ht⟩,he ▸ hg⟩,Prod.ext rfl he⟩
  · intro x hx; obtain ⟨_,hs,ht⟩ := mem_slice.mp (mem_filter.mp hx).1
    simp only [keyWeight,Geom.Layout.key,hs,ht]

/-- A flexible two-sided estimate: no growth assumption on `lo,hi`, and the
predicate `Q` may depend on all the target data. Complete-block hypotheses
are solely on blocks contained in `[0,n]`, but do not impose the stage cut. -/
theorem pair_transfer (H : S.Aligned lag A) (hd : 2 ≤ lag) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ j in atTop, ∀ s t n : ℕ, max s t=j → Adj s t → ∀ (Q : ℕ → Prop) (lo hi : ℝ),
      0 ≤ lo → 0 ≤ hi → (∀ u : ℕ, u+S.B j ≤ n+1 →
        lo*S.B j ≤ densityInv S s t*PeriodMean.raw Q u (S.B j) ∧
        densityInv S s t*PeriodMean.raw Q u (S.B j) ≤ hi*S.B j) →
      lo*(1-δ)^2*(smoothSum A s t n - gap S j*Real.log n) ≤ weighted S lag A s t n Q ∧
      weighted S lag A s t n Q ≤ hi*(1+δ)^2*(smoothSum A s t n + gap S j*Real.log n) := by
  classical
  filter_upwards [eventually_pair_flat H hd hδ hδ',eventually_ge_atTop 2] with j hf hj s t n he hs Q lo hi hl hh hc
  obtain ⟨u,m,hm⟩ := slice_interval H s t n
  have h := hf s t n he hs
  rw [hm] at h
  have hen x (hx : x ∈ Ico u (u+m)) := smooth_le_envelope H hd (he ▸ hj) hs (hm ▸ hx)
  have hcount v (hv : v ∈ Ico u (u+m)) : lo*S.B j ≤ densityInv S s t*PeriodMean.raw Q v (S.B j) ∧
      densityInv S s t*PeriodMean.raw Q v (S.B j) ≤ hi*S.B j := by
    apply hc
    obtain ⟨hvn,_,ht⟩ := mem_slice.mp (hm ▸ hv)
    obtain ⟨h₁,h₂⟩ := hs
    have hb := near_lower H hd hj (show j ≤ t+1 by omega) ht
    have hB : S.B j ≤ S.B (j+1) := S.B_strict.monotone (Nat.le_succ j); omega
  have hb := PeriodMean.interval (S.B_pos j) (smooth_nonneg n) (keyWeight_nonneg (S := S) (lag := lag) (A := A) n)
    (by dsimp [densityInv]; positivity : 0 ≤ densityInv S s t) hl hh (sq_nonneg _) (sq_nonneg _)
    (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _)) hen hcount h
  have he' : (S.B j:ℝ)*(Real.log n / S.B (max s t+1)) = gap S j*Real.log n := by rw [he]; unfold gap; ring
  rw [PeriodMean.total_select] at hb
  simpa only [PeriodMean.total,weighted,smoothSum,hm,he'] using hb

/-- An arbitrarily tiny exceptional density is retained *multiplicatively*,
uniformly over the target and the exceptional predicate. `R` can be a raw
majorant; `Q` need only be covered on the actual stage pair. -/
theorem exceptional_le (H : S.Aligned lag A) (hd : 2 ≤ lag) :
    ∀ᶠ j in atTop, ∀ s t n : ℕ, max s t=j → Adj s t → ∀ (Q R : ℕ → Prop) (ε : ℝ),
      0 ≤ ε → (∀ x ∈ slice A s t n, Q x → R x) → (∀ u : ℕ, u+S.B j ≤ n+1 →
        densityInv S s t*PeriodMean.raw R u (S.B j) ≤ ε*S.B j) →
      weighted S lag A s t n Q ≤ 8*ε*Real.log n := by
  filter_upwards [pair_transfer H hd (δ := 1) one_pos le_rfl] with j hj s t n he hs Q R ε hε hQR hraw
  have hb := (hj s t n he hs R 0 ε le_rfl hε (fun u hu ↦ ⟨by
    rw [zero_mul]; exact mul_nonneg (by dsimp [densityInv]; positivity) (Nat.cast_nonneg _),hraw u hu⟩)).2
  have hg : gap S j ≤ 1 := (div_le_one (by exact_mod_cast S.B_pos _)).2 (by exact_mod_cast S.B_strict.monotone (Nat.le_succ j))
  have hlog := Real.log_natCast_nonneg n
  calc
    _ ≤ _ := (weighted_mono (S := S) (lag := lag) hQR).trans hb
    _ ≤ ε*(1+1)^2*(Real.log n + 1*Real.log n) := by
      gcongr; exact smoothSum_le ..
    _ = _ := by ring

/-- Pulling a residue set back to a full shifted period preserves its size. -/
theorem raw_residues (u C : ℕ) {T : Finset ℕ} (ht : T ⊆ range C) :
    PeriodMean.raw (fun x ↦ x%C ∈ T) u C = T.card := by
  classical
  let _ : DecidablePred (fun x : ℕ ↦ x%C ∈ T) := fun _ ↦ Classical.propDecidable _
  unfold PeriodMean.raw
  refine card_bij (fun x _ ↦ x%C) ?_ ?_ ?_
  · exact fun x hx ↦ (mem_filter.mp hx).2
  · intro x hx y hy eq; exact Nat.mod_injOn_Ico u C (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq
  · intro v hv
    obtain ⟨x,hx,he⟩ := mem_image.mp (Nat.image_Ico_mod u C ▸ ht hv)
    exact ⟨x,mem_filter.mpr ⟨hx,he ▸ hv⟩,he⟩

/-- Residue-set form needing only a cyclic bound and inclusion for *actual*
exceptional summands. No periodicity of the subset itself is assumed. -/
theorem exceptional_residues_le (H : S.Aligned lag A) (hd : 2 ≤ lag) :
    ∀ᶠ j in atTop, ∀ s t n : ℕ, max s t=j → Adj s t → ∀ (Q : ℕ → Prop) (T : Finset ℕ) (ε : ℝ),
      0 ≤ ε → T ⊆ range (S.B j) → (∀ x ∈ slice A s t n, Q x → x%S.B j ∈ T) →
      densityInv S s t*T.card ≤ ε*S.B j → weighted S lag A s t n Q ≤ 8*ε*Real.log n := by
  filter_upwards [exceptional_le H hd] with j hj s t n he hs Q T ε hε hT hQ hc
  exact hj s t n he hs Q _ ε hε hQ (fun u _ ↦ by rwa [raw_residues u _ hT])

end Erdos66.NearMean
