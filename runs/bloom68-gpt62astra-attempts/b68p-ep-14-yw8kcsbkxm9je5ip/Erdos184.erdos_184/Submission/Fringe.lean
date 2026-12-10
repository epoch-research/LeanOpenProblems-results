import Submission.FringePair
import Submission.SmallCover

/-!
# Preparing the fringe for routing

Pay for edges incident to high-degree vertices by the small-cover bound.
Split the remaining graph into a linear number of short paths, then trim
and match them. Its bounded degree controls the load and the unmatched edge mass.
-/

namespace EG184.Local

set_option exponentiation.threshold 1100

/-- Double counting gives at most `2*t^185` heavy vertices, small enough
for the fifth-power cover bound. -/
private lemma fringe_heavy_pow {t : ℕ} (ht : 2 ≤ t) (H : Finset ℕ) (F : Edges)
    (hF : F.card ≤ t^1030) (hdeg : ∀ v ∈ H, t^845 ≤ degree F v) : H.card^5 ≤ t^1000 := by
  have hpos : 0 < t := by omega
  have hinc : H.card * t^845 ≤ F.card * 2 := by
    apply Finset.card_mul_le_card_mul (fun (v : ℕ) (e : Edge) => v ∈ e) hdeg
    intro e _
    have hsub : Finset.bipartiteBelow (fun (v : ℕ) (e : Edge) => v ∈ e) H e ⊆ e.toFinset :=
      fun _ h => Sym2.mem_toFinset.mpr (Finset.mem_filter.mp h).2
    exact (Finset.card_le_card hsub).trans (by rw [Sym2.card_toFinset]; split <;> decide)
  have hsize : H.card ≤ 2*t^185 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 845)
    calc
      _ ≤ F.card * 2 := hinc
      _ ≤ t^1030 * 2 := Nat.mul_le_mul_right _ hF
      _ = (2*t^185)*t^845 := by rw [Nat.mul_assoc, ← pow_add, Nat.mul_comm]
  have h186 : H.card ≤ t^186 := calc
    _ ≤ 2*t^185 := hsize
    _ ≤ t*t^185 := Nat.mul_le_mul_right _ ht
    _ = _ := (pow_succ' t 185).symm
  calc
    _ ≤ (t^186)^5 := Nat.pow_le_pow_left h186 5
    _ = t^930 := (pow_mul t 186 5).symm
    _ ≤ _ := Nat.pow_le_pow_right hpos (by decide : 930 ≤ 1000)

private lemma fringe_heavy_split {t : ℕ} (ht : 2 ≤ t) {A : Finset ℕ} {F : Edges}
    (hlo : t^1000 ≤ A.card) (hF : F.card ≤ t^1030) (hs : Supported A F) (hl : Loopless F) :
    ∃ X : Edges, X ⊆ F ∧ cost X ≤ 10*A.card ∧ ∀ v, degree (F \ X) v ≤ t^845 := by
  let H := A.filter fun v => t^845 < degree F v
  let X := F.filter fun e => ∃ v ∈ H, v ∈ e
  have hH : H.card^5 ≤ A.card :=
    (fringe_heavy_pow ht H F hF (fun _ hv => (Finset.mem_filter.mp hv).2.le)).trans hlo
  have hX : X ⊆ F := Finset.filter_subset ..
  refine ⟨X,hX,SmallCover.cost_le_linear_of_pow_five_le (Finset.filter_subset .. : H ⊆ A)
    (Supported.mono hs Finset.Subset.rfl hX) (Loopless.mono hl hX) (fun _ h => (Finset.mem_filter.mp h).2) hH,?_⟩
  intro v
  by_contra! h
  have hd : degree (F \ X) v ≤ degree F v := Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hpos : 0 < ((F \ X).filter (v ∈ ·)).card := (Nat.zero_le _).trans_lt h
  obtain ⟨e,he⟩ := Finset.card_pos.mp hpos
  obtain ⟨hb,hv⟩ := Finset.mem_filter.mp he
  obtain ⟨hf,hx⟩ := Finset.mem_sdiff.mp hb
  have hvH : v ∈ H := Finset.mem_filter.mpr ⟨hs e hf v hv,h.trans_le hd⟩
  exact hx (Finset.mem_filter.mpr ⟨hf,v,hvH,hv⟩)

/-- Index pairs times vertices per path times visits per vertex times edges per path. -/
private lemma fringe_unmatched_bound {t : ℕ} (ht : 0 < t) :
    t^2*t^2*((t^40+1)*t^845)*t^40 ≤ 2*t^1000 := calc
  _ ≤ t^2*t^2*((2*t^40)*t^845)*t^40 := by
    gcongr
    have := Nat.one_le_pow 40 t ht
    omega
  _ = 2*(t^2*t^2*t^40*t^845*t^40) := by ac_rfl
  _ = 2*t^929 := by simp only [← pow_add]
  _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide : 929 ≤ 1000))

/-- Prepare short fringe paths as single- and double-path jobs. The upper
scale bound and containment of the terminals are included for the local
piece interface; neither is needed by the construction. -/
theorem prepare_fringe {t : ℕ} (ht : 1000 ≤ t) {A V T : Finset ℕ} {F : Edges} {idx tag : ℕ → ℕ}
    (hlo : t^1000 ≤ A.card) (_hhi : A.card ≤ 2*t^1000) (hVA : V ⊆ A) (_hTA : T ⊆ A)
    (hs : Supported V F) (hl : Loopless F) (hc : Covers T F) (hF : F.card ≤ t^1030)
    (hidx : ∀ x ∈ T, idx x < t^2) (hsame : ∀ x ∈ T, ∀ y ∈ T, idx x = idx y → tag x = tag y) :
    ∃ J : List Job, Prepared V T tag F J (6*A.card) (t^845) (40*A.card) := by
  have ht' : 0 < t := by omega
  obtain ⟨X,hXF,hXcost,hdeg⟩ := fringe_heavy_split (by omega : 2 ≤ t) hlo hF
    (Supported.mono hs hVA Finset.Subset.rfl) hl
  let B := F \ X
  have hBF : B ⊆ F := Finset.sdiff_subset
  have hsmall : B.card ≤ t^40*A.card := calc
    _ ≤ F.card := Finset.card_le_card hBF
    _ ≤ t^1030 := hF
    _ ≤ t^1040 := Nat.pow_le_pow_right ht' (by decide : 1030 ≤ 1040)
    _ = t^40*t^1000 := pow_add t 40 1000
    _ ≤ _ := Nat.mul_le_mul_left _ hlo
  obtain ⟨P,hP⟩ := FringeConstruction.short_terminal_paths (pow_pos ht' 40) (Finset.card_le_card hVA) hsmall
    (Supported.mono hs Finset.Subset.rfl hBF) (Loopless.mono hl hBF) (fun e he => hc e (hBF he))
  obtain ⟨J,hJ⟩ := hP.prepare hdeg hidx hsame
  refine ⟨J,⟨hJ.good,hJ.nodup,hJ.sub.trans hBF,by have := hJ.count; omega,hJ.load,?_⟩⟩
  have hx : X ⊆ F \ jobEdges J := fun _ h => Finset.mem_sdiff.mpr
    ⟨hXF h,fun hj => (Finset.mem_sdiff.mp (hJ.sub hj)).2 h⟩
  have heq : (F \ jobEdges J) \ X = B \ jobEdges J := by
    ext e; simp only [B, Finset.mem_sdiff]; tauto
  have hw := cost_split hx
  rw [heq] at hw
  have hrest := hJ.waste
  have hspill := fringe_unmatched_bound ht' |>.trans (Nat.mul_le_mul_left 2 hlo)
  omega

end EG184.Local
