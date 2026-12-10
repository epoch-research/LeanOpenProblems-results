import Submission.CoreGap

/-! Extracting a bounded-size stable shell around a robust seed. -/
open SimpleGraph Finset
open scoped Classical
namespace EGCore
universe u
variable {V : Type*}

/-- A layered shell around the seed `h`. Vertices outside the seed can descend
through at least `k` neighbors to smaller ranks in `B`. -/
def Shells (G : SimpleGraph V) (h B : Finset V) (height k : ℕ) : Prop :=
  h ⊆ B ∧ ∃ rank : V → ℕ, (∀ v ∈ B, rank v ≤ height) ∧ (∀ v ∈ h, rank v = 0) ∧
    ∀ v ∈ B \ h, k ≤ degreeOn G (B.filter (fun w ↦ rank w < rank v)) v

theorem Shells.base (G : SimpleGraph V) (h : Finset V) (k : ℕ) :
    Shells G h h 0 k := by
  exact ⟨by rfl, fun _ ↦ 0, by simp, by simp, by simp⟩

/-- Candidates for the next shell, connected to the current block by many links. -/
noncomputable def outside (G : SimpleGraph V) (S B : Finset V) (k : ℕ) :=
  (S \ B).filter (fun v ↦ k ≤ degreeOn G B v)

theorem Shells.extend {G : SimpleGraph V} {S h B : Finset V} {m k k' : ℕ}
    (hs : Shells G h B m k) (hk : k' ≤ k) :
    Shells G h (B ∪ outside G S B k') (m+1) k' := by
  classical
  obtain ⟨hhB, r, hrB, hrh, hr⟩ := hs
  let r' (x : V) := if x ∈ B then r x else m+1
  refine ⟨hhB.trans Finset.subset_union_left, r', ?_, ?_, ?_⟩
  · intro v hv; dsimp [r']; split_ifs with hv
    · exact (hrB v hv).trans (by omega)
    · rfl
  · intro v hv; simp [r', hhB hv, hrh v hv]
  · intro v hv
    obtain ⟨hBv, hvh⟩ := Finset.mem_sdiff.mp hv
    by_cases hv0 : v ∈ B
    · apply (hk.trans (hr v (Finset.mem_sdiff.mpr ⟨hv0, hvh⟩))).trans
      apply degreeOn_mono
      intro w hw
      obtain ⟨hwB, hwv⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hwB, by simpa [r', hwB, hv0] using hwv⟩
    · have hvX : v ∈ outside G S B k' := (Finset.mem_union.mp hBv).resolve_left hv0
      apply (Finset.mem_filter.mp hvX).2.trans
      exact degreeOn_mono G (fun w hw ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ hw, by simpa [r', hw, hv0] using Nat.lt_succ_of_le (hrB _ hw)⟩) _

/-- Every vertex not in the block or candidates has degree below threshold. -/
theorem outside_sum (G : SimpleGraph V) (S B : Finset V) (k : ℕ) :
    ∑ v ∈ B, degreeOn G ((S \ B) \ outside G S B k) v ≤ S.card * k := by
  classical
  rw [degreeOn_swap]
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ k) ?_) ?_
  · intro v hv
    obtain ⟨hvSB, hvno⟩ := Finset.mem_sdiff.mp hv
    exact le_of_not_ge (by simpa [outside, hvSB] using hvno)
  · rw [Finset.sum_const_nat (m := k) (by simp)]
    exact Nat.mul_le_mul_right k (Finset.card_le_card (Finset.sdiff_subset.trans Finset.sdiff_subset))

private noncomputable def stages (G : SimpleGraph V) (S h : Finset V) (k : ℕ → ℕ) : ℕ → Finset V
  | 0 => h
  | i+1 => (stages G S h k i) ∪ outside G S (stages G S h k i) (k (i+1))

private theorem stage_sub (G : SimpleGraph V) {S h : Finset V} (hh : h ⊆ S) (k : ℕ → ℕ) (i : ℕ) :
    stages G S h k i ⊆ S := by
  induction i with
  | zero => exact hh
  | succ i ih => exact Finset.union_subset ih ((Finset.filter_subset ..).trans Finset.sdiff_subset)

private theorem stage_shells (G : SimpleGraph V) (S h : Finset V) {k : ℕ → ℕ}
    (hk : ∀ i, k (i+1) ≤ k i) (i : ℕ) : Shells G h (stages G S h k i) i (k i) := by
  induction i with
  | zero => exact Shells.base ..
  | succ i ih => exact ih.extend (hk i)

/-- Given a seed of size `n/(2*startDiv b n)` or larger, grow successive
shells with thresholds that are successive large powers of inverse density.
At some stage the candidates for another shell have total size at most an
absolute constant times the current block. The terminal inverse density `L`
still satisfies the prescribed power bound, and every stage is accessible via
at least `n/L` earlier neighbors. -/
theorem extract_shell (q b P : ℕ) (hq : 0 < q) (hb : 0 < b) (hP : 0 < P) :
    ∃ S₀ A : ℕ, 1 ≤ A ∧ ∀ {V : Type u} (G : SimpleGraph V) (S h : Finset V), S₀ ≤ S.card →
      h ⊆ S → S.card ≤ 2 * startDiv b S.card * h.card →
      let n := S.card
      ∃ (B : Finset V) (L m : ℕ),
        B ⊆ S ∧ Shells G h B m (n/L) ∧ m ≤ n.log2 ∧
        startDiv b n ≤ L ∧ 2 ≤ L ∧ L^P ≤ n ∧
        (outside G S B (n/L^((2:ℕ)^q))).card ≤ A*B.card := by
  classical
  obtain ⟨S₀,A,hA,hsch⟩ := divisor_schedule q b P hq
  refine ⟨max S₀ 2,A,hA,?_⟩
  intro V G S h hn hsub hsize n
  have hn2 : 2 ≤ n := le_trans (le_max_right ..) hn
  let u := startDiv b n
  have hu : 2 ≤ u := by
    have hlog : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn2)
    exact le_trans (by omega : 2 ≤ n.log2+1) (Nat.le_self_pow hb.ne' _)
  let L (i : ℕ) := u^((2^q)^i)
  let k (i : ℕ) := n / L i
  have hLpos i : 0 < L i := pow_pos (by omega : 0 < u) _
  have hnext i : L (i+1) = (L i)^(2^q) := by dsimp [L]; rw [pow_succ (2^q), pow_mul]
  have hkle i : k (i+1) ≤ k i := by
    apply Nat.div_le_div_left _ (hLpos i)
    rw [hnext]; exact Nat.le_self_pow (by positivity) _
  obtain ⟨J,hj,hbound⟩ := hsch n (le_trans (le_max_left ..) hn)
  let g (i : ℕ) := (stages G S h k i).card
  obtain ⟨i,hi,hg⟩ := find_small_jump g (n := n) (Finset.card_le_card (stage_sub G hsub k J)) hsize (by omega) hj
  have hmonoL : L i ≤ L J := Nat.pow_le_pow_right (by omega)
     (Nat.pow_le_pow_right (by positivity) hi.le)
  have hboundi : L i ^ P ≤ n := (Nat.pow_le_pow_left hmonoL P).trans hbound
  have h2i : 2^i ≤ L i := by
    have hf : 2 ≤ (2:ℕ)^q := Nat.le_self_pow hq.ne' 2
    have h : i ≤ (2^q)^i := (Nat.lt_two_pow_self (n := i)).le.trans (Nat.pow_le_pow_left hf i)
    exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_le_pow_left hu _)
  have hui : u ≤ L i := Nat.le_self_pow (by positivity) _
  refine ⟨stages G S h k i, L i, i, stage_sub G hsub k i, stage_shells G S h hkle i,
    (Nat.le_log2 (by omega)).mpr (h2i.trans <| (Nat.le_self_pow hP.ne' _).trans hboundi),
    hui, hu.trans hui, hboundi, ?_⟩
  calc
    _ ≤ g (i+1) := by
      apply Finset.card_le_card
      change _ ⊆ _ ∪ outside G S _ (n / L (i+1))
      rw [hnext]; exact Finset.subset_union_right
    _ ≤ A*g i := hg


/-- The exceptional source terminals outside the degree cap are few when the
next-shell demand threshold is `n / L^F`. -/
theorem shell_hub_bound (G : SimpleGraph V) (S B : Finset V) (L F c r : ℕ)
    (hL : 0 < L) (hexp : c+r ≤ F) :
    let n := S.card
    let X := outside G S B (n/L^F)
    let ext := (S \ B) \ X
    let Z := hubs G B ext (n/L^c)
    Z.card * L^r ≤ n := by
  intro n X ext Z
  have hcnt := outside_sum G S B (n/L^F)
  have hpress := hubs_pressure G B ext (n/L^c)
  have z : Z.card * (n/L^c+1) ≤ n * (n/L^F) := hpress.trans hcnt
  by_cases hn : n = 0
  · simp [hn] at z ⊢
    exact Or.inl z
  have fpos : ∀ p : ℕ, 0 < L^p := fun _ ↦ pow_pos hL _
  have hpow : L^c*L^r ≤ L^F := by rw [← pow_add]; exact Nat.pow_le_pow_right hL hexp
  have hl : (n/L^F)*(L^c * L^r) ≤ n :=
    (Nat.mul_le_mul_left _ hpow).trans (Nat.div_mul_le_self ..)
  have hf : n ≤ L^c*(n/L^c+1) := (Nat.lt_mul_div_succ _ (fpos c)).le
  apply Nat.le_of_mul_le_mul_left (c := n) _ (by omega)
  calc
    _ ≤ (L^c * (n/L^c+1)) * (Z.card * L^r) := Nat.mul_le_mul_right _ hf
    _ = (Z.card * (n/L^c+1)) * (L^c * L^r) := by ring
    _ ≤ (n * (n/L^F)) * (L^c * L^r) := Nat.mul_le_mul_right _ z
    _ = n * ((n/L^F) * (L^c * L^r)) := by ring
    _ ≤ n*n := Nat.mul_le_mul_left _ hl

end EGCore
