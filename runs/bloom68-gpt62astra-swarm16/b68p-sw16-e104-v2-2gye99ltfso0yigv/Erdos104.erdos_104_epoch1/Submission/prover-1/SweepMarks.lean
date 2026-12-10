import Submission.SweepWindows
set_option autoImplicit false
namespace Erdos104.RankSweep
open Finset
variable {α μ : Type*} {n R : ℕ}
structure Marks (D : Trace α n R) (μ : Type*) where
  all : Finset μ
  time : μ → ℕ
  rank : μ → ℕ
  valid : ∀ e ∈ all, time e < n ∧ rank e + 1 < (D.row (time e)).length
namespace Marks
variable {D : Trace α n R} (M : Marks D μ)
def assigned (K l : ℕ) := M.all.filter fun e => bin K l (M.rank e) = bin K l (M.rank e + 1)
def missed (K l : ℕ) := M.all.filter fun e => bin K l (M.rank e) ≠ bin K l (M.rank e + 1)
def address (K l : ℕ) (e : μ) : Block := (M.time e / K, bin K l (M.rank e))
def owned (K l : ℕ) (b : Block) := (M.assigned K l).filter fun e => M.address K l e = b
def RankCap (H : ℕ) : Prop :=
  ∀ t r, (M.all.filter fun e => M.time e = t ∧ M.rank e = r).card ≤ H
@[simp] theorem mem_owned {e : μ} {K l : ℕ} {b : Block} :
    e ∈ M.owned K l b ↔ e ∈ M.all ∧ bin K l (M.rank e) = bin K l (M.rank e + 1) ∧
      M.address K l e = b := by simp [owned, assigned, and_assoc]
theorem owned_disjoint (K l : ℕ) {b d : Block} (hne : b ≠ d) :
    Disjoint (M.owned K l b) (M.owned K l d) := by
  rw [disjoint_left]; intro e hb hd
  exact hne (((M.mem_owned).mp hb).2.2.symm.trans ((M.mem_owned).mp hd).2.2)
theorem address_valid {e : μ} (he : e ∈ M.all) {K l : ℕ} (hl : l < K) :
    M.address K l e ∈ grid n R K := by
  obtain ⟨ht, hr⟩ := M.valid e he
  exact address_mem_grid ht (lt_trans (Nat.lt_succ_self _) (hr.trans_le (D.bounded _ ht))) hl
theorem sum_owned_card {K l : ℕ} (hl : l < K) :
    ∑ b ∈ grid n R K, (M.owned K l b).card = (M.assigned K l).card := by
  exact (card_eq_sum_card_fiberwise fun _ he => M.address_valid (mem_filter.mp he).1 hl).symm
theorem assigned_add_missed (K l : ℕ) :
    (M.assigned K l).card + (M.missed K l).card = M.all.card := card_filter_add_card_filter_not ..
theorem sum_missed {K : ℕ} (hK : 0 < K) : ∑ l ∈ range K, (M.missed K l).card = M.all.card := by
  let badOffset := fun e : μ => K - 1 - (M.rank e) % K
  calc
    _ = ∑ l ∈ range K, (M.all.filter fun e => badOffset e = l).card := by
      apply sum_congr rfl; intro l hl; congr 1; ext e
      simp only [missed, mem_filter, bin_split_iff (mem_range.mp hl), badOffset]; tauto
    _ = _ := (card_eq_sum_card_fiberwise (s := M.all) (t := range K) (f := badOffset) (by
      intro e _; apply mem_range.mpr; dsimp [badOffset]; omega)).symm
theorem owned_local [DecidableEq α] {K l : ℕ} {b : Block} {e : μ} (he : e ∈ M.owned K l b) :
    M.time e ∈ levelsIn n K b.1 ∧ ∃ h : M.rank e + 1 < (D.row (M.time e)).length,
      (D.row (M.time e))[M.rank e]'(lt_trans (Nat.lt_succ_self _) h) ∈ occupants D.row K l n b ∧
      (D.row (M.time e))[M.rank e + 1]'h ∈ occupants D.row K l n b := by
  obtain ⟨ha, hs, hb⟩ := (M.mem_owned).mp he
  obtain ⟨ht, hr⟩ := M.valid e ha
  subst b
  exact ⟨mem_filter.mpr ⟨mem_range.mpr ht,rfl⟩, hr,
    mem_occupants_iff.mpr ⟨_, ht, rfl, _, by omega, rfl, rfl⟩,
    mem_occupants_iff.mpr ⟨_, ht, rfl, _, hr, hs, rfl⟩⟩
theorem card_owned_le {H K : ℕ} (hcap : M.RankCap H) (hK : 0 < K) (l : ℕ) (b : Block) :
    (M.owned K l b).card ≤ H * K^2 := by
  let f := fun e : μ => (M.time e % K, (M.rank e + l) % K)
  have maps : ∀ e ∈ M.owned K l b, f e ∈ range K ×ˢ range K := fun e _ =>
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hK), mem_range.mpr (Nat.mod_lt _ hK)⟩
  suffices h : (M.owned K l b).card ≤ H * (range K ×ˢ range K).card by simpa [sq] using h
  apply card_le_mul_card_image_of_maps_to maps
  rintro ⟨u,v⟩ _
  apply le_trans _ (hcap (K*b.1 + u) (K*b.2 + v - l))
  apply card_le_card; intro e he
  obtain ⟨hm, hres⟩ := mem_filter.mp he
  obtain ⟨ha, _, hadd⟩ := (M.mem_owned).mp hm
  have h₁ := congrArg Prod.fst hadd; have h₂ := congrArg Prod.snd hadd
  have h₃ := congrArg Prod.fst hres; have h₄ := congrArg Prod.snd hres
  change M.time e / K = b.1 at h₁; change (M.rank e+l)/K = b.2 at h₂
  change M.time e % K = u at h₃; change (M.rank e+l)%K = v at h₄
  have h₅ := Nat.div_add_mod (M.time e) K; rw [h₁, h₃] at h₅
  have h₆ := Nat.div_add_mod (M.rank e+l) K; rw [h₂, h₄] at h₆
  exact mem_filter.mpr ⟨ha, h₅.symm, by omega⟩
end Marks
theorem cheap_good_offset {K m B : ℕ} (hK : 2 ≤ K) (loss cost : ℕ → ℕ)
    (hloss : ∑ l ∈ range K, loss l ≤ m) (hcost : ∑ l ∈ range K, cost l ≤ B) :
    ∃ l < K, 2 * loss l ≤ m ∧ (K-1)*cost l ≤ B := by
  let bad := (range K).filter fun l => m < 2 * loss l
  let good := range K \ bad
  have hone : bad.card ≤ 1 := by
    apply card_le_one.mpr; intro i hi j hj
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi; obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    by_contra hne
    have sub : {i,j} ⊆ range K := by intro k hk; rcases mem_insert.mp hk with rfl|hk; exact hi; simpa [mem_singleton.mp hk] using hj
    have h := (sum_le_sum_of_subset (f := loss) sub).trans hloss
    simp [hne] at h; omega
  have hsize : K-1 ≤ good.card := by
    have h := card_sdiff_add_card_eq_card (filter_subset (fun l => m < 2 * loss l) (range K))
    change good.card + bad.card = _ at h; rw [card_range] at h; omega
  obtain ⟨l, hl, cheap⟩ := good.exists_min_image cost (card_pos.mp (by omega))
  obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hl
  refine ⟨l, mem_range.mp hmem, ?_, ?_⟩
  · exact le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hmem,h⟩)
  · calc
      _ ≤ good.card * cost l := Nat.mul_le_mul_right _ hsize
      _ = ∑ _i ∈ good, cost l := by simp
      _ ≤ ∑ i ∈ good, cost i := sum_le_sum cheap
      _ ≤ B := (sum_le_sum_of_subset (sdiff_subset : good ⊆ range K)).trans hcost
namespace Trace
variable [DecidableEq α] (D : Trace α n R)
theorem exists_offset (M : Marks D μ) {K : ℕ} (hK : 2 ≤ K) :
    ∃ l < K, M.all.card ≤ 2*(M.assigned K l).card ∧ (K-1)*D.load K l ≤ D.budget K := by
  obtain ⟨l, hl, h, cheap⟩ := cheap_good_offset hK (fun l => (M.missed K l).card) (D.load K)
    (M.sum_missed (by omega)).le (D.sum_load_le (by omega))
  exact ⟨l, hl, by have := M.assigned_add_missed K l; omega, cheap⟩
omit [DecidableEq α] in
theorem budget_le (K : ℕ) : D.budget K ≤ (K+n)*R + 2*D.S + (K+R)*D.C := by
  have h : K + (n-1)/K*K ≤ K + n := by have := Nat.div_mul_le_self (n-1) K; omega
  have h' : K*R*(1+(n-1)/K) ≤ (K+n)*R := by
    calc _ = (K+(n-1)/K*K)*R := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ h
  unfold budget; omega
theorem exists_offset_at_scale (M : Marks D μ) {N K : ℕ} (hK : 2 ≤ K) (hKN : K ≤ N)
    (hn : n ≤ N) (hR : R ≤ N) : ∃ l < K,
    M.all.card ≤ 2*(M.assigned K l).card ∧ K*D.load K l ≤ 4*(N^2 + D.S + N*D.C) := by
  obtain ⟨l, hl, keep, cheap⟩ := D.exists_offset M hK
  refine ⟨l, hl, keep, ?_⟩
  have h₁ : K + n ≤ 2*N := by omega
  have h₂ : K + R ≤ 2*N := by omega
  calc
    K * D.load K l ≤ (2*(K-1)) * D.load K l := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((K-1)*D.load K l) := by ring
    _ ≤ 2*((K+n)*R + 2*D.S + (K+R)*D.C) := Nat.mul_le_mul_left _ (cheap.trans (D.budget_le K))
    _ ≤ 2*((2*N)*N + 2*D.S + (2*N)*D.C) := by gcongr
    _ = _ := by ring
end Trace
end Erdos104.RankSweep
