import Submission.Code
import Submission.PairCounts

/-! # Matching diagrams and bounding the palettes of their columns -/
namespace Erdos66.Book
open Real Filter Finset

/-- Moving to a later route adds at least the earlier route to the initial segment. -/
private lemma indexOf_strict (s : Finset ℤ) : StrictMonoOn (indexOf s) s := by
  intro x hx y _ hxy
  unfold indexOf
  refine card_lt_card ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨hz, hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz, hzx.trans hxy⟩
  · intro h
    exact lt_irrefl x (mem_filter.mp (h (mem_filter.mpr ⟨hx, hxy⟩))).2

theorem matched {B : Book} {τ u : Table} {f : Bool} {a b : ℕ} {n n' : ℤ}
    (h : B.diagram τ u f a b n = B.diagram τ u f a b n') : B.Matched τ u f a b n n' := by
  classical
  have hm (x : ℤ) (hx : x ∈ B.routes τ f a b n) :
      ∃ y ∈ B.routes τ f a b n', indexOf (B.routes τ f a b n) x = indexOf (B.routes τ f a b n') y ∧
        B.record τ u a b n x = B.record τ u a b n' y := by
    have hx' : (indexOf (B.routes τ f a b n) x, B.record τ u a b n x) ∈ B.diagram τ u f a b n :=
      mem_image_of_mem _ hx
    rw [h] at hx'
    obtain ⟨y, hy, he⟩ := mem_image.mp hx'
    exact ⟨y, hy, Prod.mk.inj he.symm⟩
  choose! r hr hi hrec using hm
  refine ⟨r, fun x hx ↦ ⟨hr x hx, hrec x hx⟩, ?_⟩
  intro x hx y hy he
  apply (indexOf_strict _).injOn hx hy
  rw [hi x hx, hi y hy, he]

variable {B : Book} {q : Params} {a b i : ℕ} {τ u : Table} {f : Bool} {n x : ℤ}

private lemma route_info (hx : x ∈ B.routes τ f a b n) :
    x % (B.moduli (B.common a b) : ℤ) = x ∧ B.joint τ a b n x := by
  simp only [routes, paths, Ctr, mem_filter, mem_Ico] at hx
  obtain ⟨⟨⟨hl, hu⟩, hj⟩, _⟩ := hx
  exact ⟨Int.emod_eq_of_lt hl hu, hj⟩

private lemma routes_bound (h : B.Adjacent q a b) (τ : Table) (f : Bool) (n : ℤ) :
    #(B.routes τ f a b n) ≤ q.G := by
  refine le_trans ?_ (h.win.bran_le h.win.common_sub)
  refine branch_card (joint_branch h.win h.toAligned τ n) _ (fun _ hx ↦ (route_info hx).2) ?_
  intro x hx y hy hxy
  have he := (B.same_iff _ _ _).mp hxy
  rwa [(route_info hx).1, (route_info hy).1] at he

private lemma load_eq_bran (B : Book) (I : Finset ℕ) (i : ℕ) :
    B.load I i = B.bran (insert i (B.pred I i)) := by
  have hi : i ∉ B.pred I i := by simp [pred]
  unfold load bran
  rw [prod_insert hi, mul_comm]

private lemma load_band_le (h : B.Window q a b) (hi : i ∈ B.band a b) :
    B.load (B.band a b) i ≤ q.G := by
  rw [load_eq_bran]
  exact h.bran_le (insert_subset hi (filter_subset ..))

private lemma load_common_le (h : B.Window q a b) (i : ℕ) :
    B.load (B.common a b) i ≤ B.load (B.band a b) i := by
  apply Nat.mul_le_mul_right
  exact prod_le_prod_of_subset_of_one_le' (filter_subset_filter _ h.common_sub) fun j hj _ ↦
    Nat.mul_pos (by decide) (h.cap1 j (mem_filter.mp hj).1)

/-- A digit together with its predecessors is closed under taking predecessors. -/
private lemma pred_closed (B : Book) (I : Finset ℕ) (i : ℕ) :
    ∀ j ∈ insert i (B.pred I i), B.pred I j ⊆ insert i (B.pred I i) := by
  intro j hj k hk
  obtain ⟨hk, hkj⟩ := mem_filter.mp hk
  apply mem_insert_of_mem
  rcases mem_insert.mp hj with rfl | hj
  · exact mem_filter.mpr ⟨hk, hkj⟩
  · exact mem_filter.mpr ⟨hk, hkj.trans (mem_filter.mp hj).2⟩

/-- Only the residues at `i` and earlier priorities can affect either endpoint tag. -/
private lemma route_tags (h : B.Adjacent q a b) (τ u : Table) (f : Bool) (n : ℤ)
    (i : ℕ) (hi : i ∈ B.common a b) :
    let s := (B.routes τ f a b n).image (B.bothTags τ u a b n i)
    s ⊆ B.palette a b i ∧ s.card ≤ B.load (B.band a b) i := by
  constructor
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    have hj := (route_info hx).2 i hi
    exact mem_product.mpr ⟨B.tag_mem u hj.1, B.tag_mem u hj.2⟩
  refine le_trans ?_ (load_common_le h.win i)
  rw [load_eq_bran]
  have sub : insert i (B.pred (B.common a b) i) ⊆ B.common a b :=
    insert_subset hi (filter_subset ..)
  have br := (joint_branch h.win h.toAligned τ n).restrict sub (pred_closed B _ i)
  refine branch_image br _ (fun _ hx ↦ (route_info hx).2) _ ?_
  intro x y hs
  have hp := hs.mono (subset_insert _ _)
  have hm := mem_insert_self i (B.pred (B.common a b) i)
  exact Prod.ext ((hp.mono (h.toAligned.inputs_left i)).tag τ u (hs i hm))
    (((hp.mono (h.toAligned.inputs_right i)).sub_right n).tag τ u (hs.sub_right n i hm))

private lemma log_card_succ {m : ℕ} (hm : 0 < m) :
    log ((m + 1 : ℕ) : ℝ) ≤ log 2 + log m := by
  rw [← log_mul (by norm_num) (by positivity), Nat.cast_add, Nat.cast_one, two_mul]
  exact log_le_log (by positivity) (add_le_add le_rfl (Nat.one_le_cast.mpr hm))

/-- Each palette has two label factors and one hash factor from each endpoint. -/
private lemma palette_log (h : B.Window q a b) (hi : i ∈ B.band a b) :
    log (((B.palette a b i).card + 1 : ℕ) : ℝ) ≤ log 2 + 2 *
      (log (B.des i).labels.card + log (B.hashes a) + log (B.hashes b)) := by
  have hl := card_pos.mpr (h.labels_nonempty hi)
  have ha := B.pos a
  have hb := B.pos b
  simp only [palette, tagSet, card_product, card_range]
  refine (log_card_succ (by positivity)).trans ?_
  simp only [Nat.cast_mul]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  linarith only [log_natCast_nonneg (B.hashes a), log_natCast_nonneg (B.hashes b)]

private lemma palette_cap (h : B.Window q a b) (hb : (q.G : ℝ) * log 2 ≤ q.slack * b)
    (hi : i ∈ B.band a b) :
    (((B.palette a b i).card + 1 : ℕ) : ℝ) ^ B.load (B.band a b) i ≤ exp (3*q.slack*b) := by
  have h₂ : (B.load (B.band a b) i : ℝ) * log 2 ≤ q.slack * b :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (load_band_le h hi))
      (log_nonneg (by norm_num))).trans hb
  rw [← log_le_iff_le_exp (by positivity), log_pow]
  refine (mul_le_mul_of_nonneg_left (palette_log h hi) (Nat.cast_nonneg _)).trans ?_
  linarith only [h₂, h.cost i hi]

theorem palettes (q : Params) : ∀ᶠ b : ℕ in atTop, ∀ {B : Book} {a : ℕ},
    B.Adjacent q a b → ∀ τ u : Table, B.Palettes τ u q a b := by
  have ht := Tendsto.const_mul_atTop q.hs (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop ((q.G : ℝ) * log 2)] with b hb
  intro B a h τ u
  exact ⟨routes_bound h τ, fun _ hi ↦ load_band_le h.win (h.win.common_sub hi),
    route_tags h τ u, fun _ hi ↦ palette_cap h.win hb (h.win.common_sub hi)⟩

end Erdos66.Book
