import Submission.EG.RoundDefs

/-! # Iterative rounding of packet distributions

A move preserves the packet sums and the loads with at least five fractional
entries. We only move fractional entries, taking the first step at which an
entry reaches an endpoint of the unit interval.
-/

namespace EG184
namespace RoundAux

open Finset

variable {E J : Type*} [Fintype E] [Fintype J]

private def InBox (x : E → ℝ) : Prop := ∀ e, 0 ≤ x e ∧ x e ≤ 1

private noncomputable def frac (x : E → ℝ) : Finset E :=
  univ.filter fun e => 0 < x e ∧ x e < 1

private lemma mem_frac {x : E → ℝ} {e : E} : e ∈ frac x ↔ 0 < x e ∧ x e < 1 := by
  simp [frac]

/-- Agreement on all coordinates already at an endpoint. -/
private def Fixes (x y : E → ℝ) : Prop := ∀ e ∉ frac x, y e = x e

private lemma frac_subset {x y : E → ℝ} (h : Fixes x y) : frac y ⊆ frac x := by
  intro e he
  by_contra hn
  exact hn (mem_frac.mpr (h e hn ▸ mem_frac.mp he))

private lemma fixes_trans {x y z : E → ℝ} (hxy : Fixes x y) (hyz : Fixes y z) : Fixes x z := by
  intro e he
  exact (hyz e (fun hy => he (frac_subset hxy hy))).trans (hxy e he)

open Classical in
/-- Indices of rows with at least `k` entries in `F`. -/
private noncomputable def large (row : J → Finset E) (F : Finset E) (k : ℕ) : Finset J :=
  univ.filter fun j => k ≤ (F.filter (· ∈ row j)).card

omit [Fintype E] in
open Classical in
private lemma mem_large {row : J → Finset E} {F : Finset E} {k : ℕ} {j : J} :
    j ∈ large row F k ↔ k ≤ (F.filter (· ∈ row j)).card := by
  simp [large]

open Classical in
/-- Each column belongs to at most `d` rows. -/
private def DegreeLE (row : J → Finset E) (d : ℕ) : Prop :=
  ∀ e, (univ.filter fun j => e ∈ row j).card ≤ d

omit [Fintype E] in
/-- Count incidences with fractional entries, first by rows and then by columns. -/
private lemma large_count (row : J → Finset E) (F : Finset E) (k d : ℕ)
    (hdeg : DegreeLE row d) :
    (large row F k).card * k ≤ F.card * d := by
  classical
  apply Finset.card_mul_le_card_mul (fun j e => e ∈ row j)
  · intro j hj
    exact mem_large.mp hj
  · intro e _
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdeg e)

open Classical in
/-- A unit-sum packet cannot have exactly one fractional entry. -/
private lemma two_frac {x : E → ℝ} (hx : InBox x) {s : Finset E} (hs : ∑ e ∈ s, x e = 1)
    {e : E} (hes : e ∈ s) (hef : e ∈ frac x) : 2 ≤ ((frac x).filter (· ∈ s)).card := by
  classical
  obtain ⟨he₀, he₁⟩ := mem_frac.mp hef
  have hsum := s.sum_erase_add x hes
  rw [hs] at hsum
  have hpos : 0 < ∑ j ∈ s.erase e, x j := by linarith
  obtain ⟨j, hj, hj₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => (hx j).1)).mp hpos
  have hjle := Finset.single_le_sum (f := x) (fun j _ => (hx j).1) hj
  apply Finset.one_lt_card.mpr
  exact ⟨e, mem_filter.mpr ⟨hef, hes⟩, j,
    mem_filter.mpr ⟨mem_frac.mpr ⟨hj₀, by linarith⟩, mem_of_mem_erase hj⟩,
    (ne_of_mem_erase hj).symm⟩

/-- Fewer prescribed row sums than free coordinates leave a nonzero kernel
vector. In full-coordinate space, append singleton equations off `F`. -/
private lemma kernel_direction (row : J → Finset E) (F : Finset E)
    (h : Fintype.card J < F.card) :
    ∃ d : E → ℝ, d ≠ 0 ∧ (∀ e ∉ F, d e = 0) ∧ (∀ j, ∑ e ∈ row j, d e = 0) := by
  classical
  let rows : J ⊕ ↥(Fᶜ) → Finset E := Sum.elim row (fun e => {e.val})
  let L : (E → ℝ) →ₗ[ℝ] ((J ⊕ ↥(Fᶜ)) → ℝ) :=
    { toFun := fun z j => ∑ e ∈ rows j, z e
      map_add' := by intro x y; funext j; simp [sum_add_distrib]
      map_smul' := by intro c x; funext j; simp [mul_sum] }
  have hlt : Module.finrank ℝ ((J ⊕ ↥(Fᶜ)) → ℝ) < Module.finrank ℝ (E → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_coe, Finset.card_compl]
    have := F.card_le_univ
    omega
  obtain ⟨d, hd, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt)
  have hrow (j) : ∑ e ∈ rows j, d e = 0 := congrFun (LinearMap.mem_ker.mp hd) j
  refine ⟨d, hne, ?_, fun j => hrow (.inl j)⟩
  intro e he
  simpa [rows] using hrow (.inr ⟨e, mem_compl.mpr he⟩)

/-- Move in `d` until the first nonconstant coordinate hits the boundary. -/
private lemma boundary_step {x d : E → ℝ} (hx : InBox x) (hd : d ≠ 0)
    (hsupp : ∀ e ∉ frac x, d e = 0) :
    ∃ t : ℝ,
      let y e := x e + t * d e
      InBox y ∧ Fixes x y ∧ (frac y).card < (frac x).card := by
  classical
  let s := univ.filter fun e => d e ≠ 0
  have hmem (e : E) : e ∈ s ↔ d e ≠ 0 := by simp [s]
  have hn : s.Nonempty := by
    by_contra hempty
    apply hd
    funext e
    by_contra hne
    exact hempty ⟨e, (hmem e).mpr hne⟩
  have hfrac {e : E} (he : e ∈ s) : e ∈ frac x := by
    by_contra hn
    exact (hmem e).mp he (hsupp e hn)
  let time (e : E) := if 0 < d e then (1 - x e) / d e else x e / (-d e)
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image time hn
  have hkne := (hmem k).mp hk
  have hkf := mem_frac.mp (hfrac hk)
  have ht : 0 < time k := by
    dsimp [time]
    split_ifs with h
    · exact div_pos (sub_pos.mpr hkf.2) h
    · exact div_pos hkf.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hkne))
  let y e := x e + time k * d e
  refine ⟨time k, ?_, ?_⟩
  · intro e
    change 0 ≤ y e ∧ y e ≤ 1
    by_cases he : d e = 0
    · simpa [y, he] using hx e
    have hle := hmin e ((hmem e).mpr he)
    obtain hneg | hpos := lt_or_gt_of_ne he
    · rw [show time e = x e / (-d e) by simp [time, not_lt.mpr hneg.le]] at hle
      have hb := (le_div_iff₀ (neg_pos.mpr hneg)).mp hle
      have hm := mul_nonpos_of_nonneg_of_nonpos ht.le hneg.le
      dsimp [y]
      constructor <;> linarith [(hx e).2]
    · rw [show time e = (1 - x e) / d e by simp [time, hpos]] at hle
      have hb := (le_div_iff₀ hpos).mp hle
      exact ⟨add_nonneg (hx e).1 (mul_nonneg ht.le hpos.le), by dsimp [y]; linarith⟩
  · have hfix : Fixes x y := by
      intro e he
      simp [y, hsupp e he]
    refine ⟨hfix, Finset.card_lt_card ((Finset.ssubset_iff_of_subset (frac_subset hfix)).mpr ?_)⟩
    refine ⟨k, hfrac hk, ?_⟩
    rw [mem_frac]
    dsimp [y, time]
    split_ifs with h
    · rw [div_mul_cancel₀ _ hkne]
      rintro ⟨_, hbad⟩
      linarith
    · rw [div_neg, neg_mul, div_mul_cancel₀ _ hkne]
      rintro ⟨hbad, _⟩
      linarith

variable {I V : Type*} [Fintype I] [Fintype V]

/-- With `m > 0` fractional entries there are at most `m/2` packet rows and
`2m/5` retained load rows. A step in their common kernel preserves all packet
sums (also those of the already integral packets). -/
private lemma improve (packet : I → Finset E) (load : V → Finset E)
    (hpdeg : DegreeLE packet 1)
    (hldeg : DegreeLE load 2)
    {x : E → ℝ} (hx : InBox x) (hp : ∀ i, ∑ e ∈ packet i, x e = 1)
    (hn : 0 < (frac x).card) :
    ∃ y : E → ℝ, InBox y ∧ Fixes x y ∧ (frac y).card < (frac x).card ∧
      (∀ i, ∑ e ∈ packet i, y e = 1) ∧
      (∀ v ∈ large load (frac x) 5, ∑ e ∈ load v, y e = ∑ e ∈ load v, x e) := by
  classical
  let P := large packet (frac x) 2
  let H := large load (frac x) 5
  have hP : P.card * 2 ≤ (frac x).card := by
    simpa using large_count packet (frac x) 2 1 hpdeg
  have hH : H.card * 5 ≤ (frac x).card * 2 := large_count load (frac x) 5 2 hldeg
  have hdim : Fintype.card (↥P ⊕ ↥H) < (frac x).card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    omega
  let rows : ↥P ⊕ ↥H → Finset E := Sum.elim (fun i => packet i.val) (fun v => load v.val)
  obtain ⟨d, hd, hsupp, hrows⟩ := kernel_direction rows (frac x) hdim
  have hpacket (i : I) : ∑ e ∈ packet i, d e = 0 := by
    by_cases hi : i ∈ P
    · exact hrows (.inl ⟨i, hi⟩)
    · apply sum_eq_zero
      intro e he
      apply hsupp
      exact fun hf => hi (mem_large.mpr (two_frac hx (hp i) he hf))
  obtain ⟨t, hbox, hfix, hlt⟩ := boundary_step hx hd hsupp
  let y e := x e + t * d e
  have keep (s : Finset E) (hs : ∑ e ∈ s, d e = 0) : ∑ e ∈ s, y e = ∑ e ∈ s, x e := by
    simp [y, sum_add_distrib, ← mul_sum, hs]
  exact ⟨y, hbox, hfix, hlt, fun i => (keep _ (hpacket i)).trans (hp i),
    fun v hv => keep _ (hrows (.inr ⟨v, hv⟩))⟩

open Classical in
/-- Over any number of subsequent moves, a row can gain at most one per
coordinate which was fractional when we stopped protecting the row. -/
private lemma gain_bound {x y : E → ℝ} (hx : InBox x) (hy : InBox y) (hfix : Fixes x y)
    (s : Finset E) :
    ∑ e ∈ s, y e ≤ (∑ e ∈ s, x e) + (((frac x).filter (· ∈ s)).card : ℝ) := by
  classical
  calc
    _ ≤ ∑ e ∈ s, (x e + if e ∈ frac x then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro e _
      by_cases he : e ∈ frac x
      · simp only [if_pos he]
        linarith [(hy e).2, (hx e).1]
      · simp [he, hfix e he]
    _ = _ := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        filter_mem_eq_inter, inter_comm s (frac x)]

/-- Strengthen the conclusion by requiring agreement off `frac x`. Thus when
returning from the recursive call we can compare the *final* vector directly
with `x` on each row that was already small at `x`. -/
private lemma round_vector (packet : I → Finset E) (load : V → Finset E)
    (hpdeg : DegreeLE packet 1)
    (hldeg : DegreeLE load 2)
    (x : E → ℝ) (hx : InBox x) (hp : ∀ i, ∑ e ∈ packet i, x e = 1) :
    ∃ z : E → ℝ, InBox z ∧ Fixes x z ∧ (frac z).card = 0 ∧
      (∀ i, ∑ e ∈ packet i, z e = 1) ∧
      (∀ v, ∑ e ∈ load v, z e ≤ (∑ e ∈ load v, x e) + 4) := by
  classical
  by_cases hempty : (frac x).card = 0
  · exact ⟨x, hx, fun _ _ => rfl, hempty, hp, fun _ => by linarith⟩
  · obtain ⟨y, hy, hxy, hlt, hpy, hly⟩ :=
      improve packet load hpdeg hldeg hx hp (Nat.pos_of_ne_zero hempty)
    obtain ⟨z, hz, hyz, hint, hpz, hlz⟩ := round_vector packet load hpdeg hldeg y hy hpy
    have hxz := fixes_trans hxy hyz
    refine ⟨z, hz, hxz, hint, hpz, ?_⟩
    intro v
    by_cases hv : v ∈ large load (frac x) 5
    · rw [← hly v hv]
      exact hlz v
    · have hn : ((frac x).filter (· ∈ load v)).card ≤ 4 := by
        have := mt mem_large.mpr hv
        omega
      exact (gain_bound hx hz hxz (load v)).trans (add_le_add le_rfl (by exact_mod_cast hn))
termination_by (frac x).card

end RoundAux

open RoundAux Finset

/-- Simultaneously round all packets to supported options with additive load
error at most five at every vertex. -/
theorem rounding {I A V : Type*} [Fintype I] [Fintype A] [Fintype V] : RoundProp I A V := by
  classical
  intro w hit hw hw_sum hhit
  let x : I × A → ℝ := fun e => w e.1 e.2
  let packet (i : I) : Finset (I × A) := {i} ×ˢ univ
  let load (v : V) : Finset (I × A) := univ.filter fun e => v ∈ hit e.1 e.2
  have hpdeg : DegreeLE packet 1 := by
    rintro ⟨i, a⟩
    apply card_le_one.mpr
    simp [packet]
  have hldeg : DegreeLE load 2 := by
    intro e
    simpa [load, filter_mem_eq_inter] using hhit e.1 e.2
  have packet_sum (i : I) (u : I × A → ℝ) : ∑ e ∈ packet i, u e = ∑ a, u (i, a) := by
    simp [packet]
  have load_sum (v : V) (u : I × A → ℝ) :
      ∑ e ∈ load v, u e = ∑ i, ∑ a, if v ∈ hit i a then u (i, a) else 0 := by
    simp only [load, sum_filter, Fintype.sum_prod_type]
  have hx : InBox x := by
    rintro ⟨i, a⟩
    exact ⟨hw i a, (single_le_sum (fun b _ => hw i b) (mem_univ a)).trans_eq (hw_sum i)⟩
  obtain ⟨z, hz, hfix, hint, hp, hl⟩ :=
    round_vector packet load hpdeg hldeg x hx (fun i => (packet_sum i x).trans (hw_sum i))
  have pick (i : I) : ∃ a, z (i, a) = 1 := by
    have hpos : 0 < ∑ a, z (i, a) := by rw [← packet_sum i z, hp]; norm_num
    obtain ⟨a, _, ha⟩ := (sum_pos_iff_of_nonneg (fun a _ => (hz (i, a)).1)).mp hpos
    refine ⟨a, le_antisymm (hz _).2 (le_of_not_gt ?_)⟩
    intro hlt
    have h : 0 < (frac z).card := card_pos.mpr ⟨(i, a), mem_frac.mpr ⟨ha, hlt⟩⟩
    omega
  choose f hf using pick
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_contra! hn
    have he : (i, f i) ∉ frac x := fun he => (not_lt_of_ge hn) (mem_frac.mp he).1
    have h := hfix _ he
    rw [hf i] at h
    change 1 = w i (f i) at h
    linarith
  · intro v
    have hload := hl v
    rw [load_sum, load_sum] at hload
    calc
      ((univ.filter fun i => v ∈ hit i (f i)).card : ℝ) =
          ∑ i, if v ∈ hit i (f i) then (1 : ℝ) else 0 := by simp
      _ ≤ ∑ i, ∑ a, if v ∈ hit i a then z (i, a) else 0 := by
        apply sum_le_sum
        intro i _
        have hn (a : A) : 0 ≤ if v ∈ hit i a then z (i, a) else 0 := by
          split_ifs <;> first | exact (hz _).1 | exact le_rfl
        have hle := single_le_sum (fun a _ => hn a) (mem_univ (f i))
        simpa only [hf i] using hle
      _ ≤ (∑ i, ∑ a, if v ∈ hit i a then w i a else 0) + 5 := by
        dsimp [x] at hload
        linarith

end EG184
