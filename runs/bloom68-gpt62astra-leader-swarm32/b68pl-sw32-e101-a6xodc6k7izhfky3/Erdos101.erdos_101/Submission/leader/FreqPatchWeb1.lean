import Submission.FreqPatch21

namespace Erdos101.Seed.Ordinal.Web
open Filter
open scoped Classical
noncomputable section

variable {L E : Type*} (W : Web L E)

def freqSquare (r : ℝ) : Finset E :=
  (W.inside (2*r)).filter (fun e => |(W.pos e).re| ≤ r ∧ |(W.pos e).im| ≤ r)

@[simp] theorem mem_freqSquare {r : ℝ} {e : E} :
    e ∈ W.freqSquare r ↔ |(W.pos e).re| ≤ r ∧ |(W.pos e).im| ≤ r := by
  rw [freqSquare, Finset.mem_filter, W.mem_inside]
  exact ⟨And.right, fun h => ⟨(Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [h.1, h.2]), h⟩⟩

lemma freqSquare_subset_disk (r : ℝ) : W.freqSquare r ⊆ W.inside (2*r) :=
  Finset.filter_subset ..

theorem mem_freqSquare_rank {e : E} {s : ℤ × ℤ} (r : ℤ)
    (hx : (W.pos e).re = (s.1:ℝ)) (hy : (W.pos e).im = (s.2:ℝ)) :
    e ∈ W.freqSquare (r:ℝ) ↔ s ∈ Finset.Icc (-r) r ×ˢ Finset.Icc (-r) r := by
  rw [W.mem_freqSquare, hx, hy, abs_le, abs_le, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  norm_cast

variable (P : W.Params)

def squareCatalog (r : ℕ) : Finset L := W.catalog P.σ (2*(2*(r:ℝ)))

theorem squareCatalog_eq (r : ℕ) : W.squareCatalog P r = W.catalog P.σ (4*(r:ℝ)) := by
  unfold squareCatalog
  rw [show 2*(2*(r:ℝ)) = 4*(r:ℝ) by ring]

theorem singleton_disk_escape (T : W.Tails P.ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, (((W.inside R).filter
        (fun e => ∃ l ∈ W.rows e, l ∉ W.catalog P.σ (2*R))).card : ℝ) ≤ δ*R^2 := by
  have hn : ∀ᶠ R : ℝ in atTop, ∀ j ∈ W.inside R, ∀ e ∈ ({j} : Finset E), ‖W.pos e‖ ≤ R+0 := by
    apply Eventually.of_forall
    intro R j hj e he
    rw [Finset.mem_singleton] at he
    simpa only [he, add_zero] using (W.mem_inside j R).mp hj
  have hm : ∀ᶠ R : ℝ in atTop, ∀ e : E,
      ((W.inside R).filter (fun j => e ∈ ({j} : Finset E))).card ≤ 1 := by
    apply Eventually.of_forall
    intro R e
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact (Finset.mem_singleton.mp (Finset.mem_filter.mp ha).2).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_filter.mp hb).2)
  have h := W.bounded_witness_loss P T (d := 0) 1 (fun _ j => {j}) W.inside hn hm δ hδ
  simpa [loss, captured, not_forall] using h

theorem square_disk_bounds (T : W.Tails P.ε) {D : ℝ}
    (hD : ∀ᶠ R : ℝ in atTop, ((W.inside R).card : ℝ) ≤ D*R^2) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ r : ℕ in atTop, (W.squareCatalog P r).card ≤ ⌈32*D/P.σ⌉₊ * r ∧
      k * ((W.inside (2*(r:ℝ))).filter (fun e => ∃ l ∈ W.rows e, l ∉ W.squareCatalog P r)).card ≤ r^2 := by
  have h2 : Tendsto (fun r : ℕ => 2*(r:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have h4 : Tendsto (fun r : ℕ => 4*(r:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  filter_upwards [h4.eventually (W.eventually_linear P hD),
      h2.eventually (W.singleton_disk_escape P T (1/(4*(k:ℝ))) (by positivity))] with r hlin hesc
  change ((W.catalog P.σ (4*(r:ℝ))).card : ℝ) ≤ (8*D/P.σ)*(4*(r:ℝ)) at hlin
  rw [← W.squareCatalog_eq P r] at hlin
  constructor
  · have hr := mul_le_mul_of_nonneg_right (Nat.le_ceil (32*D/P.σ)) (Nat.cast_nonneg (α:=ℝ) r)
    rw [show 32*D/P.σ*(r:ℝ) = (8*D/P.σ)*(4*(r:ℝ)) by ring] at hr
    exact_mod_cast hlin.trans hr
  · have hr := mul_le_mul_of_nonneg_left hesc hk'.le
    rw [show (k:ℝ)*(1/(4*(k:ℝ))*(2*(r:ℝ))^2) = (r:ℝ)^2 by field_simp; ring] at hr
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_pow]
    exact hr

theorem square_frequency (T : W.Tails P.ε) {D : ℝ}
    (hD : ∀ᶠ R : ℝ in atTop, ((W.inside R).card : ℝ) ≤ D*R^2)
    (S : ℕ → Finset E) (hS : ∀ᶠ r : ℕ in atTop, S r ⊆ W.freqSquare r) :
    ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r : ℕ in atTop, ∃ C : Finset L, C.card ≤ c*r ∧
      k * ((S r).filter (fun e => ∃ l ∈ W.rows e, l ∉ C)).card ≤ r^2 := by
  intro k hk
  refine ⟨⌈32*D/P.σ⌉₊, ?_⟩
  filter_upwards [W.square_disk_bounds P T hD k hk, hS] with r hr hs
  refine ⟨W.squareCatalog P r, hr.1, (Nat.mul_le_mul_left k (Finset.card_le_card ?_)).trans hr.2⟩
  exact Finset.filter_subset_filter _ (hs.trans (W.freqSquare_subset_disk r))

theorem locations_hcat {J A : Type*} [DecidableEq A] (T : W.Tails P.ε) {D : ℝ}
    (hD : ∀ᶠ R : ℝ in atTop, ((W.inside R).card : ℝ) ≤ D*R^2)
    (S : ℕ → Finset J) (event : J → E)
    (hS : ∀ᶠ r : ℕ in atTop, ∀ j ∈ S r, event j ∈ W.freqSquare r)
    (hinj : ∀ᶠ r : ℕ in atTop, Set.InjOn event (S r : Set J))
    (name : L → A) (slot : Fin 4 → J → A)
    (hslot : ∀ i j, slot i j ∈ (W.rows (event j)).image name)
    (CapOn : Finset A → Prop)
    (hcap : ∀ᶠ r : ℕ in atTop, CapOn ((W.squareCatalog P r).image name)) :
    ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r : ℕ in atTop, ∃ C : Finset A,
      CapOn C ∧ C.card ≤ c*r ∧ k * ((S r).filter (fun j => ¬ ∀ i, slot i j ∈ C)).card ≤ r^2 := by
  intro k hk
  refine ⟨⌈32*D/P.σ⌉₊, ?_⟩
  filter_upwards [W.square_disk_bounds P T hD k hk, hS, hinj, hcap] with r hr hs hi hc
  refine ⟨(W.squareCatalog P r).image name, hc, Finset.card_image_le.trans hr.1,
    (Nat.mul_le_mul_left k (Finset.card_le_card_of_injOn event ?_ ?_)).trans hr.2⟩
  · intro j hj
    obtain ⟨hj, hmiss⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨W.freqSquare_subset_disk _ (hs j hj), ?_⟩
    by_contra! hall
    apply hmiss
    intro i
    obtain ⟨l, hl, hname⟩ := Finset.mem_image.mp (hslot i j)
    exact Finset.mem_image.mpr ⟨l, hall l hl, hname⟩
  · exact hi.mono (Finset.filter_subset ..)

theorem square_hcat [DecidableEq L] (T : W.Tails P.ε) {D : ℝ}
    (hD : ∀ᶠ R : ℝ in atTop, ((W.inside R).card : ℝ) ≤ D*R^2)
    (S : ℕ → Finset E) (hS : ∀ᶠ r : ℕ in atTop, S r ⊆ W.freqSquare r)
    (slot : Fin 4 → E → L) (hslot : ∀ i e, slot i e ∈ W.rows e)
    (CapOn : Finset L → Prop) (hcap : ∀ᶠ r : ℕ in atTop, CapOn (W.squareCatalog P r)) :
    ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r : ℕ in atTop, ∃ C : Finset L,
      CapOn C ∧ C.card ≤ c*r ∧ k * ((S r).filter (fun e => ¬ ∀ i, slot i e ∈ C)).card ≤ r^2 := by
  apply W.locations_hcat P T hD S id (hS.mono fun _ h _ he => h he)
    (.of_forall fun _ => Function.injective_id.injOn) id slot _ CapOn
  · simpa using hcap
  · simpa using hslot

theorem square_hcat_hit (T : W.Tails P.ε) {D : ℝ}
    (hD : ∀ᶠ R : ℝ in atTop, ((W.inside R).card : ℝ) ≤ D*R^2)
    (S : ℕ → Finset E) (hS : ∀ᶠ r : ℕ in atTop, S r ⊆ W.freqSquare r)
    (slot : Fin 4 → E → L) (hslot : ∀ i e, slot i e ∈ W.rows e)
    (CapOn : Finset L → Prop) (hcap : ∀ᶠ r : ℕ in atTop, CapOn (W.squareCatalog P r))
    (Hit : Finset L → E → Prop) [∀ C, DecidablePred (Hit C)]
    (hit_of_all : ∀ C e, (∀ i, slot i e ∈ C) → Hit C e) :
    ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r : ℕ in atTop, ∃ C : Finset L,
      CapOn C ∧ C.card ≤ c*r ∧ k * ((S r).filter (fun e => ¬ Hit C e)).card ≤ r^2 := by
  intro k hk
  obtain ⟨c, h⟩ := W.square_hcat P T hD S hS slot hslot CapOn hcap k hk
  refine ⟨c, h.mono ?_⟩
  rintro r ⟨C, hc, hcard, hmiss⟩
  refine ⟨C, hc, hcard, (Nat.mul_le_mul_left k (Finset.card_le_card ?_)).trans hmiss⟩
  intro e he
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun hs => he.2 (hit_of_all C e hs)⟩

theorem square_frequency_int (T : W.Tails P.ε) {D : ℝ}
    (hD : ∀ᶠ R : ℝ in atTop, ((W.inside R).card : ℝ) ≤ D*R^2)
    (S : ℤ → Finset E) (hS : ∀ᶠ r : ℤ in atTop, S r ⊆ W.freqSquare r) (k : ℕ) :
    ∃ c : ℕ, ∀ᶠ r : ℤ in atTop, ∃ C : Finset L, (C.card : ℤ) ≤ (c:ℤ)*r ∧
      (k:ℤ) * (((S r).filter (fun e => ∃ l ∈ W.rows e, l ∉ C)).card : ℤ) ≤ r^2 := by
  by_cases hk : k = 0
  · refine ⟨0, Eventually.of_forall (fun r => ⟨∅, ?_, ?_⟩)⟩
    · simp
    · simp [hk, sq_nonneg]
  have hs : ∀ᶠ n : ℕ in atTop, S (n:ℤ) ⊆ W.freqSquare n := by
    simpa only [Int.cast_natCast] using hS.natCast_atTop
  obtain ⟨c, h⟩ := W.square_frequency P T hD (fun n => S (n:ℤ)) hs k (Nat.pos_of_ne_zero hk)
  obtain ⟨n, hn⟩ := h.exists_forall_of_atTop
  refine ⟨c, ?_⟩
  filter_upwards [eventually_ge_atTop (n:ℤ)] with r hr
  obtain ⟨C, hc, hb⟩ := hn r.toNat (by omega)
  have he : (r.toNat:ℤ) = r := Int.toNat_of_nonneg (by omega)
  have hc' : (C.card:ℤ) ≤ (c:ℤ)*(r.toNat:ℤ) := by exact_mod_cast hc
  have hb' : (k:ℤ) * (((S (r.toNat:ℤ)).filter (fun e => ∃ l ∈ W.rows e, l ∉ C)).card:ℤ) ≤
      (r.toNat:ℤ)^2 := by exact_mod_cast hb
  exact ⟨C, he ▸ hc', he ▸ hb'⟩

theorem lattice_disk_occupancy (site : E ↪ (ℤ × ℤ))
    (hre : ∀ e, (W.pos e).re = ((site e).1:ℝ)) (him : ∀ e, (W.pos e).im = ((site e).2:ℝ)) :
    ∀ᶠ R : ℝ in atTop, ((W.inside R).card : ℝ) ≤ 9*R^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  let n : ℤ := ⌊R⌋
  let I := Finset.Icc (-n) n
  have hn : 0 ≤ n := Int.floor_nonneg.mpr (by linarith)
  have coord {t : ℤ} (ht : |(t:ℝ)| ≤ R) : t ∈ I := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp ht
    have ht' : -t ≤ n := Int.le_floor.mpr (by push_cast; linarith)
    exact Finset.mem_Icc.mpr ⟨by omega, Int.le_floor.mpr h₂⟩
  have cnt : (W.inside R).card ≤ (I ×ˢ I).card :=
    Finset.card_le_card_of_injOn site (fun e he => Finset.mem_product.mpr
      ⟨coord (hre e ▸ (Complex.abs_re_le_norm _).trans ((W.mem_inside e R).mp he)),
       coord (him e ▸ (Complex.abs_im_le_norm _).trans ((W.mem_inside e R).mp he))⟩) site.injective.injOn
  have hI : (I.card : ℤ) = 2*n + 1 := by
    dsimp only [I]; rw [Int.card_Icc_of_le (-n) n (by omega)]; ring
  have hI' : (I.card : ℝ) = 2*(n:ℝ) + 1 := by exact_mod_cast hI
  have hlen : (I.card : ℝ) ≤ 3*R := by dsimp only [n] at hI'; linarith [Int.floor_le R]
  rw [Finset.card_product] at cnt
  calc ((W.inside R).card : ℝ) ≤ (I.card:ℝ) * I.card := by exact_mod_cast cnt
       _ ≤ (3*R)*(3*R) := mul_self_le_mul_self (Nat.cast_nonneg _) hlen
       _ = 9*R^2 := by ring

end
end Erdos101.Seed.Ordinal.Web
