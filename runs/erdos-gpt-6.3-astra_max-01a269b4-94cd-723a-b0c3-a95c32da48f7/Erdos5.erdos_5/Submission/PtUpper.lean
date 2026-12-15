import Submission.PtCRT
import Submission.PtExpand
import Submission.PtCells
import Submission.PtSing

/-! # Upper bound for primes at unmarked shifts -/

open Finset Real Filter
namespace Erdos5.Av

variable {k w R V y : ℕ} {F : Finset ℕ}

/-- The empty trial gives a unit of mass even when half the Euler product is smaller. -/
private lemma trial_mass (hy : 1 < y) (hr : y^12 ≤ R)
    (hf : ∀ p ∈ F, p.Prime ∧ p ≤ y) :
    0 ≤ fullY F ∧ 1 ≤ massY F R ∧ fullY F ≤ 2 * massY F R := by
  have hp (p) (h : p ∈ F) : 0 < (p:ℝ) - 1 :=
    sub_pos.mpr (Nat.one_lt_cast.mpr (hf p h).1.one_lt)
  have hn (p) (h : p ∈ F) : 0 ≤ 1 / ((p:ℝ) - 1) := div_nonneg zero_le_one (hp p h).le
  have ht (A) (ha : A ∈ trial F R) : 0 ≤ ∏ p ∈ A, 1 / ((p:ℝ) - 1) :=
    prod_nonneg fun p hh => hn p (mem_powerset.mp (mem_filter.mp ha).1 hh)
  refine ⟨prod_nonneg fun p h => add_nonneg zero_le_one (hn p h), ?_, ?_⟩
  · have hR : 1 ≤ R := (one_le_pow₀ hy.le).trans hr
    have he : ∅ ∈ trial F R :=
      mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [md] using hR⟩
    simpa only [prod_empty, massY] using single_le_sum ht he
  · have hhalf : fullY F ≤ 2 * massY F (y^12) := by
      refine Sift.half_mass (F := F) hy (fun p => 1 / ((p:ℝ) - 1)) (fun p => log p / p)
        (fun p h => ⟨(hf p h).1.pos, hn p h⟩) ?_ ?_
      · intro p h
        have hsub := hp p h
        have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr (hf p h).1.pos
        field_simp
        ring
      · exact (Sift.prime_log_sum hy hf).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (log_natCast_nonneg _))
    have hsub : trial F (y^12) ⊆ trial F R := by
      intro A ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans hr⟩
    exact hhalf.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun A ha _ => ht A ha)) (by norm_num))

/-- On the prime event all probes have their positive value. -/
private lemma event_mass (hw : w ≤ V) (hf : ∀ p ∈ F, p.Prime ∧ p ≤ V)
    (g : ℕ → ℝ) (R X h : ℕ) :
    event w X V h (fun n => (g n)^2) * (massY F R)^2 ≤
      watch w X h (fun n => (g n)^2 * (polyY F R h n)^2) := by
  rw [event, sum_mul, watch]
  calc
    _ = ∑ n ∈ (scene w X V).filter (fun n => (n+h).Prime), (g n)^2 * (polyY F R h n)^2 := by
      refine sum_congr rfl fun n hn => ?_
      simp only [scene, mem_filter, mem_Ioc] at hn
      have hv : V < n+h := hn.1.1.1.trans_le (Nat.le_add_right ..)
      have he : polyY F R h n = massY F R := by
        refine sum_congr rfl fun A ha => prod_congr rfl fun p hA => ?_
        obtain ⟨hp, hpV⟩ := hf p (mem_powerset.mp (mem_filter.mp ha).1 hA)
        exact if_neg fun hd => (hpV.trans_lt hv).ne ((Nat.prime_dvd_prime_iff_eq hp hn.2).mp hd)
      rw [he]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      intro n hn
      simp only [scene, mem_filter, mem_Ioc] at hn
      have hw' : w < n+h := (hw.trans_lt hn.1.1.1).trans_le (Nat.le_add_right ..)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hn.1.1.1, hn.1.1.2⟩,
        hn.1.2, Nat.Coprime.symm ?_⟩
      exact hn.2.coprime_iff_not_dvd.mpr fun hd => hw'.not_ge (hn.2.dvd_primorial_iff.mp hd)

private lemma watch_combine (x : Chart k) (P F : Finset ℕ) (w X h z R l t : ℕ) :
    watch w X h (fun n => (total x P z R l n t)^2 * (polyY F R h n)^2) =
      combine fun r s : Levels k l => watch w X h (fun n =>
        scale x P z R r n t * scale x P z R s n t * (polyY F R h n)^2) := by
  unfold watch
  refine Eq.trans ?_ (combine_sum _ (fun n (r s : Levels k l) =>
    scale x P z R r n t * scale x P z R s n t * (polyY F R h n)^2))
  refine sum_congr rfl fun n _ => ?_
  dsimp only
  rw [total_sq, mul_comm, ← combine_smul]
  exact congrArg combine (funext fun r => funext fun s => mul_comm _ _)

private lemma watch_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {l w z R t h X : ℕ} {W : ℕ → ℕ} {x : Chart k},
    SiteScale w z k l → (∀ p ∈ zone w z l, Marks p k W (x p)) → 0 < h →
    let P := zone w z l; let F := fresh P k W t h
    watch w X h (fun n => (total x P z R l n t)^2 * (polyY F R h n)^2) ≤
      (C * X * Sift.den w * (quad w z l)^k) * (Sift.den w * sing h) * fullY F +
        (primorial w:ℝ) * (R:ℝ)^10 * tax k l := by
  obtain ⟨C, hC, hc⟩ := cells_est k
  refine ⟨C, hC, ?_⟩
  intro l w z R t h X W x H hx hh P F
  have hf : F ⊆ P := filter_subset _ _
  have hw (p) (hp : p ∈ P) := And.intro (H.pset p hp) (H.zone_primes p hp).2.1
  have hk (p) (hp : p ∈ P) := And.intro (H.pset p hp) (H.zone_primes p hp).2.2
  let A := X * (Sift.den w)^2 * sing h
  let E := (primorial w:ℝ) * (R:ℝ)^10
  let f := fun r s : Levels k l => (A * (C * fullY F)) * ∏ i, common w z r s i
  rw [watch_combine]
  refine (combine_mono (g := fun r s => f r s + E) (fun r s => ?_)).trans_eq ?_
  · have he := cell_expand (w := w) (X := X) (R := R) (z := z) (t := t) (h := h) (x := x)
      hk hf r s (fun {_ _} ha hb {_ _} hd he => cell_crt hw hf hx hh r s ha hb hd he)
    have hA : 0 ≤ A := mul_nonneg (mul_nonneg (Nat.cast_nonneg X) (sq_nonneg _)) (sing_pos h).le
    refine he.trans (add_le_add ?_ le_rfl)
    exact (mul_le_mul_of_nonneg_left (hc (t := t) (h := h) H hx r s) hA).trans_eq
      (mul_assoc _ _ _).symm
  · rw [combine_add, combine_const]
    unfold f
    rw [combine_smul, combine, mix_common]
    unfold A E
    ring

/-- Cancel the trial mass, using its two lower bounds separately for the two terms. -/
private lemma remove_mass {a d u b Y M S E : ℝ}
    (ha : 0 ≤ a) (hu : 0 < u) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (hY : 0 ≤ Y) (hm : 1 ≤ M) (hYM : Y ≤ 2*M)
    (hd : u * d ≤ Y * b) (hs : S * M^2 ≤ a * d * Y + E) :
    S ≤ 4 * a / u * b + E := by
  have hM : 0 < M := zero_lt_one.trans_le hm
  apply le_of_mul_le_mul_right _ (pow_pos hM 2)
  rw [add_mul]
  refine hs.trans (add_le_add ?_ (le_mul_of_one_le_right hE (one_le_pow₀ hm)))
  calc
    _ ≤ a * (Y*b/u) * Y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hu).mpr ((mul_comm d u).trans_le hd)) ha) hY
    _ = a*b/u * Y^2 := by ring
    _ ≤ a*b/u * (2*M)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY hYM 2) (by positivity)
    _ = _ := by ring

theorem extra_bound (k l : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {w z R t X V L : ℕ} {W : ℕ → ℕ} {x : Chart k},
    SiteScale w z k l → (z^(2^l))^12 ≤ R → R ≤ V → (∀ p ∈ zone w z l, Marks p k W (x p)) →
    (∀ i : Fin k, W i.val*t ≤ L) →
    (∑ h ∈ skips k W t L, event w X V h (fun n => (total x (zone w z l) z R l n t)^2)) ≤
    C * X * Sift.den w * (quad w z l)^k * L / log z + L * ((primorial w:ℝ)*(R:ℝ)^10 * tax k l) := by
  obtain ⟨C, hC, hc⟩ := watch_bound k
  obtain ⟨K, hK, hk⟩ := star_sum k
  refine ⟨4 * C * K, by positivity, ?_⟩
  intro w z R t X V L W x H hr hv hx hL
  let y := z^(2^l)
  have hzy : z ≤ y := Nat.le_self_pow (by positivity) z
  have hy : 1 < y := (H.size.trans H.base).trans hzy
  have hyV : y ≤ V := (Nat.le_self_pow (by positivity) y).trans (hr.trans hv)
  have hlog : 0 < log z := log_pos (Nat.one_lt_cast.mpr (H.size.trans H.base))
  have hd := Sift.den_pos w
  have hq : 0 ≤ quad w z l := le_trans (by positivity) (level_bounds H.size H.base H.len).2.1
  let A := C * X * Sift.den w * (quad w z l)^k
  let E := (primorial w:ℝ) * (R:ℝ)^10 * tax k l
  have hA : 0 ≤ A := by unfold A; positivity
  have hE : 0 ≤ E := mul_nonneg (by positivity) (tax_nn k l)
  let g (n) := total x (zone w z l) z R l n t
  have hsingle (h) (hm : h ∈ skips k W t L) :
      event w X V h (fun n => (g n)^2) ≤ 4 * A / log z * star k W t h + E := by
    obtain ⟨hh, hne⟩ := mem_filter.mp hm
    let F := fresh (zone w z l) k W t h
    have hf (p) (hp : p ∈ F) : p.Prime ∧ p ≤ y :=
      Sift.mem_small.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
    obtain ⟨hY, hM, hYM⟩ := trial_mass hy hr hf
    have hs : 0 ≤ star k W t h :=
      mul_nonneg (sing_pos h).le (prod_nonneg fun _ _ => (sing_pos _).le)
    have hi := full_inv (l := l) H.size H.base hne
    rw [mul_assoc] at hi
    have hwatch := event_mass (H.base.trans (hzy.trans hyV)) (F := F)
      (fun p hp => ⟨(hf p hp).1, (hf p hp).2.trans hyV⟩) g R X h
    exact remove_mass hA hlog hs hE hY hM hYM hi
      (hwatch.trans (hc (t := t) H hx (mem_Icc.mp hh).1))
  have hcard : ((skips k W t L).card:ℝ) ≤ L := by
    rw [Nat.cast_le]
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      card_le_card (show skips k W t L ⊆ Icc 1 L from filter_subset _ _)
  refine (sum_le_sum hsingle).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hcard hE)
  exact (mul_le_mul_of_nonneg_left (hk W t L hL) (show 0 ≤ 4 * A / log z by positivity)).trans_eq
    (by unfold A; ring)

end Erdos5.Av
