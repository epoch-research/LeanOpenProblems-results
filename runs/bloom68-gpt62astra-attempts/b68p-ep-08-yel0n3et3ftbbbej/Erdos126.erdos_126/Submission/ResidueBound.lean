import Mathlib

/-!
# A bound on sets with smooth off-diagonal sums

Let `S` be the prime support of the sums, and first consider a primitive set of
positive integers of size `N` and maximum `M`. At each prime-power level up to
`2*M`, count equal-residue pairs minus opposite-residue pairs. This discrepancy
is nonnegative on *every subset*. Summing with weights `log p`, the diagonal
contributes at most `log (2*M)` per prime per element, while the off-diagonal
contribution is nonpositive by comparing `|b-c|` with the `S`-smooth `b+c`.

A subset in the class `-a` through `k` levels above the valuation of `2*a` has
maximal discrepancy at those levels. The resulting tail bound (`residue_tail`)
controls the sums of the distances `gd a b = log (a*b/gcd(a,b)^2)` along each
row. Primitivity bounds `log M` by a multiple of one of those distances. The
triangle inequality and cancellation then eliminate `M` entirely, yielding
`N ≤ 8 * |S|² * (|S|+1) * harmonic N`.
-/
namespace Erdos126.ResidueBound
open Finset Real
noncomputable section

/-- All distinct-pair sums are supported on `S`. -/
def Supported (A S : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S

private def mass (S : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ p ∈ S, (x.factorization p : ℝ) * log p

private lemma log_eq_mass (S : Finset ℕ) (x : ℕ) (hs : x.primeFactors ⊆ S) :
    log x = mass S x := by
  rw [log_nat_eq_sum_factorization]
  exact x.factorization.sum_of_support_subset (by simpa using hs)
    (fun (p t : ℕ) => (t : ℝ) * log p) (by simp)

private lemma mass_le_log (S : Finset ℕ) (x : ℕ) : mass S x ≤ log x := by
  rw [log_eq_mass (S ∪ x.primeFactors) x (by simp), mass, mass]
  exact sum_le_sum_of_subset_of_nonneg (by simp) (fun p _ _ => mul_nonneg (by positivity) (log_natCast_nonneg p))

private lemma fac_le_log {p x W : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hW : x ≤ W) :
    x.factorization p ≤ Nat.log p W :=
  Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hx).trans hW)

private def hit (d z : ℕ) : ℝ := if d ∣ z then 1 else 0
/-- Ordered pairs congruent modulo `d`, less ordered pairs summing to zero modulo `d`. -/
private def exc (C : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ x ∈ C, ∑ y ∈ C, (hit d (x.dist y) - hit d (x+y))

private lemma dvd_dist_iff {d a b : ℕ} : d ∣ a.dist b ↔ (a : ZMod d) = (b : ZMod d) := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, Nat.modEq_iff_dvd' hab]
  · rw [Nat.dist_eq_sub_of_le_right hba, Nat.ModEq.comm, Nat.modEq_iff_dvd' hba]

private lemma dvd_sum_iff {d a b : ℕ} : d ∣ a+b ↔ (b : ZMod d) = -(a : ZMod d) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, eq_neg_iff_add_eq_zero]

private lemma count_by_fibers {G : Type*} [Fintype G] [DecidableEq G]
    (C : Finset ℕ) (f : ℕ → G) (g : G → ℝ) :
    ∑ x ∈ C, g (f x) = ∑ r : G, ((C.filter (fun x => f x = r)).card : ℝ) * g r := by
  rw [← sum_fiberwise C f (fun x => g (f x))]
  apply sum_congr rfl; intro r _
  calc _ = ∑ x ∈ C.filter (fun x => f x = r), g r := by
            apply sum_congr rfl; intro x hx; rw [(mem_filter.mp hx).2]
       _ = _ := by simp

private lemma exc_nonneg (C : Finset ℕ) {d : ℕ} (hd : 0 < d) : 0 ≤ exc C d := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  let f : ℕ → ZMod d := fun x => x
  let cnt (r : ZMod d) : ℝ := (C.filter fun y => f y = r).card
  have heq (x : ℕ) : (∑ y ∈ C, hit d (x.dist y)) = cnt (f x) := by
    simp only [hit, dvd_dist_iff, eq_comm (a := (x : ZMod d)), cnt, f, sum_boole]
  have hopp (x : ℕ) : (∑ y ∈ C, hit d (x+y)) = cnt (-f x) := by
    simp only [hit, dvd_sum_iff, cnt, f, sum_boole]
  simp only [exc, sum_sub_distrib, heq, hopp]
  rw [count_by_fibers C f cnt, count_by_fibers C f (fun r => cnt (-r))]
  change 0 ≤ ∑ r, cnt r * cnt r - ∑ r, cnt r * cnt (-r)
  have hn := Equiv.sum_comp (Equiv.neg (ZMod d)) (fun r => cnt r * cnt r)
  change (∑ r : ZMod d, cnt (-r) * cnt (-r)) = _ at hn
  have hh : ∑ r : ZMod d, (2 * (cnt r * cnt (-r))) ≤ ∑ r : ZMod d, (cnt r * cnt r + cnt (-r) * cnt (-r)) :=
    sum_le_sum (fun r _ => by nlinarith [sq_nonneg (cnt r - cnt (-r))])
  rw [← mul_sum, sum_add_distrib, hn] at hh
  linarith

/-- The level indexed by `⟨p,j⟩` uses modulus `p^(j+1)`. -/
private def levels (S : Finset ℕ) (W : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  S.sigma fun p => range (Nat.log p W)
private def totalW (S : Finset ℕ) (W : ℕ) : ℝ := ∑ l ∈ levels S W, log l.1
private def weight (S : Finset ℕ) (W z : ℕ) : ℝ :=
  ∑ l ∈ levels S W, hit (l.1^(l.2+1)) z * log l.1

private lemma totalW_le (S : Finset ℕ) {W : ℕ} (hW : 0 < W) (hp : ∀ p ∈ S, p.Prime) :
    totalW S W ≤ S.card * log W := by
  rw [totalW, levels, sum_sigma, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum; intro p h
  simp only [card_range, sum_const, nsmul_eq_mul]
  rw [← log_pow]
  exact log_le_log (pow_pos (by exact_mod_cast (hp p h).pos) _) (by exact_mod_cast Nat.pow_log_le_self p hW.ne')

private lemma hit_profile {p z W : ℕ} (hp : p.Prime) (hz : z ≠ 0) (hw : z ≤ W) :
    ∑ j ∈ range (Nat.log p W), hit (p^(j+1)) z = (z.factorization p : ℝ) := by
  have hn := fac_le_log hp hz hw
  simp only [hit, hp.pow_dvd_iff_le_factorization hz, Nat.succ_le_iff, sum_boole]
  have he : ((range (Nat.log p W)).filter (· < z.factorization p)) = range (z.factorization p) := by
    ext j; simp; omega
  simp [he]

private lemma weight_eq {S : Finset ℕ} {W z : ℕ} (hp : ∀ p ∈ S, p.Prime) (hz : z ≠ 0) (hw : z ≤ W) :
    weight S W z = mass S z := by
  rw [weight, levels, sum_sigma, mass]
  apply sum_congr rfl; intro p h
  simp only [← sum_mul, hit_profile (hp p h) hz hw]

private def energy (C S : Finset ℕ) (W : ℕ) : ℝ :=
  ∑ l ∈ levels S W, exc C (l.1^(l.2+1)) * log l.1

private lemma energy_expand (C S : Finset ℕ) (W : ℕ) : energy C S W =
    ∑ x ∈ C, ∑ y ∈ C, (weight S W (x.dist y) - weight S W (x+y)) := by
  simp only [energy, exc, sum_mul]
  rw [sum_comm]; apply sum_congr rfl; intro x _
  rw [sum_comm]; apply sum_congr rfl; intro y _
  simp only [weight, sub_mul, sum_sub_distrib]

/-- After summing over levels, off-diagonal pairs contribute nonpositively. -/
private lemma energy_upper {C S : Finset ℕ} {M : ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hs : Supported C S) (hm : ∀ x ∈ C, x ≤ M) : energy C S (2*M) ≤ C.card * totalW S (2*M) := by
  rw [energy_expand, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum; intro x hx
  calc _ ≤ ∑ y ∈ C, if y = x then totalW S (2*M) else 0 := by
        apply sum_le_sum; intro y hy
        split_ifs with he
        · subst y; simp only [Nat.dist_self, weight, hit, dvd_zero, if_true, one_mul, totalW]
          exact sub_le_self _ (sum_nonneg (fun l _ => mul_nonneg (by positivity) (log_natCast_nonneg _)))
        · have h0 : x+y ≠ 0 := by omega
          have h1 : x.dist y ≠ 0 := (Nat.dist_pos_of_ne (Ne.symm he)).ne'
          have hu := hm x hx; have hv := hm y hy
          have h2 : x.dist y ≤ x+y := by unfold Nat.dist; omega
          rw [weight_eq hp h0 (by omega), weight_eq hp h1 (by omega), ←log_eq_mass _ _ (hs x hx y hy (Ne.symm he))]
          have hd : mass S (x.dist y) ≤ log (x+y:ℕ) := (mass_le_log S (x.dist y)).trans (log_le_log (by exact_mod_cast h1.bot_lt) (by exact_mod_cast h2))
          linarith
       _ = _ := by simp [hx]

private lemma exc_full {C : Finset ℕ} {d a : ℕ} (hn : ¬d ∣ 2*a)
    (hC : ∀ x ∈ C, d ∣ a+x) : exc C d = (C.card:ℝ)^2 := by
  have he (x) (hx : x ∈ C) : (x : ZMod d) = -(a : ZMod d) := dvd_sum_iff.mp (hC x hx)
  have hpair (x) (hx : x ∈ C) (y) (hy : y ∈ C) : hit d (x.dist y) - hit d (x+y) = 1 := by
    have hd := dvd_dist_iff.mpr ((he x hx).trans (he y hy).symm)
    have hnd : ¬d ∣ x+y := by
      intro h; apply hn; rw [two_mul, dvd_sum_iff]
      have h' := dvd_sum_iff.mp h
      rw [he x hx, he y hy, neg_neg] at h'; exact h'.symm
    simp [hit, hd, hnd]
  unfold exc; trans ∑ x ∈ C, ∑ y ∈ C, (1:ℝ)
  · exact sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => hpair x hx y hy))
  · simp [sq]

/-- A subset lying deeply in the class opposite to an anchor cannot have large cardinality. -/
private lemma residue_tail {C S : Finset ℕ} {a M p k : ℕ} (hpos : a ≠ 0) (ha : a ≤ M)
    (hC : C.Nonempty) (hs : Supported C S) (hm : ∀ x ∈ C, x ≤ M) (hpS : ∀ q ∈ S, q.Prime)
    (hp : p ∈ S) (h : ∀ x ∈ C, (2*a).factorization p + k ≤ (a+x).factorization p) :
    (C.card:ℝ) * (k:ℝ) * log p ≤ totalW S (2*M) := by
  let v := (2*a).factorization p
  have hp' := hpS p hp
  obtain ⟨b,hb⟩ := hC
  have hW : v+k ≤ Nat.log p (2*M) :=
    (h b hb).trans (fac_le_log hp' (by omega) (by have := hm b hb; omega))
  let L : Finset (Σ _ : ℕ, ℕ) := ({p}:Finset ℕ).sigma (fun _ => Ico v (v+k))
  have hL : L ⊆ levels S (2*M) := by
    intro l hl
    obtain ⟨hl1,hl2⟩ := mem_sigma.mp hl
    simp only [mem_singleton] at hl1
    apply mem_sigma.mpr; exact ⟨hl1 ▸ hp, mem_range.mpr (hl1 ▸ (mem_Ico.mp hl2).2.trans_le hW)⟩
  have he : ∑ l ∈ L, exc C (l.1^(l.2+1)) * log l.1 = (k:ℝ) * ((C.card:ℝ)^2 * log p) := by
    simp only [L, sum_sigma, sum_singleton]
    calc _ = ∑ j ∈ Ico v (v+k), ((C.card:ℝ)^2 * log p) := by
                apply sum_congr rfl; intro j hj
                apply congrArg (· * log p); apply exc_full (a := a)
                · rw [hp'.pow_dvd_iff_le_factorization (by omega)]
                  have := (mem_Ico.mp hj).1; change ¬ j+1 ≤ v; omega
                · intro x hx; rw [hp'.pow_dvd_iff_le_factorization (by omega)]
                  exact le_trans (mem_Ico.mp hj).2 (h x hx)
         _ = _ := by simp
  have hle : (k:ℝ) * ((C.card:ℝ)^2 * log p) ≤ energy C S (2*M) := by
    rw [←he]; exact sum_le_sum_of_subset_of_nonneg hL (fun l hl _ =>
      mul_nonneg (exc_nonneg C (pow_pos (hpS _ (mem_sigma.mp hl).1).pos _)) (log_natCast_nonneg _))
  have htotal := hle.trans (energy_upper hpS hs hm)
  have hc : 0 < (C.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨b,hb⟩
  apply (le_of_mul_le_mul_left (a := (C.card:ℝ)) _ hc)
  linarith only [htotal]

/-- Logarithmic gcd distance, used only for positive arguments. -/
private def gd (a b : ℕ) : ℝ := log a + log b - 2 * log (a.gcd b)
private def ex (a b p : ℕ) : ℕ := (a+b).factorization p - (2*a).factorization p

private lemma gd_comm (a b : ℕ) : gd a b = gd b a := by simp [gd, Nat.gcd_comm a b, add_comm]
private lemma gd_self (a : ℕ) : gd a a = 0 := by simp [gd]; ring

private lemma gd_triangle {x y z : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (_hz : z ≠ 0) :
    gd x z ≤ gd x y + gd y z := by
  let a := x.gcd y; let b := y.gcd z; let g := x.gcd z
  have hdiv : a.gcd b ∣ g := Nat.dvd_gcd ((Nat.gcd_dvd_left a b).trans (Nat.gcd_dvd_left x y))
                                          ((Nat.gcd_dvd_right a b).trans (Nat.gcd_dvd_right y z))
  have hlcm : a.lcm b ∣ y := Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hg : g ≠ 0 := Nat.gcd_ne_zero_left hx
  have ha : a ≠ 0 := Nat.gcd_ne_zero_left hx
  have hb : b ≠ 0 := Nat.gcd_ne_zero_left hy
  have hle : a*b ≤ g*y := by
    rw [← Nat.gcd_mul_lcm]; exact Nat.mul_le_mul (Nat.le_of_dvd hg.bot_lt hdiv) (Nat.le_of_dvd hy.bot_lt hlcm)
  have hh := log_le_log (by exact_mod_cast Nat.mul_pos ha.bot_lt hb.bot_lt : 0 < (a:ℝ)*b) (by exact_mod_cast hle : (a:ℝ)*b ≤ (g:ℝ)*y)
  rw [log_mul (by exact_mod_cast ha) (by exact_mod_cast hb), log_mul (by exact_mod_cast hg) (by exact_mod_cast hy)] at hh
  change log x + log z - 2*log g ≤ log x + log y - 2*log a + (log y + log z - 2*log b)
  linarith

private lemma gd_defect {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log x - log (x.gcd y) ≤ gd x y := by
  have h : log (x.gcd y) ≤ log y := log_le_log (by exact_mod_cast (Nat.gcd_ne_zero_left (n := y) hx).bot_lt)
                       (by exact_mod_cast Nat.gcd_le_right x hy.bot_lt)
  unfold gd; linarith

/-- Excess valuations of `a+b` above those of `2*a` control the distance from `a` to `b`. -/
private lemma excess_log {a b : ℕ} {S : Finset ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : (a+b).primeFactors ⊆ S) : gd a b ≤ 2 * ∑ p ∈ S, (ex a b p : ℝ) * log p := by
  let t := a+b; let u := 2*a; let c := t.gcd u; let g := a.gcd b
  have ht : t ≠ 0 := by dsimp [t]; omega
  have hu : u ≠ 0 := by dsimp [u]; omega
  have hc : c ≠ 0 := Nat.gcd_ne_zero_left ht
  have hg : g ≠ 0 := Nat.gcd_ne_zero_left ha
  have hcs := (Nat.primeFactors_mono (Nat.gcd_dvd_left t u) ht).trans hs
  have hq : log t - log c = ∑ p ∈ S, (ex a b p : ℝ) * log p := by
    rw [log_eq_mass S t hs, log_eq_mass S c hcs, mass, mass, ← sum_sub_distrib]
    apply sum_congr rfl; intro p _
    rw [← sub_mul]; congr 1
    change (t.factorization p : ℝ) - ((t.gcd u).factorization p : ℝ) = ((t.factorization p - u.factorization p : ℕ) : ℝ)
    rw [Nat.factorization_gcd ht hu, Finsupp.inf_apply]
    rcases le_total (t.factorization p) (u.factorization p) with h | h
    · simp [inf_eq_left.mpr h, Nat.sub_eq_zero_of_le h]
    · simp [inf_eq_right.mpr h, Nat.cast_sub h]
  have hcd : c ∣ 2*g := by
    rw [← Nat.gcd_mul_left]; apply Nat.dvd_gcd (Nat.gcd_dvd_right t u)
    have h1 : c ∣ 2*a + 2*b := by rw [← Nat.mul_add]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left t u) 2
    exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_right t u)).mpr h1
  have hlogc : log c ≤ log 2 + log g := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by exact_mod_cast hg)]
    apply log_le_log (by exact_mod_cast hc.bot_lt); exact_mod_cast Nat.le_of_dvd (by omega : 0 < 2*g) hcd
  have hle : (2:ℝ) ^ 2 * ((a:ℝ)*b) ≤ (t:ℝ)^2 := by
    dsimp [t]; push_cast; nlinarith [sq_nonneg ((a:ℝ)-b)]
  have ham := log_le_log (by positivity : (0:ℝ) < 2^2*((a:ℝ)*b)) hle
  rw [log_mul (by norm_num) (by positivity),log_pow, log_mul (by exact_mod_cast ha) (by exact_mod_cast hb), log_pow] at ham
  change log a + log b - 2*log g ≤ _
  rw [←hq]; norm_num at ham; linarith

/-- A maximal entry of a primitive set must be far from some other entry in the gcd metric. -/
private lemma height_vs_gd {A S : Finset ℕ} {M : ℕ} (hn : 1 < A.card) (hM : M ∈ A)
    (hpos : ∀ b ∈ A, b ≠ 0) (hprim : A.gcd id = 1) (hs : Supported A S) :
    ∃ x ∈ A, log M ≤ ((S.card:ℝ)+1) * gd M x := by
  classical
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image (gd M) ⟨M,hM⟩
  obtain ⟨z,hz,hnz⟩ := exists_mem_ne hn M
  let g := M.gcd z
  have hg : g ≠ 0 := Nat.gcd_ne_zero_left (hpos M hM)
  have hMg : g ∣ M := Nat.gcd_dvd_left M z
  have hsG : g.primeFactors ⊆ S := by
    refine (Nat.primeFactors_mono (dvd_add hMg (Nat.gcd_dvd_right M z)) ?_).trans (hs M hM z hz hnz.symm)
    have := hpos M hM; omega
  have hD : 0 ≤ gd M x := by simpa only [gd_self] using hmax M hM
  have hlogG : log g ≤ (S.card:ℝ)*gd M x := by
    rw [log_eq_mass _ _ hsG, mass, ←nsmul_eq_mul, ←sum_const]
    apply sum_le_sum; intro p hp
    by_cases hgp : p ∈ g.primeFactors
    · have hpp := Nat.prime_of_mem_primeFactors hgp
      have hw : ∃ y ∈ A, ¬p ∣ y := by
        by_contra! h
        have h' : p ∣ A.gcd id := Finset.dvd_gcd (fun b hb => h b hb)
        exact hpp.not_dvd_one (hprim ▸ h')
      obtain ⟨y,hy,hpy⟩ := hw
      let c := M.gcd y
      have hc : c ≠ 0 := Nat.gcd_ne_zero_left (hpos M hM)
      have hcy : ¬p ∣ c := fun h => hpy (h.trans (Nat.gcd_dvd_right _ _))
      have hcM : c ∣ M := Nat.gcd_dvd_left _ _
      have hprod : p ^ g.factorization p ∣ M/c := by
        have h0 : M/c ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (hpos M hM).bot_lt hcM) hc.bot_lt).ne'
        rw [hpp.pow_dvd_iff_le_factorization h0, Nat.factorization_div hcM]
        simp only [Finsupp.tsub_apply, Nat.factorization_eq_zero_of_not_dvd hcy, Nat.sub_zero]
        exact ((Nat.factorization_le_iff_dvd hg (hpos M hM)).mpr hMg) p
      have hlt : 0 < M/c := Nat.div_pos (Nat.le_of_dvd (hpos M hM).bot_lt hcM) hc.bot_lt
      have hle := Nat.le_of_dvd hlt hprod
      have hh : (g.factorization p:ℝ)*log p ≤ log M - log c := by
        rw [←log_pow, ←log_div (by exact_mod_cast hpos M hM) (by exact_mod_cast hc)]
        apply log_le_log (pow_pos (by exact_mod_cast hpp.pos) _)
        rw [←Nat.cast_div hcM (by exact_mod_cast hc : (c:ℝ) ≠ 0)]
        exact_mod_cast hle
      exact hh.trans ((gd_defect (hpos M hM) (hpos y hy)).trans (hmax y hy))
    · have hz0 : g.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hgp)
      simpa [hz0] using hD
  have hdef := (gd_defect (hpos M hM) (hpos z hz)).trans (hmax z hz)
  change log M - log g ≤ gd M x at hdef
  exact ⟨x,hx,by linarith⟩

/-- A finite weak-ℓ¹ bound, proved by removing a smallest entry of each remaining subset. -/
private lemma sum_le_harmonic {A : Finset ℕ} {w : ℕ → ℝ} {T : ℝ}
    (h : ∀ C ⊆ A, C.Nonempty → ∃ b ∈ C, C.card * w b ≤ T) : ∑ b ∈ A, w b ≤ T * (harmonic A.card:ℝ) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    obtain ⟨b,hb,hw⟩ := h A (by rfl) hA
    have hrec := ih (A.erase b) (erase_ssubset hb) (fun C hC => h C (hC.trans (erase_subset b A)))
    have hc : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
    have hbnd : w b ≤ T * ((A.card:ℝ))⁻¹ := by
      rw [←div_eq_mul_inv, le_div_iff₀ hc, mul_comm]; exact hw
    rw [←sum_erase_add _ _ hb]
    calc _ ≤ T * (harmonic (A.erase b).card : ℝ) + T * ((A.card:ℝ))⁻¹ := add_le_add hrec hbnd
         _ = T * (harmonic A.card:ℝ) := by
            nth_rw 2 [←card_erase_add_one hb]
            simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, mul_add]
            rw [card_erase_add_one hb]

/-- Summing the residue tails prime by prime bounds a whole row of gcd distances. -/
private lemma row_sum {A S : Finset ℕ} {M a : ℕ} (ha : a ∈ A) (h0 : ∀ x ∈ A, x ≠ 0)
    (hm : ∀ x ∈ A, x ≤ M) (hp : ∀ p ∈ S, p.Prime) (hs : Supported A S) :
    ∑ b ∈ A, gd a b ≤ 2 * S.card * totalW S (2*M) * (harmonic A.card:ℝ) := by
  have hprime (p) (hp' : p ∈ S) : ∑ b ∈ A, (ex a b p:ℝ)*log p ≤ totalW S (2*M) * (harmonic A.card:ℝ) := by
    apply sum_le_harmonic; intro C hC hne
    obtain ⟨b,hb,hmin⟩ := exists_min_image C (fun b => ex a b p) hne
    refine ⟨b,hb,?_⟩
    rcases Nat.eq_zero_or_pos (ex a b p) with hZ | hP
    · simp only [hZ,Nat.cast_zero,zero_mul,mul_zero]
      exact sum_nonneg (fun l _ => log_natCast_nonneg _)
    have hh (x) (hx : x ∈ C) : (2*a).factorization p + ex a b p ≤ (a+x).factorization p := by
      have h1 := hmin x hx; change ex a b p ≤ (a+x).factorization p - (2*a).factorization p at h1; omega
    rw [←mul_assoc]
    exact residue_tail (h0 a ha) (hm a ha) hne (fun x hx y hy => hs x (hC hx) y (hC hy))
        (fun x hx => hm x (hC hx)) hp hp' hh
  calc _ ≤ ∑ b ∈ A, 2 * ∑ p ∈ S, (ex a b p:ℝ) * log p := by
             apply sum_le_sum; intro b hb
             by_cases h : a = b
             · subst b; simp only [gd_self]; exact mul_nonneg (by norm_num) (sum_nonneg (fun p _ => mul_nonneg (by positivity) (log_natCast_nonneg _)))
             · exact excess_log (h0 a ha) (h0 b hb) (hs a ha b hb h)
       _ = 2 * ∑ p ∈ S, ∑ b ∈ A, (ex a b p:ℝ) * log p := by rw [←mul_sum,sum_comm]
       _ ≤ 2 * ∑ _p ∈ S, totalW S (2*M) * (harmonic A.card:ℝ) := by
             gcongr with p hp'; exact hprime p hp'
       _ = _ := by simp; ring

/-- The hereditary bound on a primitive positive set. -/
private theorem primitive_bound {A S : Finset ℕ} (hn : 1 < A.card) (h0 : ∀ b ∈ A, b ≠ 0)
    (hprim : A.gcd id = 1) (hp : ∀ p ∈ S, p.Prime) (hs : Supported A S) :
    (A.card:ℝ) ≤ 8 * (S.card:ℝ)^2 * ((S.card:ℝ)+1) * (harmonic A.card:ℝ) := by
  classical
  have hne : A.Nonempty := card_pos.mp (by omega)
  let M := A.max' hne
  have hM := max'_mem A hne
  have hm (b) (hb : b ∈ A) : b ≤ M := le_max' A b hb
  have h2 : 1 < M := by
    obtain ⟨b,hb,hne⟩ := exists_mem_ne hn M
    have := hm b hb; have := h0 b hb; omega
  have hH : 0 < log M := log_pos (by exact_mod_cast h2)
  obtain ⟨x,hx,hD⟩ := height_vs_gd hn hM h0 hprim hs
  have hpD : 0 < gd M x := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ S.card+1) h]
  have hTri : (A.card:ℝ) * gd M x ≤ 4 * S.card * totalW S (2*M) * (harmonic A.card:ℝ) := by
    calc _ = ∑ _y ∈ A, gd M x := by simp
         _ ≤ ∑ y ∈ A, (gd M y + gd x y) := by
             apply sum_le_sum; intro y hy
             simpa only [gd_comm y x] using gd_triangle (h0 M hM) (h0 y hy) (h0 x hx)
         _ = _ := sum_add_distrib
         _ ≤ _ := by
             have h1 := row_sum hM h0 hm hp hs
             have h2' := row_sum hx h0 hm hp hs
             linarith
  have hT : totalW S (2*M) ≤ 2*(S.card:ℝ)*log M := by
    have hW := totalW_le S (W := 2*M) (by omega) hp
    have hlog2 : log 2 ≤ log M := log_le_log (by norm_num) (by exact_mod_cast h2 : (2:ℝ) ≤ M)
    push_cast at hW
    rw [log_mul (by norm_num) (by exact_mod_cast (h0 M hM))] at hW
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) S.card)]
  have hh : 0 ≤ (harmonic A.card:ℝ) := by exact_mod_cast (harmonic_pos (by omega : A.card ≠ 0)).le
  apply le_of_mul_le_mul_right (a := gd M x) _ hpD
  calc _ ≤ 4 * S.card * totalW S (2*M) * (harmonic A.card:ℝ) := hTri
       _ ≤ 4 * S.card * (2*(S.card:ℝ)*log M) * (harmonic A.card:ℝ) := by gcongr
       _ ≤ 4 * S.card * (2*(S.card:ℝ)*(((S.card:ℝ)+1)*gd M x)) * (harmonic A.card:ℝ) := by gcongr
       _ = _ := by ring

/-- The finite bound for the positive members of an arbitrary natural-number set. -/
theorem smooth_card_bound {A S : Finset ℕ} (hn : 1 < (A.erase 0).card)
    (hp : ∀ p ∈ S, p.Prime) (hs : Supported A S) :
    ((A.erase 0).card:ℝ) ≤ 8 * (S.card:ℝ)^2 * ((S.card:ℝ)+1) * (harmonic (A.erase 0).card:ℝ) := by
  classical
  let B := A.erase 0
  let g := B.gcd id
  let C := B.image (· / g)
  have hB : 1 < B.card := hn
  have hpos (x) (hx : x ∈ B) : x ≠ 0 := (mem_erase.mp hx).1
  have hdiv (x) (hx : x ∈ B) : g ∣ x := Finset.gcd_dvd hx
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have hg : g ≠ 0 := fun hg => hpos b hb (by simpa [hg] using hdiv b hb)
  have hcard : C.card = B.card := by
    apply card_image_of_injOn; intro x hx y hy hxy
    exact (Nat.div_mul_cancel (hdiv x hx)).symm.trans ((congrArg (· * g) hxy).trans (Nat.div_mul_cancel (hdiv y hy)))
  have hpr : C.gcd id = 1 := by
    change (B.image (· / g)).gcd id = 1
    rw [gcd_image]; exact gcd_div_id_eq_one hb (hpos b hb)
  have hCpos (z) (hz : z ∈ C) : z ≠ 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (Nat.div_pos (Nat.le_of_dvd (hpos x hx).bot_lt (hdiv x hx)) hg.bot_lt).ne'
  have hS : Supported C S := by
    intro u hu v hv huv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have hne : x ≠ y := fun h => huv (h ▸ rfl)
    have h := hs x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 hne
    have ha := hpos x hx
    rw [←Nat.add_div_of_dvd_left (hdiv y hy)]
    exact (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (dvd_add (hdiv x hx) (hdiv y hy))) (by omega : x+y ≠ 0)).trans h
  have hbnd := primitive_bound (A := C) (by rwa [hcard]) hCpos hpr hp hS
  simpa only [hcard] using hbnd

/-- The prime support of the product in the problem. -/
def support (A : Finset ℕ) : Finset ℕ := (∏ x ∈ A.offDiag, (x.1+x.2)).primeFactors

private lemma supported_self (A : Finset ℕ) : Supported A (support A) := by
  intro x hx y hy hne
  have hmem : (x,y) ∈ A.offDiag := mem_offDiag.mpr ⟨hx,hy,hne⟩
  refine Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1+z.2) hmem) ?_
  apply prod_ne_zero_iff.mpr; intro z hz; have := (mem_offDiag.mp hz).2.2; omega

/-- A convenient bound uniform over *all* sets of a specified cardinality. -/
theorem bound_for_set {A : Finset ℕ} (hn : 2 < A.card) :
    (A.card:ℝ) - 1 ≤ 8 * ((support A).card:ℝ)^2 * (((support A).card:ℝ)+1) * (1 + log A.card) := by
  have hm : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h : 0 ∈ A
    · rw [card_erase_add_one h]
    · simp [Finset.erase_eq_of_notMem h]
  have hle := card_le_card (erase_subset 0 A)
  have hN : 1 < (A.erase 0).card := by omega
  have he := smooth_card_bound hN (fun p hp => Nat.prime_of_mem_primeFactors hp) (supported_self A)
  have hh := harmonic_le_one_add_log (A.erase 0).card
  have hl : log (A.erase 0).card ≤ log A.card := log_le_log (by exact_mod_cast (by omega : 0 < (A.erase 0).card)) (by exact_mod_cast hle)
  calc (A.card:ℝ) - 1 ≤ ((A.erase 0).card:ℝ) := by exact_mod_cast (by omega : (A.card:ℤ) - 1 ≤ ((A.erase 0).card:ℤ))
       _ ≤ _ := he
       _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans (by linarith only [hl])) (by positivity)

end
end Erdos126.ResidueBound
