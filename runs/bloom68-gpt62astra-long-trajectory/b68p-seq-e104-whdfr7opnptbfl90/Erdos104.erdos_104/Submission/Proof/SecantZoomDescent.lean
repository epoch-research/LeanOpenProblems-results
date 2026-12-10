import Submission.Proof.SecantZoomSplit

/-! # Finite extremal descent and uniform relative asymptotics

An inhomogeneous envelope avoids exchanging two limsups. To improve an old
slope `u` we allow a **new** additive constant. At a nonsaturated split use
the old bound (pay its old constant per occupied point). At a saturated split
the tilted excess `m - u' W` cannot decrease on passing to the dominant
child; descend in its strictly smaller integer product. Thus the new
constant is paid only once along a dominant chain, regardless of depth.
-/
namespace SecantZoom
noncomputable section
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def Admits (u : ℝ) := ∃ K : ℝ, 0 ≤ K ∧ ∀ Z : Zoom, Sector Z.l Z.L → Z.m ≤ u*Z.W+K

theorem Admits.mono {u v : ℝ} (h : Admits u) (hu : u ≤ v) : Admits v := by
  obtain ⟨K,hK,hh⟩ := h; exact ⟨K,hK,fun Z hs => (hh Z hs).trans (by linarith only [mul_le_mul_of_nonneg_right hu Z.L.W_nonneg])⟩

theorem sector_admits (chart : StaticChart) {r : ℝ} (hr : 0 < r) : Admits r := by
  obtain ⟨δ,hd,d1,dom⟩ := Split.dominant hr
  let q := 1-δ/2
  have qp : 0 ≤ q := by dsimp [q]; linarith
  have qlt : q < 1 := by dsimp [q]; linarith
  have improve {u : ℝ} (up : 0 < u) (old : Admits u) : Admits (max r (q*u)) := by
    let v := max r (q*u); have rv : r ≤ v := le_max_left ..; have qv : q*u ≤ v := le_max_right ..
    obtain ⟨K,hK,prev⟩ := old
    let η := δ*u*r^2/(8*(K+1)); have ep : 0 < η := by dsimp [η]; positivity
    obtain ⟨B,hB,occ⟩ := Split.occupied chart ep
    let C := 1+(K+1)*B; have C1 : 1 ≤ C := by dsimp [C]; linarith only [mul_nonneg (show 0 ≤ K+1 by linarith) hB]
    have C0 : 0 ≤ C := by linarith
    refine ⟨C,C0,?_⟩
    suffices H : ∀ n : ℕ, ∀ Z : Zoom, Z.L.prod=n → Sector Z.l Z.L → Z.m ≤ v*Z.W+C from fun Z => H _ Z rfl
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Z size sec
      have vn : 0 ≤ v*Z.W := mul_nonneg (hr.le.trans rv) Z.L.W_nonneg
      by_cases split : 1 < Z.T.sites.card
      · by_cases low : Z.m ≤ r*Z.W
        · linarith only [low,mul_le_mul_of_nonneg_right rv Z.L.W_nonneg,C0]
        obtain ⟨D⟩ := Z.has_split split
        have hw : 0 < Z.W := by
          have hm : (0:ℝ) < Z.m := by exact_mod_cast (show 0 < Z.T.sites.card by omega)
          linarith only [marks_le Z.T Subset.rfl,hm]
        by_cases sat : (1-δ)*Z.W ≤ ∑ u ∈ D.U, D.w u
        · obtain ⟨p,_,loss,lt⟩ := dom D sec hw sat
          have h := ih _ (lt.trans_eq size) (D.child p) rfl (sec.mono (D.sub_parent p))
          have spend := mul_le_mul_of_nonneg_right rv (sub_nonneg.mpr (Lists.W_mono (D.sub_parent p)))
          change (D.child p).m ≤ v*D.w p+C at h
          nlinarith only [loss,h,spend]
        · have cap := sum_le_sum (s:=D.U) (fun p _ => prev (D.child p) (sec.mono (D.sub_parent p)))
          change (∑ p ∈ D.U, D.m p) ≤ ∑ p ∈ D.U, (u*D.w p+K) at cap
          rw [D.count,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at cap
          have bal := balance Z.T Subset.rfl hr (le_of_not_ge low)
          have bill := mul_le_mul_of_nonneg_left (occ D) (show 0 ≤ K+1 by linarith)
          have ident : (K+1)*η = δ*u/8*r^2 := by dsimp [η]; field_simp
          have gain : (K+1)*(η*(Z.L.N:ℝ)^2) ≤ δ*u/2*Z.W := by
            rw [← mul_assoc,ident,mul_assoc]; nlinarith only [mul_le_mul_of_nonneg_left bal (mul_nonneg hd.le up.le)]
          have loose := mul_le_mul_of_nonneg_left (le_of_not_ge sat) up.le
          have room := mul_le_mul_of_nonneg_right qv Z.L.W_nonneg
          dsimp [q] at room; dsimp [C]; nlinarith only [room,gain,bill,loose,cap,(Nat.cast_nonneg D.U.card : (0:ℝ) ≤ D.U.card)]
      · have small : Z.m ≤ 1 := by exact_mod_cast le_of_not_gt split
        linarith only [small,vn,C1]
  have all (n : ℕ) : Admits (max r (2*q^n)) := by
    induction n with
    | zero => refine (show Admits 2 from ⟨0,by norm_num,fun Z _ => by simpa using marks_le Z.T Subset.rfl⟩).mono ?_; simp
    | succ n ih =>
      apply (improve (lt_of_lt_of_le hr (le_max_left ..)) ih).mono
      apply max_le (le_max_left ..); rw [mul_max_of_nonneg _ _ qp,pow_succ]; apply max_le
      · exact (mul_le_of_le_one_left hr.le qlt.le).trans (le_max_left ..)
      · exact (le_max_right r _).trans_eq' (by ring_nf)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hr) qlt
  simpa [max_eq_left (show 2*q^n ≤ r by linarith)] using all n

/-- Actual relative little-oh, with a common threshold for arbitrary sector,
scale tree, and lists. -/
theorem uniform_relative (chart : StaticChart) (ε : ℝ) (he : 0 < ε) : ∃ T : ℝ, 0 < T ∧
    ∀ Z : Zoom, T ≤ Z.W → Z.m ≤ ε*Z.W := by
  let d := ε^3/4; have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨e,ep,cut⟩ := sector_filter d hd
  obtain ⟨K,hK,adm⟩ := sector_admits chart (half_pos ep)
  refine ⟨2*K/e+1,by positivity,fun Z hw => ?_⟩
  by_contra! dense
  have wp : 0 < Z.W := lt_of_lt_of_le (by positivity : 0 < 2*K/e+1) hw
  have hn : 0 < Z.L.N := Nat.pos_of_ne_zero (fun h => by have q := Z.L.W_le_sq; rw [h] at q; norm_num at q; linarith)
  have bal := balance Z.T Subset.rfl he dense.le
  have hh : d*(Z.L.N:ℝ)^2 ≤ Z.m := by dsimp [d]; nlinarith only [mul_le_mul_of_nonneg_left bal he.le,dense]
  obtain ⟨S,hs,hms,sec⟩ := cut Z Z.L.N hn le_rfl hh
  have old := adm (Z.cut S hs) sec
  have wle : (Z.cut S hs).W ≤ Z.W := Lists.W_mono (lists_mono Z.T hs)
  have bound := mul_le_mul_of_nonneg_left (wle.trans Z.L.W_le_sq) (half_pos ep).le
  change (S.card:ℝ) ≤ _ at old
  have ne : (Z.L.N:ℝ)^2 ≤ 2*K/e := (le_div_iff₀ ep).mpr (by linarith only [old,hms,bound])
  linarith only [ne,hw,Z.L.W_le_sq]

/-- The `o(n²)` formulation with an arbitrary ambient pin budget. -/
theorem uniform_square (chart : StaticChart) (ε : ℝ) (he : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Z : Zoom,
    Z.L.N ≤ n → Z.m ≤ ε*(n:ℝ)^2 := by
  obtain ⟨T,hT,hh⟩ := uniform_relative chart ε he
  obtain ⟨n₀,hn⟩ := exists_nat_gt (max 1 (2*T/ε))
  refine ⟨n₀,fun n hn' Z hN => ?_⟩
  by_cases h : T ≤ Z.W
  · exact (hh Z h).trans (mul_le_mul_of_nonneg_left (Z.L.W_le_sq.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) 2)) he.le)
  · have big := hn.trans_le (Nat.cast_le.mpr hn'); have np := (le_max_left ..).trans big.le
    have ht := (div_le_iff₀ he).mp ((le_max_right ..).trans big.le)
    nlinarith only [ht,marks_le Z.T Subset.rfl,le_of_not_ge h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right np (Nat.cast_nonneg n)) he.le]
end
end SecantZoom
