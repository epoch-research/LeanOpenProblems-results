import Submission.FarLocalGains
import Submission.FarCoverAll
import Submission.FarReverse
import Submission.FarEndBounds

/-! The distant-stage certificate for arbitrary subpools, in both orientations. -/
noncomputable section
namespace Erdos66.Assembly.Design
open Far.Global Geom Geom.Remote Filter

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

private theorem asc_uniform : ∃ N : ℕ, ∀ᶠ n : ℕ in atTop,
    edgeMass W.lay (θ W) (asc W.lay n) ≤ ((N : ℝ) + 8) * (1 + L n)^3 * binCap W n ∧
      ∀ v, starMass W.lay (θ W) n (asc W.lay n) v ≤ ((N : ℝ) + 8) * (1 + L n)^3 * binCap W n := by
  obtain ⟨M, hM⟩ := W.S.exists_farFacts (by decide)
  refine ⟨M + 1, ?_⟩
  filter_upwards [eventually_ge_atTop (W.S.B 32), W.aligned.eventually_farStartup (by decide) (M + 1)]
    with n hn hstartup
  apply cover_all W (M + 1) hn (Nat.succ_pos _)
  · intro x Q hx hne ha hfixed
    have hpair (z : Pair) (hz : z ∈ Q) :=
      hstartup z.1 z.2 ((hfixed z hz) ▸ hx) (mem_asc.mp (ha hz)).1
    exact startup_single_gain W hne ha hfixed (fun z hz => (hpair z hz).1)
      (fun z hz => (hpair z hz).2.trans (small_le_binCap W n))
  · intro s t u Q hne ha hd hlarge
    apply mature_bin_gain W hne ha hd
    intro z hz
    have h := mem_asc.mp (ha hz)
    exact hM _ _ _ ((Nat.le_succ M).trans (hlarge z hz)) h.1 h.2.1

open Classical in
/-- Uniform remote control over the actual integers, not over signature representatives. -/
def remoteControl (hcharge : ∀ t K h R, (Far.budget t : ℝ) ≤ charge t K h R 0)
    (R : ℕ → Finset Seam.RepPair)
    (hR : ∀ n z, z ∈ R n → z.1+z.2=n ∧ W.lay.live z.1 ∧ W.lay.live z.2 ∧
      (W.lay.stage z.1 + 2 ≤ W.lay.stage z.2 ∨ W.lay.stage z.2 + 2 ≤ W.lay.stage z.1)) :
    Seam.RemoteControl W.lay.key (W.S.keyProb 32 W.lay) R := by
  classical
  have hor (n z) (hz : z ∈ R n) : z ∈ asc W.lay n ∨ z.swap ∈ asc W.lay n := by
    obtain ⟨hn, ha, hb, hs | hs⟩ := hR n z hz
    · exact Or.inl (mem_asc.mpr ⟨hn, hs, ha, hb⟩)
    · exact Or.inr (mem_asc.mpr ⟨(Nat.add_comm ..).trans hn, hs, hb, ha⟩)
  refine { free := Remote.free W.lay, W := fun n => 2*Far.width (k W n), H := fun _ => 1,
           K := fun n => Far.star (k W n), K_pos := .of_forall (fun _ => Far.star_pos _),
           copies := ?_, free_card := ?_, remote_mass := ?_, neighbor_mass := ?_,
           threshold_small := paid_threshold W hcharge }
  · filter_upwards [asc_copies W] with n hc a b
    apply (two_way_copies W.lay (hor n) a b).trans
    rw [two_mul]
    exact Nat.add_le_add (hc a b) (hc b a)
  · exact .of_forall (fun _ _ _ => (Finset.card_singleton _).le)
  · obtain ⟨N, hN⟩ := W.asc_uniform
    filter_upwards [hN, paid_pool W hcharge N] with n hu hp
    exact (two_way_mass W.lay (θ W) (hor n)).trans
      ((mul_le_mul_of_nonneg_left hu.1 zero_le_two).trans hp)
  · obtain ⟨N, hN⟩ := W.asc_uniform
    filter_upwards [hN, paid_pool W hcharge N] with n hu hp v _
    have hd := (two_way_star W.lay (θ W) n (hor n) v).trans (hu.2 v)
    have hpos : (0:ℝ) ≤ ((N:ℝ)+8)*(1+L n)^3*binCap W n :=
      by positivity [L_nonneg n, binCap_nonneg W n]
    exact hd.trans ((le_mul_of_one_le_left hpos one_le_two).trans hp)

end Erdos66.Assembly.Design
