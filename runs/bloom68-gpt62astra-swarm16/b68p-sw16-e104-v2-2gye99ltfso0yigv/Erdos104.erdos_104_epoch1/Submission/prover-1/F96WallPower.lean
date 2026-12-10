import Submission.F96Sweep
import Submission.F96KST
import Submission.F96BadLabels

/-! # Polynomial-precision packet test for a growing unary wall

`PoweredTwins` is a bound on genuine paired *subfamilies* at the local site cap. It is
not assumed just on the whole original diagram. `bound_of_sweeps` uses the number of
paired stars only at one explicitly chosen inverse-density precision. The exponent of
the resulting bound is independent of the fixed density and of the alternate cutoff.
-/

noncomputable section
namespace Erdos104.F96WallPower

open F96Cleanup F96Cleanup.Stars PinTable F96Packet F96KST F96BadLabels Finset
open Classical in
attribute [local instance] propDecidable

variable {E : Type*} {D : Stars E}

def PoweredTwins (D : Stars E) (C d : ℕ) : Prop := ∀ H ⊆ D.es, ∀ N j : ℕ, 0 < j →
  C*(j+1)^d ≤ N → (H.image D.a).card ≤ N → (H.image D.b).card ≤ N → (H.image D.c).card ≤ N →
    InjTwinCap (D.restrict H) (N^2 / j)

theorem moment_of_quota {k L M s t : ℕ} (G : D.Certified) (loads : D.Loads M) (hL : 202 ≤ L)
    (hk : k = t*L^10) (ht : L ≤ t) (hM : M ≤ t) (hs : s ≤ t) (mass : k^2 ≤ L*D.es.card)
    (ha : (D.es.image D.a).card ≤ L*k) (hC : D.labels.card ≤ L*k) (bad : (D.exceptional t).card ≤ t) :
    (s-1)*(rowTuples D).card < D.goodEdges.card := by
  have hpos : 0 < t := by omega
  have hkpos : 0 < k := by rw [hk]; positivity
  have good := goodEdges_moment G loads ha hC (D.exceptional t) bad
    (fun z hz hn => by_contra fun h => hn (mem_filter.mpr ⟨hz,h⟩))
  by_contra! h
  have upper : D.goodEdges.card ≤ s*(L*k)^3 := h.trans (Nat.mul_le_mul (Nat.sub_le ..)
    ((card_rowTuples_le D).trans (Nat.pow_le_pow_left ha 3)))
  have hmass : k^6 ≤ L^3*D.es.card^3 := by
    simpa only [← pow_mul,mul_pow] using Nat.pow_le_pow_left mass 3
  have hc : k ≤ L^8*(s+160*M+40*t) := by
    apply Nat.le_of_mul_le_mul_left (c := k^5) _ (pow_pos hkpos 5)
    calc
      _ = k^6 := by ring
      _ ≤ _ := hmass
      _ ≤ L^3*((L*k)^2*(s*(L*k)^3+(160*M+8*t+32*t)*(L*k)^3)) :=
        Nat.mul_le_mul_left _ (good.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right upper _)))
      _ = _ := by ring
  have hf : 201*t < t*L^2 := by
    calc
      _ < L*t := (Nat.mul_lt_mul_right hpos).2 (by omega)
      _ ≤ L^2*t := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      _ = _ := Nat.mul_comm ..
  have hh : s+160*M+40*t ≤ 201*t := by omega
  have hcontra : L^8*(s+160*M+40*t) < k := calc
    _ < L^8*(t*L^2) := (Nat.mul_lt_mul_left (show 0 < L^8 by positivity)).2 (hh.trans_lt hf)
    _ = k := by rw [hk]; ring
  exact hc.not_gt hcontra

theorem bad_le_of_precision {M L t : ℕ} (A : Actual D) (hm : AltCap D M) (hL : 202 ≤ L) (hM : M+1 ≤ L)
    (ht : L ≤ t) (ha : (D.es.image D.a).card ≤ t*L^11) (hc : D.labels.card ≤ t*L^11)
    (cap : InjTwinCap D ((t*L^11)^2 / L^36)) : (D.exceptional t).card ≤ t := by
  have htpos : 0 < t := by omega
  rw [← badLabels_succ]
  let N := t*L^11
  let j := L^36
  have h := badLabels_square A hm (TwinCap.of_injective hm cap) ha hc (show 12 ≤ t+1 by omega)
  have h' : (badLabels D (t+1)).card * t^2 ≤ 4*(M+1)*N*(M*(N^2/j)) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 2)).trans h
  have hm3 : 4*(M+1)*M ≤ L^3 := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul (show 4 ≤ L by omega) hM) (show M ≤ L by omega)).trans_eq (by ring)
  have hj : 0 < j := by dsimp [j]; positivity
  apply Nat.le_of_mul_le_mul_left (c := j*t^2) _ (by positivity)
  calc
    _ = j*((badLabels D (t+1)).card*t^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left j h'
    _ = (4*(M+1)*M*N)*(j*(N^2/j)) := by ring
    _ ≤ (L^3*N)*(N^2) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm3) (Nat.mul_div_le ..)
    _ = j*t^2*t := by dsimp [j,N]; ring

def widthExp (d : ℕ) : ℕ := 37*d+11

theorem widthExp_pos (d : ℕ) : 0 < widthExp d := by unfold widthExp; omega

theorem packet_hit {H : Finset E} (hH : H ⊆ D.es) {C d M L k s : ℕ} (G : D.Certified)
    (hM : AltCap D M) (law : PoweredTwins D C d) (hs : 0 < s) (hL : 202 ≤ L) (hc₀ : C ≤ L)
    (hm₀ : M+1 ≤ L) (hs₀ : s ≤ L) (hk : k = L^(widthExp d)) (W : Finset ℂ) (width : W.card ≤ k)
    (pins : H.image D.b ⊆ W) (ha : (H.image D.a).card ≤ L*k) (hc : (H.image D.c).card ≤ L*k)
    (mass : k^2 ≤ L*H.card) : (H ∩ Hit D s W).Nonempty := by
  let t := L^(37*d+1)
  have hLp : 0 < L := by omega
  have ht : L ≤ t := Nat.le_self_pow (by omega) L
  have hk' : k = t*L^10 := by simpa only [t,←pow_add,widthExp] using hk
  have hN : L*k = t*L^11 := by rw [hk']; ring
  have hJ : L^36+1 ≤ L^37 := by
    calc
      _ ≤ L^36+L^36 := Nat.add_le_add_left (Nat.one_le_pow 36 L hLp) _
      _ ≤ L^36*L := by nlinarith only [show 2 ≤ L by omega, Nat.zero_le (L^36*(L-2)),
                                         Nat.mul_le_mul_left (L^36) (show 2 ≤ L by omega)]
      _ = _ := by ring
  have threshold : C*(L^36+1)^d ≤ L*k := calc
    _ ≤ L*(L^37)^d := Nat.mul_le_mul hc₀ (Nat.pow_le_pow_left hJ _)
    _ = t := by dsimp [t]; rw [pow_add, pow_one, pow_mul]; ring
    _ ≤ t*L^11 := Nat.le_mul_of_pos_right _ (pow_pos hLp 11)
    _ = _ := hN.symm
  have hb := (card_le_card pins).trans (width.trans (Nat.le_mul_of_pos_left _ hLp))
  have cap := law H hH _ (L^36) (pow_pos hLp _) threshold ha hb hc
  have A := Actual.of_certified G
  have alt := hM.on_subset hH
  have bad := bad_le_of_precision (A.on_subset hH) alt hL hm₀ ht (hN ▸ ha) (hN ▸ hc) (hN ▸ cap)
  apply hit_of_moment D hH hs pins
  exact moment_of_quota (G.restrict hH) ((A.loads hM).restrict hH) hL hk' ht (by omega) (by omega) mass ha hc bad

def wallExp (d s : ℕ) : ℕ := 5 + widthExp d * (3*s+2)

theorem bound_of_sweeps {M C d n L s T : ℕ} (G : D.Certified) (hm : AltCap D M)
    (law : PoweredTwins D C d) (hL : 202 ≤ L) (hM : M+1 ≤ L) (hC : C ≤ L) (hs : 0 < s) (hsL : s ≤ L)
    (hT : T ≤ L^2) (cap : CommonCap D s T)
    (sweeps : ∀ k, 2 ≤ k → k ≤ n → Nonempty (Sweep D.es D.a D.b D.c n L k)) : n ≤ L^(wallExp d s) := by
  classical
  let k := L^(widthExp d)
  have hLp : 0 < L := by omega
  have hkl : L ≤ k := Nat.le_self_pow (widthExp_pos d).ne' _
  by_cases hkn : k ≤ n
  · obtain ⟨S⟩ := sweeps k (by omega) hkn
    have A := Actual.of_certified G
    have ab : ABCap D := fun x y => (A.pair_caps x y).1
    have hp : ∀ H ∈ S.packets, ∃ W ∈ S.menu, (H ∩ Hit D s W).Nonempty := by
      intro H hH
      obtain ⟨W,hW,hp⟩ := S.pins H hH
      exact ⟨W,hW,packet_hit (S.inside H hH) G hm law hs hL hC hM hsL rfl W (S.width W hW) hp
        (S.free₁ H hH) (S.free₂ H hH) (S.mass H hH)⟩
    have overlap : ∀ e ∈ D.es, (S.packets.filter (fun H => e ∈ H)).card ≤ 1 := by
      intro e he
      apply card_le_one.mpr
      intro H h H' h'
      exact by_contra fun hn => disjoint_left.mp (S.separate H (mem_filter.mp h).1 H' (mem_filter.mp h').1 hn)
        (mem_filter.mp h).2 (mem_filter.mp h').2
    have count := packet_count_le D S.packets id S.menu cap ab hp overlap
    simp only [one_mul] at count
    have sum : (∑ W ∈ S.menu, W.card^(3*s)) ≤ L*n*(k^(3*s)) :=
      (sum_le_card_nsmul _ _ _ fun W hW => Nat.pow_le_pow_left (S.width W hW) _).trans
        (Nat.mul_le_mul_right _ S.menu_size)
    have npos : 0 < n := by omega
    apply Nat.le_of_mul_le_mul_left (c := n) _ npos
    calc
      _ = n^2 := (sq n).symm
      _ ≤ _ := S.many
      _ ≤ L*k^2 * (2*T * (L*n*k^(3*s))) :=
        Nat.mul_le_mul_left _ (count.trans (Nat.mul_le_mul_left _ sum))
      _ ≤ L*k^2 * (L*L^2 * (L*n*k^(3*s))) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 2 ≤ L by omega) hT))
      _ = n*L^(wallExp d s) := by
        dsimp [wallExp,k]; rw [pow_add L 5, pow_mul L (widthExp d), pow_add _ (3*s) 2]; ring
  · apply (le_of_lt (not_le.mp hkn)).trans (Nat.pow_le_pow_right hLp ?_)
    dsimp [wallExp]; nlinarith only [Nat.mul_le_mul_left (widthExp d) (show 1 ≤ 3*s+2 by omega)]

theorem uniform_wall : ∃ s B : ℕ, ∀ {E : Type*} (D : Stars E) (C d M n L : ℕ),
    D.Certified → AltCap D M → PoweredTwins D C d → 202 ≤ L → M+2 ≤ L → C ≤ L → s ≤ L → B ≤ L →
    (∀ k, 2 ≤ k → k ≤ n → Nonempty (Sweep D.es D.a D.b D.c n L k)) → n ≤ L^(wallExp d s) := by
  obtain ⟨s,B,hs,_,rect⟩ := exists_commonCap
  refine ⟨s,B,fun D C d M n L G alt law hL hM hC hsL hB sweep => ?_⟩
  have A := Actual.of_certified G
  have common := rect D G (A.loads alt).bc (pinLoad_of_global G alt)
  exact bound_of_sweeps G alt law hL (by omega) hC hs hsL
    ((Nat.mul_le_mul hB hM).trans_eq (sq L).symm) common sweep

def SweepLaw (D : Stars E) (n m A g : ℕ) : Prop :=
  n ≤ A*(m+1)^g ∨ ∀ k, 2 ≤ k → k ≤ n → Nonempty (Sweep D.es D.a D.b D.c n (A*(m+1)^g) k)

theorem polynomial_wall (d g : ℕ) : ∃ p : ℕ, ∀ C M A : ℕ, ∃ B : ℕ, ∀ {E : Type*} (D : Stars E) (n m : ℕ),
    D.Certified → AltCap D M → PoweredTwins D C d → SweepLaw D n m A g → n ≤ B*(m+1)^p := by
  obtain ⟨s,V,h⟩ := uniform_wall
  let e := wallExp d s
  let p := g*(e+1)
  refine ⟨p,fun C M A => ?_⟩
  let b := 202+(M+2)+C+s+V+A
  refine ⟨max A (b^e),fun D n m G hM law hS => ?_⟩
  rcases hS with small | large
  · apply small.trans (Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_right (Nat.succ_pos _) ?_))
    dsimp [p]; rw [Nat.mul_succ]; omega
  · let L := b*(m+1)^g
    have hb : b ≤ L := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos m) _)
    have grow (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : Nonempty (Sweep D.es D.a D.b D.c n L k) :=
      (large k hk hkn).map fun S => S.weaken Subset.rfl (Nat.mul_le_mul_right _ (show A ≤ b by dsimp [b]; omega))
    have H := h D C d M n L G hM law (by dsimp [b] at hb; omega) (by dsimp [b] at hb; omega)
      (by dsimp [b] at hb; omega) (by dsimp [b] at hb; omega) (by dsimp [b] at hb; omega) grow
    calc
      n ≤ L^e := H
      _ = b^e*(m+1)^(g*e) := by simp only [L,mul_pow,pow_mul]
      _ ≤ _ := Nat.mul_le_mul (le_max_right ..) (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [p]; rw [Nat.mul_succ]; omega))

theorem growing_wall (d g : ℕ) : ∃ p0 : ℕ, 0 < p0 ∧ ∀ C M A J : ℕ, ∃ r0 : ℕ,
    ∀ r ≥ r0, ∀ {E : Type*} (D : Stars E) (n m : ℕ), r^p0 ≤ n → m ≤ J*r → D.Certified → AltCap D M →
      PoweredTwins D C d → ¬SweepLaw D n m A g := by
  obtain ⟨p,h⟩ := polynomial_wall d g
  refine ⟨p+1,Nat.succ_pos _,fun C M A J => ?_⟩
  obtain ⟨B,hB⟩ := h C M A
  refine ⟨B*(J+1)^p+1,fun r hr _ D n m hn hm G alt law sweeps => ?_⟩
  have hrpos : 0 < r := by omega
  have low := hn.trans (hB D n m G alt law sweeps)
  have deg : m+1 ≤ (J+1)*r := by rw [Nat.succ_mul]; omega
  have high : B*(m+1)^p < r^(p+1) := calc
    _ ≤ B*((J+1)*r)^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left deg _)
    _ = r^p*(B*(J+1)^p) := by rw [mul_pow]; ring
    _ < r^p*r := (Nat.mul_lt_mul_left (pow_pos hrpos _)).2 (by omega)
    _ = _ := (pow_succ ..).symm
  exact low.not_gt high

end Erdos104.F96WallPower
end
