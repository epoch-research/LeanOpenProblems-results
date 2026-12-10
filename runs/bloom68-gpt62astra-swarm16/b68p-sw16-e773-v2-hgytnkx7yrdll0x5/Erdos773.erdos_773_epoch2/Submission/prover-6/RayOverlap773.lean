import Submission.RayTwin773
import Submission.PacketRows773

/-! # Two low-gcd packets at the same original nodes

Each row contributes a graph in the clipped plus difference host, with one
actual phase over every good lag. We intersect graphs *before* projecting.
-/

namespace Erdos773.RayPacket

open Finset RowRays RayHost

/-- The common universe of actual labels. There is no horizontal bound on `Y`. -/
noncomputable def overlapNodes (Y : Host) (N : ℕ) : Host :=
  (W Y 1).filter fun x => |x.1| ≤ 4*(N:ℤ)

theorem overlapNodes_fiber_le {Y : Host} {K : ℕ} (hY : SmallHost Y K) (hK : 0 < K)
    (N : ℕ) (h : ℤ) : ((overlapNodes Y N).filter (·.1 = h)).card ≤ K^4 := by
  calc
    _ ≤ ((W Y 1).filter (·.1 = h)).card := card_le_card (filter_subset_filter _ (filter_subset ..))
    _ = _ := (card_vertFiber _ _).symm
    _ ≤ K^4 := hY.card_W hK 1 h

theorem overlapNodes_card_le {Y : Host} {K : ℕ} (hY : SmallHost Y K) (hK : 0 < K)
    (N : ℕ) : (overlapNodes Y N).card ≤ (8*N+1)*K^4 := by
  let I := Icc (-(4*(N:ℤ))) (4*N)
  have len : I.card = 8*N+1 := by dsimp only [I]; rw [Int.card_Icc]; omega
  have hm (x : ℤ × Phase) (hx : x ∈ overlapNodes Y N) : x.1 ∈ I :=
    mem_Icc.mpr (abs_le.mp (mem_filter.mp hx).2)
  calc
    _ ≤ K^4*I.card := card_le_mul_card_image_of_maps_to (f := Prod.fst) hm _
      (fun h _ => overlapNodes_fiber_le hY hK N h)
    _ = _ := by rw [len, mul_comm]

/-- Realize a row's distinct-lag certificate by its graph of chosen original nodes. -/
private theorem support_of_packet {Y : Host} {M N K : ℕ} {p : ℕ × ℕ} (hp : Packet Y M N K p) :
    ∃ (t : ℕ) (v : Phase) (S : Host), (0 < t ∧ t ≤ K) ∧
      (M^2 ≤ K*(t*bare p) ∧ t*bare p ≤ K*M^2) ∧ N ≤ K*(lags S).card ∧
      S ⊆ overlapNodes Y N ∧ ∀ x ∈ S,
        ‖(t*bare p) • x.2 - x.1 • v‖ ≤ (K:ℝ)*(M:ℝ)^2/N := by
  classical
  obtain ⟨t,v,A,ht,htK,hlo,hhi,hc,hh⟩ := hp
  choose! z hz err using fun h (ha : h ∈ A) => (hh h ha).2
  let S : Host := A.image fun h => (h,z h)
  have hlag : lags S = A := by simp [lags,S,image_image,Function.comp_def]
  refine ⟨t,v,S,⟨ht,htK⟩,⟨hlo,hhi⟩,hlag ▸ hc,?_,?_⟩
  · intro x hx
    obtain ⟨h,ha,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨hz h ha,(hh h ha).1⟩
  · intro x hx
    obtain ⟨h,ha,rfl⟩ := mem_image.mp hx
    exact err h ha

private theorem density_of_mul {a k n : ℕ} (hk : 0 < k) (h : n ≤ k*a) :
    (1/(k:ℝ))*(n:ℝ) ≤ a := by
  rw [one_div_mul_eq_div, div_le_iff₀ (show (0:ℝ) < k by exact_mod_cast hk), mul_comm]
  exact_mod_cast h

/-- Relative to `(2M)²` possible row pairs and `9NK⁴` possible labels, the
unnormalized incidence density is at least `1/(36K⁶)`. -/
private theorem packet_mass {M N K : ℕ} {P : Finset (ℕ × ℕ)} {S : (ℕ × ℕ) → Host}
    (hK : 0 < K) (hc : M^2 ≤ K*P.card) (hs : ∀ p ∈ P, N ≤ K*(lags (S p)).card) :
    1/((36*K^6:ℕ):ℝ)*((2*M:ℕ):ℝ)^2*((9*N*K^4:ℕ):ℝ) ≤ ∑ p ∈ P, ((S p).card:ℝ) := by
  have hr : (2*M)^2 ≤ (4*K)*P.card := calc
    _ = 4*M^2 := by ring
    _ ≤ 4*(K*P.card) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring
  have hd (p : ℕ × ℕ) (hp : p ∈ P) : 9*N*K^4 ≤ (9*K^5)*(S p).card := calc
    _ ≤ 9*(K*(lags (S p)).card)*K^4 := by gcongr; exact hs p hp
    _ ≤ 9*(K*(S p).card)*K^4 := by gcongr; exact card_image_le
    _ = _ := by ring
  have hm := PacketRows.mass_of_rich_rows
    (by positivity : 0 ≤ 1/((9*K^5:ℕ):ℝ)) (density_of_mul (by positivity) hr)
    (fun p hp => density_of_mul (by positivity) (hd p hp))
  rw [one_div_mul_one_div, ← Nat.cast_mul, show (4*K)*(9*K^5) = 36*K^6 by ring,
    Nat.cast_pow] at hm
  exact hm

/-- Bare-gcd cutoff parameter in the ordered, distinct row-pair selector. -/
def overlapCut (K : ℕ) : ℕ := 68*(36*K^6)^2

/-- The two row multipliers cost `K²`; the four cross-gcds cost `overlapCut K ^ 4`. -/
def overlapCost (K : ℕ) : ℕ := K^2*(overlapCut K)^4

theorem overlapCut_eq (K : ℕ) : overlapCut K = 88128*K^12 := by unfold overlapCut; ring

theorem overlapCost_eq (K : ℕ) : overlapCost K = 88128^4*K^50 := by
  rw [overlapCost, overlapCut_eq]; ring

theorem overlapCost_le_pow (K : ℕ) : overlapCost K ≤ (2*K)^66 := by
  rw [overlapCost_eq, mul_pow]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · norm_num
  · exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hK (by decide))

private theorem mul_cut_le_cost (K : ℕ) : K*overlapCut K ≤ overlapCost K :=
  Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) K)
    (Nat.le_self_pow (by decide : 4 ≠ 0) (overlapCut K))

private theorem density_cut {D : ℕ} (hD : 0 < D) : (68:ℝ) ≤ (1/(D:ℝ))^2*((68*D^2:ℕ):ℝ) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]

private theorem lag_count_of_select {K N a : ℕ} (hK : 0 < K)
    (hh : (1/((36*K^6:ℕ):ℝ))^2*((9*N*K^4:ℕ):ℝ)/2 < ((K^4:ℕ):ℝ)*(a:ℝ)) :
    N ≤ (288*K^12)*a := by
  rw [one_div_pow, one_div_mul_eq_div, div_div, div_lt_iff₀ (by positivity)] at hh
  have h : 9*N*K^4 ≤ (K^4*a)*((36*K^6)^2*2) := by exact_mod_cast hh.le
  have h' : (9*K^4)*N ≤ (9*K^4)*((288*K^12)*a) := calc
    _ = 9*N*K^4 := by ring
    _ ≤ _ := h
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h' (by positivity)

/-- Selection on graphs of actual labels. Above the cutoff the rows are distinct;
below it any one successful modulus is already at most the allowed gcd. -/
theorem select_overlap_graphs {Y : Host} {M N K : ℕ} {P : Finset (ℕ × ℕ)}
    {t : (ℕ × ℕ) → ℕ} {S : (ℕ × ℕ) → Host}
    (hN : 0 < N) (hM : 0 < M) (hK : 0 < K) (hY : SmallHost Y K)
    (hP : P ⊆ (Icc 1 (2*M)).offDiag) (hc : M^2 ≤ K*P.card)
    (ht : ∀ p ∈ P, 0 < t p ∧ t p ≤ K) (hu : ∀ p ∈ P, t p * bare p ≤ K*M^2)
    (hs : ∀ p ∈ P, N ≤ K*(lags (S p)).card) (hS : ∀ p ∈ P, S p ⊆ overlapNodes Y N) :
    ∃ i ∈ P, ∃ j ∈ P, (overlapCut K ≤ (2*M)^2 → i ≠ j) ∧
      (t i*bare i).gcd (t j*bare j) ≤ overlapCost K ∧
      N ≤ (288*K^12)*(lags (S i ∩ S j)).card := by
  classical
  by_cases room : overlapCut K ≤ (2*M)^2
  · have hX := (overlapNodes_card_le hY hK N).trans
      (Nat.mul_le_mul_right (K^4) (show 8*N+1 ≤ 9*N by omega))
    obtain ⟨i,hi,j,hj,hne,_,hg,_,hlag⟩ := PacketRows.select_packet_lags
      (lag := Prod.fst) (by positivity : 0 < 2*M) (show 0 < overlapCut K by unfold overlapCut; positivity)
      room (by positivity) (by positivity) (density_cut (by positivity : 0 < 36*K^6)) hP hS hX
      (packet_mass hK hc hs) (fun h _ => overlapNodes_fiber_le hY hK N h) ht
    exact ⟨i,hi,j,hj,fun _ => hne,hg,lag_count_of_select hK hlag⟩
  · obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hM 2).trans_le hc))
    have hsm : M^2 ≤ overlapCut K :=
      (Nat.pow_le_pow_left (show M ≤ 2*M by omega) 2).trans (Nat.le_of_not_ge room)
    have hg := (hu p hp).trans ((Nat.mul_le_mul_left K hsm).trans (mul_cut_le_cost K))
    have hk : K ≤ 288*K^12 := by have := Nat.le_self_pow (by decide : 12 ≠ 0) K; omega
    exact ⟨p,hp,p,hp,fun h => (room h).elim,by simpa using hg,
      by simpa using (hs p hp).trans (Nat.mul_le_mul_right _ hk)⟩

/-- Sharper witness form: only the gcd and lag count incur the selection loss.
Both modulus ranges and both errors still have the original packet capacity `K`. -/
theorem family_overlap {Y : Host} {M N K : ℕ} (hN : 0 < N) (hM : 0 < M) (hK : 0 < K)
    (hY : SmallHost Y K) (hf : Family Y M N K) :
    ∃ (d e : ℕ) (v v' : Phase) (A : Finset ℤ), 0 < d ∧ 0 < e ∧ d.gcd e ≤ overlapCost K ∧
      M^2 ≤ K*d ∧ M^2 ≤ K*e ∧ d ≤ K*M^2 ∧ e ≤ K*M^2 ∧ N ≤ (288*K^12)*A.card ∧
      ∀ h ∈ A, |h| ≤ 4*(N:ℤ) ∧ ∃ z : Phase, (h,z) ∈ W Y 1 ∧
        ‖d • z - h • v‖ ≤ (K:ℝ)*(M:ℝ)^2/N ∧ ‖e • z - h • v'‖ ≤ (K:ℝ)*(M:ℝ)^2/N := by
  classical
  obtain ⟨P,hP,hc,hpack⟩ := hf
  choose! t v S ht hb hs hS err using fun p hp => support_of_packet (hpack p hp)
  obtain ⟨i,hi,j,hj,_,hg,hA⟩ := select_overlap_graphs hN hM hK hY hP hc ht (fun p hp => (hb p hp).2) hs hS
  have hpos (p) (hp : p ∈ P) : 0 < t p*bare p := Nat.mul_pos (ht p hp).1 (PacketRows.rowMod_pos (hP hp))
  refine ⟨t i*bare i,t j*bare j,v i,v j,lags (S i ∩ S j),hpos i hi,hpos j hj,hg,
    (hb i hi).1,(hb j hj).1,(hb i hi).2,(hb j hj).2,hA,?_⟩
  intro h hh
  obtain ⟨z,hz⟩ := mem_lags.mp hh
  obtain ⟨hzi,hzj⟩ := mem_inter.mp hz
  have hnode := mem_filter.mp (hS i hi hzi)
  exact ⟨hnode.2,z,hnode.1,err i hi (h,z) hzi,err j hj (h,z) hzj⟩

/-- Allow the caller to provide a larger common output capacity. -/
theorem twin_of_family_le {Y : Host} {M N K C : ℕ} (hN : 0 < N) (hM : 0 < M) (hK : 0 < K)
    (hY : SmallHost Y K) (hf : Family Y M N K) (hC : overlapCost K ≤ C) : Twin Y M N C := by
  obtain ⟨d,e,v,v',A,hd,he,hg,hld,hle,hud,hue,hc,hh⟩ := family_overlap hN hM hK hY hf
  have hcut : overlapCut K ≤ C :=
    (Nat.le_mul_of_pos_left _ hK).trans ((mul_cut_le_cost K).trans hC)
  rw [overlapCut_eq] at hcut
  have hk : K ≤ C := by have := Nat.le_self_pow (by decide : 12 ≠ 0) K; omega
  have hw : (K:ℝ)*(M:ℝ)^2/N ≤ (C:ℝ)*(M:ℝ)^2/N :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg _))
      (Nat.cast_nonneg N)
  refine ⟨d,e,v,v',A,hd,he,hg.trans hC,hld.trans (Nat.mul_le_mul_right _ hk),
    hle.trans (Nat.mul_le_mul_right _ hk),hud.trans (Nat.mul_le_mul_right _ hk),
    hue.trans (Nat.mul_le_mul_right _ hk),hc.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
  intro h ha
  obtain ⟨hb,z,hz,hv,hv'⟩ := hh h ha
  exact ⟨hb,z,hz,hv.trans hw,hv'.trans hw⟩

/-- Finite overlap theorem on a single plus host, with no room or asymptotic hypothesis. -/
theorem twin_of_family {Y : Host} {M N K : ℕ} (hN : 0 < N) (hM : 0 < M) (hK : 0 < K)
    (hY : SmallHost Y K) (hf : Family Y M N K) : Twin Y M N (overlapCost K) :=
  twin_of_family_le hN hM hK hY hf le_rfl

end Erdos773.RayPacket
