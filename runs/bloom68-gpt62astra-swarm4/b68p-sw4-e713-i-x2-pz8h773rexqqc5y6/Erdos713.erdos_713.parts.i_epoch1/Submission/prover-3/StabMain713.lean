import Submission.StabBalls713
import Submission.StabWedge713
import Submission.StabMoment713
import Submission.StabPack713

/-! Quantitative, hereditary-cap relative stability. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos713.Stab
variable {V : Type} [Fintype V]

private theorem capMono {G : SimpleGraph V} {L : V → Finset V} {R D ζ ζ' : ℝ}
    (h : Caps G L R D ζ) (hh : ζ ≤ ζ') : Caps G L R D ζ' where
  self_mem := h.self_mem
  heavy := h.heavy
  sum_le := h.sum_le
  bad_le := h.bad_le.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))

private theorem crude {G : SimpleGraph V} {L : V → Finset V} {R D ζ : ℝ}
    (hn : 0 < nr V) (hr : 1 ≤ R) (hd : 0 < D) (hrel : D^2 = R * nr V)
    (hc : Caps G L R D ζ) (hz : ζ ≤ 1) : flags G ≤ 3*nr V*D := by
  classical
  have hdn (v : V) : d G v ≤ nr V := by exact_mod_cast (card_le_univ (N G v))
  have hmax : flags G ≤ (nr V)^2 := calc
    flags G ≤ ∑ _ : V, nr V := sum_le_sum fun v _ => hdn v
    _ = _ := by simp [nr, sq]
  have hq : Q G L ≤ 3*(nr V)^2 := by
    have hbad := (capMono hc hz).bad_le
    linarith only [Q_le G L hc.self_mem,hbad,hmax]
  have hsq : (∑ v, (d G v)^2) ≤ 2*R* Q G L := by
    unfold Q
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    have hn' : d G v ≤ (2*R)*∑ x ∈ N G v, 1/a G L v x := by
      rw [mul_sum]
      calc
        d G v = ∑ _x ∈ N G v, (1:ℝ) := by simp [d]
        _ ≤ _ := by
          apply sum_le_sum; intro x hx
          have hadj := (G.mem_neighborFinset v x).1 hx
          have ha : 0 < a G L v x := Nat.cast_pos.mpr (card_pos.mpr
            ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset x v).2 hadj.symm, hc.self_mem v⟩⟩)
          rw [mul_one_div, le_div_iff₀ ha]
          linarith only [hc.sum_le v x hadj, (Nat.cast_nonneg _ : 0 ≤ a G L x v)]
    nlinarith only [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg _ : 0 ≤ d G v)]
  have hcs : (flags G)^2 ≤ nr V*(∑ v, (d G v)^2) := by
    simpa only [flags, nr, card_univ] using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=d G))
  have hb : (flags G)^2 ≤ (3*nr V*D)^2 := calc
    _ ≤ nr V *(2*R*(3*(nr V)^2)) := hcs.trans <| mul_le_mul_of_nonneg_left
      (hsq.trans <| mul_le_mul_of_nonneg_left hq (by linarith)) hn.le
    _ ≤ _ := by
      rw [mul_pow, hrel]
      nlinarith only [mul_nonneg (show 0 ≤ R by linarith) (pow_nonneg hn.le 3)]
  exact le_of_sq_le_sq hb (by positivity)

private theorem cleanMoments {ε : ℝ} (he : 0 < ε) : ∃ ζ : ℝ, 0 < ζ ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (L : V → Finset V) {R D : ℝ},
    0 < nr V → 1 ≤ R → 0 < D → D^2 = R*nr V → D ≤ ζ*nr V →
    (1-ζ)*nr V*D ≤ flags G → Caps G L R D ζ →
    (∑ v, |d G v - D|) ≤ ε*nr V*D ∧ capDev G L R ≤ ε*nr V*D ∧ (1-ε)*(nr V)^2 ≤ Q G L := by
  obtain ⟨ξ,hξ,hm⟩ := moments he
  let ζ := min (ξ/4) 1
  have hζ : 0 < ζ := lt_min (by positivity) zero_lt_one
  have hz1 : ζ ≤ 1 := min_le_right ..
  have hz4 : 4*ζ ≤ ξ := by linarith only [show ζ ≤ ξ/4 from min_le_left ..]
  refine ⟨ζ, hζ, ?_⟩
  intro V _ G L R D hn hr hd hrel hd' hf hc
  have hcr := crude hn hr hd hrel hc hz1
  apply hm G L hn hr hd hrel hc.self_mem hc.sum_le
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 1-ξ≤1-ζ) hn.le) hd.le) hf
  · linarith only [Q_le G L hc.self_mem, hc.bad_le, hcr,
      mul_le_mul_of_nonneg_left hd' (by linarith : 0 ≤ 3*nr V),
      mul_le_mul_of_nonneg_right hz4 (sq_nonneg (nr V))]

private lemma degreeAsSum (G : SimpleGraph V) (v : V) : d G v = ∑ w, (if G.Adj v w then 1 else 0 : ℝ) := by
  classical
  simp [d, N, neighborFinset_eq_filter]

private noncomputable def prune (G : SimpleGraph V) (b : ℝ) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ d G v ≤ b ∧ d G w ≤ b
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

private theorem prune_le (G : SimpleGraph V) (b : ℝ) : prune G b ≤ G := fun _ _ h => h.1

private theorem pruneDeg (G : SimpleGraph V) {b : ℝ} (hb : 0 ≤ b) (v : V) : d (prune G b) v ≤ b := by
  by_cases h : d G v ≤ b
  · exact le_trans (Nat.cast_le.mpr <| card_le_card (fun w hw => (G.mem_neighborFinset v w).2
        (prune_le G b (show (prune G b).Adj v w from ((prune G b).mem_neighborFinset v w).1 hw)))) h
  · rw [degreeAsSum]; simpa [prune,h] using hb

private theorem pruneCost (G : SimpleGraph V) (b : ℝ) :
    flags G ≤ flags (prune G b) + 2*∑ v, (if d G v ≤ b then 0 else d G v) := by
  classical
  let E := fun v w : V => if G.Adj v w then (1:ℝ) else 0
  let Z := fun v w : V => if d G v ≤ b then 0 else E v w
  have hG : (∑ v, ∑ w, E v w) = flags G := sum_congr rfl fun v _ => (degreeAsSum G v).symm
  have hZ : (∑ v, ∑ w, Z v w) = ∑ v, if d G v ≤ b then 0 else d G v := by
    apply sum_congr rfl; intro v _; by_cases h : d G v ≤ b <;> simp [Z,E,degreeAsSum (v:=v)]
  have hZ' : (∑ v, ∑ w, Z w v) = _ := (sum_comm ..).trans hZ
  let F := fun v w : V => if (prune G b).Adj v w then (1:ℝ) else 0
  have hF : (∑ v, ∑ w, F v w) = flags (prune G b) := sum_congr rfl fun v _ => (degreeAsSum ..).symm
  have hcomp : (∑ v, ∑ w, E v w) ≤ ∑ v, ∑ w, (F v w + Z v w + Z w v) := by
    apply sum_le_sum; intro v _; apply sum_le_sum; intro w _
    by_cases hv : d G v ≤ b <;> by_cases hw : d G w ≤ b <;> by_cases h : G.Adj v w <;>
      simp [F,E,Z,prune,hv,hw,h,G.adj_comm w v]
  simp only [sum_add_distrib,hZ,hZ',hF,hG] at hcomp
  linarith only [hcomp]

private theorem pruneCostL1 (G : SimpleGraph V) {D θ : ℝ} (hD : 0 < D) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    θ*(flags G - flags (prune G ((1+θ)*D))) ≤ 4*(∑ v, |d G v - D|) := by
  let b := (1+θ)*D
  have hrow : θ*∑ v, (if d G v ≤ b then 0 else d G v) ≤ 2*∑ v, |d G v - D| := by
    simp only [mul_sum]
    apply sum_le_sum; intro v _
    by_cases hv : d G v ≤ b
    · simp [hv,abs_nonneg]
    · simp only [hv,if_false]
      have hh : (1+θ)*D < d G v := lt_of_not_ge hv
      have hvg : 0 ≤ d G v - D := by nlinarith only [hh,mul_pos hθ hD]
      rw [abs_of_nonneg hvg]
      nlinarith only [hh, mul_le_mul_of_nonneg_right hθ1 hvg]
  nlinarith only [mul_le_mul_of_nonneg_left (pruneCost G b) hθ.le,hrow]

/-- After a degree cutoff chosen at a fixed relative tolerance, a near-extremal graph
still attains the chosen tolerance for both the maximum degree and the number of flags. -/
private theorem trim {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ ζ : ℝ, 0 < ζ ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (L : V → Finset V) {R D : ℝ},
    0 < nr V → 1 ≤ R → 0 < D → D^2 = R*nr V → D ≤ ζ*nr V → (1-ζ)*nr V*D ≤ flags G →
    Caps G L R D ζ → ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, d H v ≤ (1+θ)*D) ∧ (1-θ)*nr V*D ≤ flags H := by
  obtain ⟨ξ,hξ,hm⟩ := cleanMoments (show 0 < θ^2/8 by positivity)
  let ζ := min ξ (θ/2)
  have hz : 0 < ζ := lt_min hξ (by positivity)
  have hzξ : ζ ≤ ξ := min_le_left ..
  have hzθ : ζ ≤ θ/2 := min_le_right ..
  refine ⟨ζ, hz, ?_⟩
  intro V _ G L R D hn hr hd hrel hdn hf hc
  obtain ⟨hhigh,-,-⟩ := hm G L hn hr hd hrel (hdn.trans (by gcongr))
    ((show (1-ξ)*nr V*D ≤ (1-ζ)*nr V*D by gcongr).trans hf) (capMono hc hzξ)
  let b := (1+θ)*D
  refine ⟨prune G b,prune_le G b,pruneDeg G (b:=b) (by dsimp [b]; positivity),?_⟩
  have hhi := (pruneCostL1 G hd hθ hθ1).trans (mul_le_mul_of_nonneg_left hhigh (by norm_num))
  have hfl : (1-θ/2)*nr V*D ≤ flags G := (show (1-θ/2)*nr V*D ≤ (1-ζ)*nr V*D by gcongr).trans hf
  apply le_of_mul_le_mul_left (a:=θ) _ hθ
  dsimp only [b]
  nlinarith only [hhi,mul_le_mul_of_nonneg_left hfl hθ.le]

private theorem smallPairs_mono (G : SimpleGraph V) {a b : ℝ} (hab : a ≤ b) :
    smallPairs G a ≤ smallPairs G b := by
  apply Nat.cast_le.mpr; apply card_le_card
  intro p hp
  obtain ⟨hu,hh⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hu, lt_of_lt_of_le hh hab⟩

private theorem capped_partition {ε : ℝ} (he : 0 < ε) : ∃ ζ : ℝ, 0 < ζ ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (L : V → Finset V) {R D : ℝ},
    0 < nr V → 1 ≤ R → 0 < D → D^2 = R*nr V → D ≤ ζ*nr V → (1-ζ)*nr V*D ≤ flags G →
    Caps G L R D ζ → (∀ v, d G v ≤ (1+ζ)*D) → ∃ B : Finset (Finset V), Blocks G B R D ε := by
  let b := min (ε/4) (1/2)
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  have hbε : 4*b ≤ ε := by linarith only [show b ≤ ε/4 from min_le_left ..]
  have hbe : b ≤ ε := by linarith
  obtain ⟨β,hβ,hBalls⟩ := balls hb
  let t := min β b
  have ht : 0 < t := lt_min hβ hb
  have htβ : t ≤ β := min_le_left ..
  have hte : t ≤ ε := (min_le_right ..).trans hbe
  obtain ⟨ω,hω,hW⟩ := wedges ht
  let m := min β ω
  have hm : 0 < m := lt_min hβ hω
  have hmβ : m ≤ β := min_le_left ..
  have hmω : m ≤ ω := min_le_right ..
  obtain ⟨κ,hκ,hM⟩ := cleanMoments hm
  let ζ := min 1 (min b (min β (min κ ω)))
  have hz : 0 < ζ := lt_min zero_lt_one <| lt_min hb <| lt_min hβ <| lt_min hκ hω
  have hz1 : ζ ≤ 1 := min_le_left ..
  have hzb : ζ ≤ b := (min_le_right ..).trans (min_le_left ..)
  have hzf : ζ ≤ min β (min κ ω) := (min_le_right ..).trans (min_le_right ..)
  have hzβ : ζ ≤ β := hzf.trans (min_le_left ..)
  have hzκ : ζ ≤ κ := hzf.trans ((min_le_right ..).trans (min_le_left ..))
  have hzω : ζ ≤ ω := hzf.trans ((min_le_right ..).trans (min_le_right ..))
  have hze := hzb.trans hbe
  refine ⟨ζ, hz, ?_⟩
  intro V _ G L R D hn hr hd hrel hd' hf hc hdmax
  have hr' : 0 ≤ R := (by linarith)
  have lowers {j : ℝ} (h : ζ ≤ j) : (1-j)*nr V*D ≤ flags G :=
    (show (1-j)*nr V*D ≤ (1-ζ)*nr V*D by gcongr).trans hf
  have slices {j : ℝ} (h : ζ ≤ j) : D ≤ j*nr V := hd'.trans <| mul_le_mul_of_nonneg_right h hn.le
  have upper {j : ℝ} (h : ζ ≤ j) (v : V) : d G v ≤ (1+j)*D := (hdmax v).trans (by gcongr)
  obtain ⟨hds,hdev,hq⟩ := hM G L hn hr hd hrel (slices hzκ) (lowers hzκ) (capMono hc hzκ)
  obtain ⟨hloss,hpair⟩ := hW G L hn hr hd hrel (slices hzω) (capMono hc hzω)
    (fun v => (upper hz1 v).trans (by linarith)) (lowers hzω)
    ((show (1-ω)*(nr V)^2 ≤ (1-m)*(nr V)^2 by gcongr).trans hq) (hdev.trans (by gcongr))
  have hloss' : loss G L ≤ β*nr V*R*D^2 := hloss.trans <| calc
    t*R^2*(nr V)^2 ≤ β*R^2*(nr V)^2 := by gcongr
    _ = β*nr V*R*D^2 := by rw [hrel]; ring
  obtain ⟨T,s,hs,hs',hcard,htyp⟩ := hBalls G L hn hr hd hc.heavy (upper hzβ)
    (hds.trans (by gcongr)) (hdev.trans (by gcongr)) hloss'
  obtain ⟨B,hdis,hcov,hblocks⟩ := pack G T hb (min_le_right ..) hr hd hs hs' hcard htyp
  refine ⟨B,hdis,(show (1-ε)*nr V ≤ (1-b)*nr V by gcongr).trans hcov,?_,?_,?_,?_,upper hze,lowers hze,?_⟩
  · intro U hU
    exact (show (1-ε)*R ≤ (1-b)*R by gcongr).trans (hblocks U hU).1
  · intro U hU
    exact (hblocks U hU).2.1.trans (by gcongr)
  · intro U hU v hv w hw
    exact ((hblocks U hU).2.2.2 v hv w hw).trans (by gcongr)
  · intro U hU v hv
    exact (show (1-ε)*D ≤ (1-4*b)*D by gcongr).trans ((hblocks U hU).2.2.1 v hv)
  · exact ((smallPairs_mono G (show (1-ε)*R ≤ (1-t)*R by gcongr)).trans hpair).trans (by gcongr)

/-- Near equality under hereditary clean-cap bounds yields nearly equal blocks whose
members have almost identical neighborhoods in the trimmed graph. -/
theorem relative_stability {ε : ℝ} (he : 0 < ε) : ∃ ζ : ℝ, 0 < ζ ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) {R D : ℝ},
    0 < nr V → 1 ≤ R → 0 < D → D^2 = R * nr V → D ≤ ζ * nr V →
    (1-ζ)*nr V*D ≤ flags G → (∀ G' : SimpleGraph V, G' ≤ G → ∃ L : V → Finset V, Caps G' L R D ζ) →
    ∃ (H : SimpleGraph V) (B : Finset (Finset V)), H ≤ G ∧ Blocks H B R D ε := by
  obtain ⟨η,hη,hP⟩ := capped_partition he
  let θ := min η 1
  have hθ : 0 < θ := lt_min hη zero_lt_one
  have hθη : θ ≤ η := min_le_left ..
  obtain ⟨ξ,hξ,hT⟩ := trim hθ (min_le_right ..)
  let ζ := min ξ θ
  have hz : 0 < ζ := lt_min hξ hθ
  have hzξ : ζ ≤ ξ := min_le_left ..
  have hzη : ζ ≤ η := (min_le_right ..).trans hθη
  refine ⟨ζ,hz,?_⟩
  intro V _ G R D hn hr hd hrel hdn hf hc
  obtain ⟨L,hL⟩ := hc G le_rfl
  obtain ⟨H,hHG,hhi,hlo⟩ := hT G L hn hr hd hrel (hdn.trans (by gcongr))
    ((show (1-ξ)*nr V*D ≤ (1-ζ)*nr V*D by gcongr).trans hf) (capMono hL hzξ)
  obtain ⟨L', hL'⟩ := hc H hHG
  obtain ⟨B,hB⟩ := hP H L' hn hr hd hrel (hdn.trans (by gcongr))
    ((show (1-η)*nr V*D ≤ (1-θ)*nr V*D by gcongr).trans hlo) (capMono hL' hzη) (fun v => (hhi v).trans (by gcongr))
  exact ⟨H,B,hHG,hB⟩

end Erdos713.Stab
