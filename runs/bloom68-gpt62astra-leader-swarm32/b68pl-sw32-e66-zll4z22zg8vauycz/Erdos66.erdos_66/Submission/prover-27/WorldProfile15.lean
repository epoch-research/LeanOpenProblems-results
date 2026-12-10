import Submission.RollWorld9
import Submission.PacketBridge1
import Submission.RollSigCount23
import Submission.RollSlices11
import Submission.RollEntropy3

/-! # Entropy of the exact four near good-pair matrices on the realized world

Equal outer slots and common-field packet reports determine each whole graph.
The reverse ordered slice uses the separately verified right-endpoint collision
criterion, not symmetry of the good-pair set. -/
namespace Erdos66.Roll.World9
open Filter Finset NearEntropy3
open scoped Classical
variable {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin)

/-- Structural (not asymptotic) bound for either order of the two endpoint
charts. It applies to any menu of targets, including finite horizons. -/
theorem ordered_card15 (t s : ℕ) (hst : t ≤ s) (hsn : s ≤ t+1) (B : ℕ)
    (T : Finset ℕ) (hT : ∀ n ∈ T, n ≤ B) :
    let cap := w.M.L s * (B / w.M.U t + 1) * packetCard w.M (w.M.shared23 t s) (w.M.k s)
    (T.image fun n ↦ w.M.edges t s (w.M.goodPairs n t s)).card ≤ cap ∧
    (T.image fun n ↦ w.M.edges s t (w.M.goodPairs n s t)).card ≤ cap := by
  have hl := w.rates.mono hst
  have hmid : w.M.left s ≤ t := by
    rw [w.layout.left_eq]; change s-w.G.width s ≤ t
    have h : 2 ≤ w.G.width s := w.G.W.two_le (w.G.round s)
    omega
  have hD := w.M.shared_eq_inter23 hst hl
  let q := w.M.k s
  have R : ∀ c ∈ w.M.shared23 t s, Packet.Ready w.M c t s q := by
    intro c hc
    obtain ⟨hct,hcs⟩ := mem_inter.mp (hD ▸ hc)
    exact Packet.ready_of_localFact (w.fact c) (w.layout.label_le_cap (Nat.le_succ _) hct)
      (w.layout.label_le_cap (Nat.le_succ _) hcs)
  simpa only [Model.goodPairs, Model.goodGraph23, Packet.card_wallSig, packetCard] using
    w.M.goodGraph23_cards hst hl hmid (w.M.k_pos s) (w.layout.label_dvd_label hst) dvd_rfl
      (w.layout.label_dvd_L (by omega)) T hT
      (fun n ↦ Packet.wallSig w.M t s q n (w.M.shared23 t s))
      (fun _ _ _ _ hn hw ↦ Packet.packetEq23_of_wallSig R hn hw)

/-- Cardinality of the set of all possible full edge matrices of one directed
near slice at a fixed target epoch. -/
noncomputable def graphCount15 (M : Model) (v t s : ℕ) : ℕ :=
  ((Ico (M.N v) (M.N (v+1))).image fun n ↦ M.edges t s (M.goodPairs n t s)).card

/-- Numerical bound on every true directed stage slice in a world obeying
the descriptor-size test. -/
theorem graph_entropy15 (hSat : w.sat (Budget30.stageGood C)) :
    ∀ᶠ v : ℕ in atTop, ∀ t s, t ∈ Icc (v-1) v → s ∈ Icc (v-1) v →
      (graphCount15 w.M v t s : ℝ) ≤ Real.exp (16 * Real.log (w.M.L v)) := by
  have hP := Model.meets_self hSat (Schedule20.ell w.M) (Eventually.of_forall fun v ↦
    Real.log_le_log (Nat.cast_pos.mpr (w.M.U_pos _))
      (Nat.cast_le.mpr <| (w.M.U_mono (show v-6*w.G.width v-10 ≤ v by omega)).trans (w.M.U_le_N _)))
  filter_upwards [hP, card_packet_of_stage w.rates w.layout.eq_width] with v hstage hnum
  have both (t s : ℕ) (hst : t ≤ s) (ht : v-1 ≤ t) (hs : s ≤ v) :
      (graphCount15 w.M v t s : ℝ) ≤ Real.exp (16 * Real.log (w.M.L v)) ∧
      (graphCount15 w.M v s t : ℝ) ≤ Real.exp (16 * Real.log (w.M.L v)) := by
    let D := w.M.shared23 t s
    let j := w.G.round v
    let q := w.M.k s
    let b := w.M.N (v+1)
    have hst' : s ≤ t+1 := by omega
    have DH : D = w.M.wall t ∩ w.M.wall s := w.M.shared_eq_inter23 hst (w.rates.mono hst)
    have hD : D ⊆ range v := fun c hc ↦ mem_range.mpr ((mem_Ico.mp (show c ∈ Ico (w.M.left s) t from hc)).2.trans_le (hst.trans hs))
    have hC : D.card ≤ w.G.width v+2 := by
      dsimp only [D,Model.shared23]; rw [Nat.card_Ico,w.layout.left_eq]
      change t - (s - w.G.width s) ≤ w.G.width v+2
      have := w.G.width_mono hs; omega
    have hq : q ≤ Budget30.Kmax j := by
      change w.M.k s ≤ 2^(w.G.round v+1)
      rw [w.k_eq]; exact Nat.pow_le_pow_right (by omega) (by have := w.G.round_mono hs; omega)
    have hf (c : ℕ) (hc : c ∈ D) : w.M.palette c ^ Budget30.Hmin j ≤ w.M.p c ^ C ∧
        w.M.b c ≤ Budget30.Bmax j := by
      have hcs := (mem_inter.mp (DH ▸ hc)).2
      have hcj := w.active_round hcs
      have hs' : v ≤ s+1 := by omega
      have hav := (w.G.round_mono hs').trans (w.G.round_succ s)
      have he : j-2 ≤ w.G.round c := by dsimp [j]; omega
      have hd : j-2 + (j-2)/2 + 2 ≤ w.G.round c + w.G.round c/2+2 := by
        have := Nat.div_le_div_right (c:=2) he; omega
      have hh : Budget30.Hmin j ≤ w.G.hueDepth c := Nat.pow_le_pow_right (by decide : 0<2) hd
      have hh' := Nat.pow_le_pow_right (w.M.palette_pos c) hh
      refine ⟨hh'.trans (w.fact c).palette_le,?_⟩
      rw [w.layout.b_eq]; exact Nat.pow_le_pow_right (by decide) (by
        have := w.G.round_mono (mem_range.mp (hD hc)).le; change w.G.round c+1 ≤ w.G.round v+2; omega)
    have HC := w.ordered_card15 t s hst hst' b (Ico (w.M.N v) b) (fun n hn ↦ (mem_Ico.mp hn).2.le)
    have hb (size : ℕ) (hc : size ≤ w.M.L s * (b/w.M.U t+1) * packetCard w.M D q) :
        (size:ℝ) ≤ Real.exp (16 * Real.log (w.M.L v)) := by
      apply hnum t s b size q j C D (by simp [min_eq_left hst,ht]) (by simp [max_eq_right hst,hs]) le_rfl hstage hD hC hq
          (fun c hc ↦ (hf c hc).1) (fun c hc ↦ (hf c hc).2)
      simpa only [min_eq_left hst,max_eq_right hst] using hc
    exact ⟨hb _ HC.1,hb _ HC.2⟩
  intro t s ht hs
  rcases le_total t s with h | h
  · exact (both t s h (mem_Icc.mp ht).1 (mem_Icc.mp hs).2).1
  · exact (both s t h (mem_Icc.mp hs).1 (mem_Icc.mp ht).2).2

/-- Actual near-profile entropy law, at the same exponent and with the same
four ordered epoch choices as `Model.stageSolve5`. -/
def EntropyLaw15 (M : Model) : Prop :=
  ∀ᶠ v : ℕ in atTop, ∀ uv : Bool × Bool,
    (graphCount15 M v (adj (v-1) uv.1) (adj (v-1) uv.2):ℝ) ≤ Real.exp (16 * Real.log (M.L v))

theorem entropy15 (hSat : w.sat (Budget30.stageGood C)) : EntropyLaw15 w.M := by
  filter_upwards [w.graph_entropy15 hSat,eventually_ge_atTop 1] with v hv hv' uv
  have hm (z : Bool) : adj (v-1) z ∈ Icc (v-1) v := by
    cases z <;> simp [adj,mem_Icc] <;> omega
  exact hv _ _ (hm _) (hm _)

/-- This can be conjoined with the other local stage tests without changing
the already fixed world in any of the four slices. -/
theorem enforceable_entropy15 :
    Enforceable World9.sat (fun w : World9 C pmin ↦ EntropyLaw15 w.M) :=
  ⟨Budget30.stageGood C,Eventually.of_forall (Budget30.eventually_stageGood C),fun w h ↦ w.entropy15 h⟩

end Erdos66.Roll.World9
