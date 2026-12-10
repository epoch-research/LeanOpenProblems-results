import Submission.ProfileGerm14
import Submission.SceneData14
/-! A growing family of faithful real pictures constructs the compact obstruction data. -/

namespace Erdos101.SceneFamily14
open Classical Matrix Filter Finset
noncomputable section

variable {K : ℕ} (G : Family K)

def Family.frame (i:ℕ) : SceneData14.Frame :=
  let B := G.scene i
  { E := B.E, A := B.A, R := B.R, pin := B.pin, row := B.row, static := B.static,
    point := fun t => G.point t i, host := B.host, cap := B.cap, memA := B.old_in,
    memR := fun t => B.new_in (G.copyIndex t i), inject := fun t => B.pts_inj (G.copyIndex t i),
    distinct := B.row_inj, pair := B.pair, tagpair := B.static_pair,
    collin := fun t => B.line (G.copyIndex t i), pkt := B.packet,
    real_packet := fun t => B.real_packet (G.copyIndex t i) }

lemma Panel.mass_all {n m} (B:Panel K n m) : (Fintype.card B.Sites)^2 ≤ 72*K*Fintype.card B.E :=
  calc
    _ ≤ (2*n)^2 := Nat.pow_le_pow_left B.site_bound 2
    _ = 4*(n^2) := by ring
    _ ≤ 4*(2*(9*K)*Fintype.card B.E) := Nat.mul_le_mul_left _ B.hot
    _ = _ := by ring

private theorem det₃_vol {F:Type*} [CommRing F] (u v w:Fin 3→F) : SceneData14.det₃ u v w = vol u v w := by
  simp [SceneData14.det₃,Matrix.det_fin_three,vol]; ring

def Family.toSceneData (hK:0<K) : SceneData14.Family := by
  let U := hyperfilter ℕ
  have hl : (U:Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  refine {
    σ := Vars K, scene := G.frame, K := 72*K, pos := by positivity,
    hot := fun i => (G.scene i).mass_all, large := G.site_growth hl, s := G.Seed,
    p := fun i => (G.scene i).chart.poly, deg := (G.motion_inputs hl).1, test := (G.motion_inputs hl).2,
    generic_det := ?_, generic_sep := ?_, copy_scale := G.germ_scale U hl }
  · intro e a b
    rw [det₃_vol]
    convert G.raw_volume U U hl e a b using 2
    funext j; fin_cases j <;> rfl
    all_goals rfl
  · intro e a b h
    obtain ⟨d,f,hn⟩ := G.raw_separate U U hl e h
    exact ⟨d,f,fun eq => hn (sub_eq_zero.mpr eq)⟩

/-- The downstream contradiction need only use the stand-alone scene face. -/
theorem no_raw_of_no_data (h : SceneData14.Family → False) (K:ℕ) (hK:0<K) :
    ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m → Raw K n m → False :=
  no_raw (fun _ hk g => h (g.toSceneData hk)) K hK
end
end Erdos101.SceneFamily14
#print axioms Erdos101.SceneFamily14.Family.toSceneData
#print axioms Erdos101.SceneFamily14.no_raw_of_no_data
