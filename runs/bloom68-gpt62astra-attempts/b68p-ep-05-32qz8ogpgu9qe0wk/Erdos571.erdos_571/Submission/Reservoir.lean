import Submission.PathBase
import Submission.ReservoirSelect
import Submission.ReservoirCore

/-! The reservoir lemma for an abundant family with light proper segments and rich ends. -/
namespace Ex571
open SimpleGraph Finset ResCount
open scoped Classical
noncomputable section

theorem reservoir_lemma : ReservoirLemma := by
  intro j K Z B h m S hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hn : 1 ≤ n := by omega
  let k := K+1
  obtain ⟨L, D, hD, select⟩ := select_pairs n k (2*Z*B) h
  let C := S*(B+2)*k^(n+1)+1
  let M := m + C*L
  refine ⟨M, D, ?_⟩
  intro V _ G c d hproper hd hdegree A hpaths hseg hrich hab
  have hApos : 0 < A.card := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hab
  obtain ⟨p₀, hp₀⟩ := card_pos.mp hApos
  have hlen := (hpaths p₀ hp₀).1
  let : Inhabited V := ⟨p₀.head (List.ne_nil_of_length_pos (by omega))⟩
  let Δ := k*d
  have hΔ : 0 < Δ := Nat.mul_pos (Nat.succ_pos _) (hD.trans_le hd)
  have hdeg (v : V) : G.degree v ≤ Δ := (hdegree v).trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
  have hseg' : SegBound A (n+1) n B := by simpa using hseg
  obtain ⟨w, b, E, hE, hYbound, hends⟩ := through_second hn hdeg c hpaths hseg' hrich hab
  let U := G.neighborFinset w
  have hU : U.card ≤ Δ := hdeg w
  have hstart (e : V × V) (he : e ∈ E) : e.1 ∈ U := (G.mem_neighborFinset ..).mpr (hends e he).1
  obtain ⟨X, hXU, T, hTE, hX, hTsize, hcommon⟩ := select U E d hd hU hstart hYbound hE
  let F := A.filter fun p => ends p ∈ T
  have hFA : F ⊆ A := filter_subset ..
  have hFT (p : List V) (h : p ∈ F) : ends p ∈ T := (mem_filter.mp h).2
  have hysub : F.image lastV ⊆ E.image Prod.snd := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem Prod.snd (hTE (hFT p hp))
  have hmF : M*T.card ≤ F.card := rich_mass A T (fun e he => (hends e (hTE he)).2.2)
  have hmass : S*(B+2)*Δ^(n+1) < F.card := calc
    _ = (S*(B+2)*k^(n+1))*d^(n+1) := by dsimp [Δ]; rw [mul_pow]; ac_rfl
    _ ≤ C*d^(n+1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ < C*(L*T.card) := Nat.mul_lt_mul_of_pos_left hTsize (Nat.succ_pos _)
    _ ≤ M*T.card := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
    _ ≤ F.card := hmF
  obtain ⟨Y, hY, Z', hYn, hZn, hdis, hrow, hcol⟩ := last_edge_core hΔ hn c hproper hdeg hpaths
    hseg' hFA hU (fun p hp => hstart _ (hTE (hFT p hp))) ((card_le_card hysub).trans hYbound)
    (fun p hp => (hends _ (hTE (hFT p hp))).2.1) hmass
  refine ⟨w, X, Y, Z', hX, fun x hx => (G.mem_neighborFinset w x).mp (hXU hx),
    hYn, hZn, hdis, hrow, hcol, ?_⟩
  intro x hx y hy
  obtain ⟨p, hpF, rfl⟩ := mem_image.mp (hY hy)
  exact (Nat.le_add_right m _).trans (hends _ (hcommon (ends p) (hFT p hpF) x hx)).2.2

end
end Ex571
