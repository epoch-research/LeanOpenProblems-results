import Submission.ShadowMarkedHits
import Submission.ShadowMarkedPerturb

/-! At fixed cutoffs the blue deletion distance is uniform. Linear removal
gives order `k^14` copies; conflicting fixed packets cost only order `k^13`. -/
namespace Shadow713.Marked
open Finset Function SimpleGraph LinearRemoval
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000 in
/-- Removal threshold for the selected board; all its parameters precede
the vertex types, graph, marked relation, and pole. -/
theorem removal_threshold (b T : ℕ) (hb : Test b) (hb' : 0 < b) (D S w : ℝ) (hD : 0 < D) (hS : 0 < S) (hw : 0 < w) :
    ∃ K : ℝ, ∀ (k : ℝ), K ≤ k → ∀ (d s : ℕ), (d:ℝ) ≤ D*k → (s:ℝ) ≤ S*k →
    ∀ (V X : Type) [Fintype V] [Fintype X] {G : SimpleGraph V} {R : Finset (V × V)} (A : Board G R X),
    (∀ v, deg G v ≤ d) → (∀ z, (A.S z).card ≤ s) → (Fintype.card X : ℝ) ≤ (D*k)^2 →
    w*k^6 + (b:ℝ)^2*s*∑ z, ((A.bad T z).card : ℝ) ≤ ∑ z, ((A.S z).card : ℝ)^3 →
    ∃ g : ClosedLift G, (g.role 6,g.role 13) ∈ R := by
  let C := 27*(b:ℝ)^3*(Board.limit T)
  have hH : 0 < Board.limit T := by unfold Board.limit; omega
  have hC : 0 < C := by unfold C; positivity
  let δ := w/(C*D^6)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨γ,hγ,N,hrem⟩ := fano_many.{0} δ hδ
  let q := w/(S^2*D^2)
  have hq : 0 < q := by dsimp [q]; positivity
  let E := 49*((D^2)^6*D + (D^2)^3*(4*(D+1)*(S^2*(D^2)^2)))
  let K := max 1 (max ((N:ℝ)/q) (E/(γ*q^7)+1))
  refine ⟨K,?_⟩; intro k hk d s hd' hs' V X _ _ G R A hd hs hX hsurplus
  have hk1 : 1 ≤ k := (le_max_left ..).trans hk
  have hk' : 0 < k := zero_lt_one.trans_le hk1
  let n : ℝ := Fintype.card X
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hcap := A.mass_upper hd hs
  have hcost : 0 ≤ (b:ℝ)^2*s*∑ z, ((A.bad T z).card : ℝ) := mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hnlo : q*k^2 ≤ n := by
    have hmass : w*k^6 ≤ (S*k)^2*(n*(D*k)^2) := by
      refine (le_add_of_nonneg_right hcost).trans (hsurplus.trans (hcap.trans ?_))
      gcongr
    have he : q*(S^2*D^2) = w := div_mul_cancel₀ _ (by positivity)
    apply le_of_mul_le_mul_left (a := S^2*D^2*k^4) _ (by positivity)
    calc S^2*D^2*k^4*(q*k^2) = (q*(S^2*D^2))*k^6 := by ring
         _ = w*k^6 := by rw [he]
         _ ≤ _ := hmass
         _ = _ := by ring
  have hN : N ≤ Fintype.card X := by
    have h1 : (N:ℝ)/q ≤ k := (le_max_left ..).trans ((le_max_right ..).trans hk)
    have h2 : (N:ℝ) ≤ n := ((div_le_iff₀ hq).mp h1).trans ((by rw [mul_comm]; gcongr; nlinarith only [sq_nonneg (k-1),hk1] : k*q ≤ q*k^2).trans hnlo)
    dsimp only [n] at h2; exact_mod_cast h2
  by_contra hno
  have hfar : BlueFar rows (A.blue T) δ := by
    intro M hM hhit
    have hc := A.hit_budget hb hs M hM hhit hno
    have hh : w*k^6 ≤ C*M.card := by linarith only [hsurplus,hc]
    have he : δ*(C*D^6) = w := div_mul_cancel₀ _ (by positivity)
    apply le_of_mul_le_mul_left (a := C) _ hC
    calc C * (δ*(Fintype.card X : ℝ)^3) ≤ C*(δ*((D*k)^2)^3) := by gcongr
         _ = (δ*(C*D^6))*k^6 := by ring
         _ = w*k^6 := by rw [he]
         _ ≤ _ := hh
  have hm := hrem X hN (A.blue T) hfar
  have hu : ((blueCopies rows (A.blue T)).card : ℝ) ≤ 49*(n^6*d + n^3*(4*((d:ℝ)+1)*((s:ℝ)^2*n^2))) := by
    dsimp only [n]; exact_mod_cast A.blue_upper hd hs hno
  have hd1 : (d:ℝ)+1 ≤ (D+1)*k := by linarith only [hd',hk1]
  have hsmall : ((blueCopies rows (A.blue T)).card : ℝ) ≤ E*k^13 := by
    refine hu.trans ?_
    calc _ ≤ 49*(((D*k)^2)^6*(D*k) + ((D*k)^2)^3*(4*((D+1)*k)*((S*k)^2*((D*k)^2)^2))) := by gcongr
         _ = _ := by dsimp [E]; ring
  have hlarge : γ*q^7*k^14 ≤ (blueCopies rows (A.blue T)).card := by
    calc _ = γ*(q*k^2)^7 := by ring
         _ ≤ γ*n^7 := by gcongr
         _ ≤ _ := hm
  have hx : E/(γ*q^7)+1 ≤ k := (le_max_right ..).trans ((le_max_right ..).trans hk)
  have hx' : E < (γ*q^7)*k := by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp (by linarith only [hx])
  have hcontr := mul_lt_mul_of_pos_right hx' (pow_pos hk' 13)
  linarith only [hsmall,hlarge,hcontr]

end
end Shadow713.Marked
