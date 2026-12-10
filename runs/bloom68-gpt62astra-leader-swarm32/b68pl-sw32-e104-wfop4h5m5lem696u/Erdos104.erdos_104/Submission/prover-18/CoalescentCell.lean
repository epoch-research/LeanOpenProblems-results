import Submission.CenterTrim
import Submission.MeshGuard
import Submission.CircleCut

/-! Positive quadratic mass produces bounded-size configurations at arbitrarily small scales. -/
namespace Erdos104.CircleSweep
open Finset
noncomputable section

/-- A sequence of arbitrarily large configurations with homogeneous quadratic mass. -/
def Quadratic (δ : ℝ) := ∀ n : ℕ, ∃ P Q : Finset Pt,
  n≤P.card ∧ δ*(P.card:ℝ)^2≤Q.card ∧ ∀ q∈Q,3≤(points P q).card

lemma points_eq (P : Finset Pt) (q : Pt) : points P q = Trimming.sites P q := by
  ext p; simp only [points,mem_filter,Trimming.mem_sites]; rfl

/-- The extracted density constants and complexity bound do not depend on the target diameter. -/
theorem bounded_cells_of_quadratic {δ : ℝ} (hδ : 0<δ) (hdense : Quadratic δ) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∃ K₀ : ℕ, ∀ K≥K₀, ∀ η : ℝ, 0<η →
      ∃ P Q : Finset Pt, (P.card:ℝ)≤a*K ∧ b*(K:ℝ)^2 ≤ Q.card ∧
        (∀ v∈Q,3≤(points P v).card) ∧
        ∀ v∈Q,∀ w∈Q, |v.1-w.1|+|v.2-w.2| ≤ η := by
  classical
  let z := δ^2/324
  have hz : 0<z := by dsimp [z]; positivity
  refine ⟨1+|cutA z|,cutB z,by positivity,by dsimp [cutB]; positivity,4*Trimming.cutoff δ + 1,?_⟩
  intro K hk η hη
  let M := MeshGuard.guardBound η 1
  obtain ⟨n,hn⟩:=exists_nat_ge (((K*(M+1):ℕ):ℝ)*18/δ)
  obtain ⟨P,Q,hP,hQ,hR⟩:=hdense (n+1)
  have hp : P.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) hP)
  obtain ⟨S,T,hS,hPS,hT,_,hbox,hdeg⟩ := Trimming.bounded_configuration hδ hp hQ (fun q hq=>points_eq P q ▸ hR q hq)
  have hmass : z*(S.card:ℝ)^2 ≤ T.card := by
    apply le_trans _ hT; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hPS) _) hz.le
  have hTpos : 0 < (T.card:ℝ) := lt_of_lt_of_le (by have : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hp); positivity : 0 < δ^2/324*(P.card:ℝ)^2) hT
  have hKM : K*(M+1) ≤ S.card := by
    have hb : (((K*(M+1):ℕ):ℝ)*18)≤(P.card:ℝ)*δ := (div_le_iff₀ hδ).mp (hn.trans (by exact_mod_cast (Nat.le_succ n).trans hP))
    exact_mod_cast (show (((K*(M+1):ℕ):ℝ))≤S.card by linarith only [hb,hS])
  obtain ⟨G,hG,mesh⟩ := MeshGuard.exists_mesh_guards_with_bound η 1 hη T hbox
  have hdg (v) (hv : v∈T) : 3≤(points S v).card ∧ (points S v).card ≤ Trimming.cutoff δ := by rw [points_eq]; exact hdeg v hv
  have bracket (v) (hv : v∈T) := mesh.between v hv 0 (.inl rfl)
  obtain ⟨A,B,hA,hB,hAc,hBc,hkeep,hsides⟩ := circle_cell S G T hz (by omega : 1≤K) (by omega : 4*Trimming.cutoff δ ≤K)
    (le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hG)) hKM) hmass (card_pos.mp (Nat.cast_pos.mp hTpos)) hdg
    (fun j hj=>by rcases mesh.slopes j hj with he|he <;> rw [he] <;> norm_num)
    mesh.avoids
    (fun v hv=>by obtain ⟨a,b,ha,hb,hav,_⟩:=bracket v hv; exact ⟨(0,a),ha,hav⟩)
    (fun v hv=>by obtain ⟨a,b,ha,hb,_,hbv⟩:=bracket v hv; exact ⟨(0,b),hb,hbv⟩)
  refine ⟨A,B,hAc.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (cutA z)]) (Nat.cast_nonneg _)),hBc.le,?_,?_⟩
  · intro v hv
    apply (hdg v (hB hv)).1.trans <| card_le_card _
    intro i hi
    exact mem_filter.mpr ⟨hkeep v hv hi,(mem_filter.mp hi).2⟩
  · intro v hv w hw; exact mesh.diameter v (hB hv) w (hB hw) (hsides v hv w hw)

end
end Erdos104.CircleSweep
#print axioms Erdos104.CircleSweep.bounded_cells_of_quadratic
