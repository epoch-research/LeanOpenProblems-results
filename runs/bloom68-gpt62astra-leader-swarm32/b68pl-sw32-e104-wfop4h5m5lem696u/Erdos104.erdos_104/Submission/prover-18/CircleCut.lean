import Submission.GuardedSample
import Submission.CuttingGeometry

/-! Bounded conflict and guard localization of positive quadratic marked mass. -/
namespace Erdos104.CircleSweep
open Finset
noncomputable section

abbrev embed (P : Finset Pt) : P ↪ Pt := ⟨Subtype.val,Subtype.val_injective⟩

def points (P : Finset Pt) (q : Pt) : Finset Pt := P.filter fun p=>circum p q

lemma hits_map (P : Finset Pt) (q : Pt) : (hits (Subtype.val : P→Pt) q).map (embed P) = points P q := by
  ext p; constructor
  · intro h
    obtain ⟨v,hv,rfl⟩:=mem_map.mp h
    exact mem_filter.mpr ⟨v.prop,(mem_filter.mp hv).2⟩
  · intro h; obtain ⟨hp,hh⟩:=mem_filter.mp h
    exact mem_map.mpr ⟨⟨p,hp⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩

lemma hits_card (P : Finset Pt) (q : Pt) : (hits (Subtype.val : P→Pt) q).card=(points P q).card := by rw [←hits_map,card_map]

def cutA (δ : ℝ) := Cutting.cutoff ((δ/9) / (80*261*2^4))
def cutB (δ : ℝ) := (δ/9) / (80*261)

/-- A cutting cell with `Oδ(K)` sites, `Ωδ(K²)` marks, and one guard-side signature.
The lower bound on `P.card` absorbs the fixed guard mesh costs for both sample rates. -/
theorem circle_cell (P G C : Finset Pt) {δ : ℝ} {h K : ℕ} (hδ : 0<δ) (hK : 1≤K) (hdeg : 4*h ≤ K)
    (hsize : K*(G.card+1) ≤ P.card)
    (hMass : δ*(P.card:ℝ)^2 ≤ C.card) (hne : C.Nonempty)
    (hrich : ∀ q ∈ C, 3 ≤ (points P q).card ∧ (points P q).card ≤ h)
    (hsl : ∀ j ∈ G, |j.1| ≤ 2) (havoid : ∀ j ∈ G, ∀ v ∈ C, ¬onLine j v)
    (hdn : ∀ v ∈ C, ∃ j ∈ G, affine j v.1 < v.2) (hup : ∀ v ∈ C, ∃ j ∈ G, v.2 < affine j v.1) :
    ∃ S T : Finset Pt, S ⊆ P ∧ T ⊆ C ∧ (S.card:ℝ) ≤ cutA δ * K ∧ cutB δ * (K:ℝ)^2 < T.card ∧
      (∀ v∈T, points P v ⊆ S) ∧ ∀ v∈T, ∀ w∈T, ∀ l∈G, affine l v.1 < v.2 ↔ affine l w.1 < w.2 := by
  classical
  obtain ⟨data⟩ := circle_cutting_data P G C hne (fun v=>by rw [hits_card]; exact (by decide : 2≤3).trans (hrich _ v.2).1) hsl havoid hdn hup
  let A := Object P G
  let p := (K:ℝ)⁻¹
  have h2 : Fintype.card A = 2*P.card + G.card := by simp [A,Object,mul_comm]
  have hKr : (1:ℝ)≤K := by exact_mod_cast hK
  have hsp : K≤P.card := (Nat.le_mul_of_pos_right K (Nat.succ_pos _)).trans hsize
  have hsr : K*G.card ≤ P.card := (Nat.mul_le_mul_left K (Nat.le_succ _)).trans hsize
  have hG : G.card≤P.card := (Nat.le_mul_of_pos_left _ hK).trans hsr
  have hn : (Fintype.card A:ℝ) ≤ 3*(P.card:ℝ) := by rw [h2]; exact_mod_cast (show 2*P.card + G.card ≤ 3*P.card by omega)
  have hKn : (K:ℝ) ≤ Fintype.card A := by rw [h2]; exact_mod_cast (show K≤2*P.card+G.card by omega)
  have hKG : (G.card:ℝ)*(K:ℝ) ≤ Fintype.card A := by rw [h2,mul_comm]; exact_mod_cast (show K*G.card ≤ 2*P.card + G.card by omega)
  have hD : δ/9 * (Fintype.card A:ℝ)^2 ≤ Fintype.card (↥C) := by
    have hsq := pow_le_pow_left₀ (by positivity) hn 2
    rw [Fintype.card_coe]; nlinarith [mul_le_mul_of_nonneg_left hsq hδ.le]
  have hkpos : 0 < (K:ℝ) := by linarith
  have hnp : 1 ≤ Fintype.card A * p := by dsimp [p]; rw [← div_eq_mul_inv,le_div_iff₀ hkpos,one_mul]; exact hKn
  have hGp : (G.card:ℝ) ≤ Fintype.card A * p := by dsimp [p]; rwa [← div_eq_mul_inv,le_div_iff₀ hkpos]
  have hhp : ↑(2*h) * p ≤ 1/2 := by
    dsimp [p]; rw [← div_eq_mul_inv,div_le_iff₀ hkpos]; push_cast
    linarith [show 4*(h:ℝ) ≤ K by exact_mod_cast hdeg]
  have hpart := Cutting.bounded_cell_with_guards (I:=A) (X:=↥C) (δ:=δ/9) (C:=261) (p:=p) (G:=(G.card:ℝ)) (d:=4) (h:=2*h)
    (by positivity) (by norm_num) (inv_pos.mpr hkpos) (inv_le_one_of_one_le₀ hKr) hnp (Nat.cast_nonneg _) hGp hhp data.defs data.L data.dl data.d data.H
    (fun v=>(data.h v).trans <| by rw [hits_card]; exact Nat.mul_le_mul_left 2 (hrich _ v.2).2)
    (fun t=>(data.centers t).card) (fun t=>by exact_mod_cast data.local_sq t) hD
    (fun R=>by
      rw [add_right_comm (1:ℝ) (G.card:ℝ) (R.card:ℝ)]
      convert data.count R using 1
      apply sum_congr rfl; intro j _
      unfold Cutting.present present; split_ifs <;> rfl)
    (fun R=>by
      convert data.cover R using 1
      apply sum_congr rfl; intro j _; unfold Cutting.present present; split_ifs <;> rfl)
  obtain ⟨t,hlow,hhit⟩:=hpart
  let S := (data.sites t).map (embed P)
  let T := (data.centers t).map (embed C)
  refine ⟨S,T,?_,?_,?_,?_,?_,?_⟩
  · intro v hv; obtain ⟨i,_,rfl⟩ := mem_map.mp hv; exact i.2
  · intro v hv; obtain ⟨i,_,rfl⟩ := mem_map.mp hv; exact i.2
  · change _ ≤ cutA δ at hlow
    rw [mul_comm,←div_eq_mul_inv,div_le_iff₀ hkpos] at hlow
    simpa [S] using (show ((data.sites t).card:ℝ) ≤ cutA δ * K from (Nat.cast_le.mpr (data.few_sites t)).trans hlow)
  · change cutB δ < ((K:ℝ)⁻¹)^2 * _ at hhit
    rw [inv_pow,mul_comm,←div_eq_mul_inv,lt_div_iff₀ (sq_pos_of_pos hkpos)] at hhit
    simpa [T] using hhit
  · intro v hv r hr; obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    rw [←hits_map] at hr; obtain ⟨i,hi,rfl⟩:=mem_map.mp hr
    exact mem_map.mpr ⟨i,data.all_hits t j hj hi,rfl⟩
  · intro v hv w hw l hl; obtain ⟨i,hi,rfl⟩:=mem_map.mp hv; obtain ⟨j,hj,rfl⟩:=mem_map.mp hw
    exact data.side_eq t i hi j hj ⟨l,hl⟩

end
end Erdos104.CircleSweep
#print axioms Erdos104.CircleSweep.circle_cell
