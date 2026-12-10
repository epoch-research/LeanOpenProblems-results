import Submission.Proof66.Work66.QueryScales
import Submission.Proof66.Work66.NearInterval
import Submission.Proof66.Work66.ProfileControl
import Submission.Proof66.Work66.MassSplit

/-! From normalized complete-word counts to the physical nominal mass on a stage pair. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Filter Finset Erdos66Profile
open scoped Topology Classical
namespace E66.Layout
variable (L : Layout)

/-- Baseline profile weight over a subset of the admissible interval. -/
def refMass (n : ℕ) (I : Finset ℕ) : ℝ := ∑ x ∈ I, w x * w (n-x)

def tagInd {J : ℕ} (hJ : 0<J) (E : Finset (Fin J)) (x : ℕ) : ℝ := if (⟨x%J,Nat.mod_lt _ hJ⟩ : Fin J)∈E then 1 else 0
@[simp] lemma tagInd_all {J : ℕ} (hJ : 0<J) : tagInd hJ univ = fun _ => (1:ℝ) := by funext x; simp [tagInd]

lemma refMass_nonneg (n : ℕ) (I : Finset ℕ) : 0≤refMass n I := sum_nonneg fun x _ => mul_nonneg (w_nonneg _) (w_nonneg _)
lemma refMass_split (i j n B : ℕ) : refMass n (L.nearDomain i j n) = refMass n (L.nearSmall i j n B)+refMass n (L.nearBulk i j n B) := L.sum_nearDomain_split B _

/-- No actual masks are checked in the residual term until both weights are multiplied in. -/
lemma residual_cal {i j n : ℕ} (hij : i≤j) (hi : L.J i ∣ L.J j) (hd : L.J j ∣ L.M (L.pairBase i j))
    {I : Finset ℕ} (hI : I ⊆ L.nearDomain i j n) (E : Finset (Fin (L.J j))) :
    ∀ x ∈ I, L.residualWeight i j n (L.J j) (L.hJ j) E x = if L.eligible i x ∧ L.eligible j (n-x)
      then (L.P i:ℝ) * L.P j * tagInd (L.hJ j) E x else 0 := by
  intro x hx
  rw [L.residualWeight_agree_of_archive (L.hJ j) E ((L.mem_nearDomain hij).mp (hI hx)).1 hi dvd_rfl hd]
  simp only [tagInd]; split_ifs <;> simp_all

lemma residual_per {i j n : ℕ} (hij : i≤j) (hd : L.J j ∣ L.M (L.pairBase i j))
    (E : Finset (Fin (L.J j))) : Function.Periodic (L.residualWeight i j n _ (L.hJ j) E) (L.M j) := by
  simpa only [max_eq_right hij] using L.residualWeight_periodic_of_archive i j n _ (L.hJ j) E hd

lemma residual_mean {i j n : ℕ} (hij : i≤j) (hi : L.J i ∣ L.J j) (hd : L.J j ∣ L.M (L.pairBase i j))
    (E : Finset (Fin (L.J j))) : ∑ x ∈ range (L.M j), L.residualWeight i j n _ (L.hJ j) E x =
      (L.query i j n (L.J j) E).value L * L.M j := by
  simpa only [max_eq_right hij,mul_comm ((L.M j):ℝ)] using L.residualWeight_sum i j n _ (L.hJ j) hi dvd_rfl hd E

/-- Coarse one-sided transport; the entire right-hand side is homogeneous in the
    mark density bound `ρ`, including its incomplete-period correction. -/
lemma tagged_upper {i j n s v : ℕ} (hij : i≤j) (hi : L.J i ∣ L.J j) (hd : L.J j ∣ L.M (L.pairBase i j))
    (hI : Ico s v ⊆ L.nearDomain i j n) (E : Finset (Fin (L.J j))) {ρ U : ℝ}
    (hρ : 0≤ρ) (hval : (L.query i j n (L.J j) E).value L ≤ ρ)
    (hU : 0≤U) (hb : ∀ x∈Ico s v, w x*w (n-x) ≤ U) :
    L.blockNom w (tagInd (L.hJ j) E) i j n (Ico s v) ≤ 36*ρ*(refMass n (Ico s v) + L.M j*U) := by
  apply L.blockNom_upper_coarse hij hI Weight.beta_halfH_control _ _ (L.residual_cal hij hi hd hI E)
    (L.residualWeight_nonneg i j n _ (L.hJ j) E) (L.residual_per hij hd E) hρ hU hb
  rw [L.residual_mean hij hi hd E]
  exact mul_le_mul_of_nonneg_right hval (Nat.cast_nonneg _)

lemma full_tagged_error {i j n s v : ℕ} (hij : i≤j) (hi : L.J i ∣ L.J j) (hd : L.J j ∣ L.M (L.pairBase i j))
    (hI : Ico s v ⊆ L.nearDomain i j n) {A e U : ℝ} (hA : 0<A) (hm : L.M j ≤ A) (hxA : ∀x∈Ico s v,A≤x)
    (he : 0≤e) (he' : e ≤ 1) (hval : |(L.query i j n (L.J j) univ).value L-1| ≤ e)
    (hU : 0≤U) (hb : ∀ x∈Ico s v, w x*w (n-x) ≤ U) :
    |L.blockNom w (fun _=>1) i j n (Ico s v) - refMass n (Ico s v)| ≤
      (70*(L.M j/A)+e)*refMass n (Ico s v) + 18*(L.M j*U) := by
  have h := L.blockNom_error (n:=n) (A:=A) hij hI Weight.beta_halfH_control _ _ (L.residual_cal hij hi hd hI univ)
      (L.residualWeight_nonneg i j n _ (L.hJ j) univ) (L.residual_per hij hd univ) hA hm hxA he he' hU hb
  simp only [tagInd_all,L.residual_mean hij hi hd univ] at h
  have h₁ := abs_le.mp hval
  exact h (mul_le_mul_of_nonneg_right (by linarith [h₁.1]) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith [h₁.2]) (Nat.cast_nonneg _))

lemma nearMass_eq_block {i j n : ℕ} (hij : i≤j) : L.nearMass w i j n = L.blockNom w (fun _=>1) i j n (L.nearDomain i j n) := by
  simp only [L.blockNom_full hij,one_mul,nearMass,nominal,cellMass]

/-- Full component error before removing nonregular marks. The middle interval uses
    `Mj/cut` for its relative error, while the small endpoint only uses a constant factor. -/
lemma nearMass_error {i j n : ℕ} (hij : i≤j) (hi : L.J i ∣ L.J j) (hd : L.J j ∣ L.M (L.pairBase i j))
    {e U : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hval : |(L.query i j n (L.J j) univ).value L-1| ≤ e)
    (hU : 0≤U) (hb : ∀ x∈L.nearDomain i j n, w x*w (n-x) ≤ U) :
    |L.nearMass w i j n - refMass n (L.nearDomain i j n)| ≤
      (70*((L.M j:ℝ)/L.cut j)+e)*refMass n (L.nearDomain i j n)
        + 73*refMass n (L.nearSmall i j n (L.cut j)) + 90*(L.M j*U) := by
  let B := L.cut j
  let S := L.nearSmall i j n B
  let V := L.nearBulk i j n B
  have hs := L.nearSmall_subset i j n B
  have hv := L.nearBulk_subset i j n B
  have hsb := L.tagged_upper hij hi hd hs univ (ρ:=2) (by norm_num) (by linarith [(abs_le.mp hval).2]) hU (fun x hx=> hb x (hs hx))
  rw [tagInd_all] at hsb
  have hB : (0:ℝ)<B := by exact_mod_cast L.M_pos (j+2)
  have hvb := L.full_tagged_error hij hi hd hv hB (by exact_mod_cast (L.cut_bounds j).2.1)
    (fun x hx=>by exact_mod_cast (le_max_right _ _).trans (mem_Ico.mp hx).1) he he' hval hU (fun x hx=>hb x (hv hx))
  let X := L.blockNom w (fun _=>1) i j n
  change X S ≤ 36*2*(refMass n S + L.M j*U) at hsb
  change |X V - refMass n V| ≤ (70*((L.M j:ℝ)/B)+e)*refMass n V + 18*(L.M j*U) at hvb
  have hh : |X S-refMass n S| ≤ 73*refMass n S + 72*(L.M j*U) := by
    have hs0 := refMass_nonneg n S
    have hp : 0≤X S := L.blockNom_nonneg w_nonneg (fun _=>zero_le_one) ..
    exact abs_le.mpr ⟨by linarith [mul_nonneg (Nat.cast_nonneg (L.M j)) hU],by linarith⟩
  rw [L.nearMass_eq_block hij, L.blockNom_split hij w (fun _=>1) B]
  rw [L.refMass_split i j n B]; change |X S+X V - (refMass n S + refMass n V)| ≤ _
  have hw := abs_add_le (X S-refMass n S) (X V-refMass n V)
  have hterm := mul_nonneg (show 0 ≤ 70*((L.M j:ℝ)/B)+e by positivity) (refMass_nonneg n S)
  rw [show X S+X V-(refMass n S+refMass n V)=(X S-refMass n S)+(X V-refMass n V) by ring]
  change _ ≤ (70*((L.M j:ℝ)/B)+e)*(refMass n S+refMass n V) + 73*refMass n S+ _
  linarith [hw,hh,hvb,hterm]

/-- A rare set of tags, unlike the full query, does not require any sign cancellation. -/
lemma badMass_period {i j n : ℕ} (hij : i≤j) (hi : L.J i ∣ L.J j) (hd : L.J j ∣ L.M (L.pairBase i j))
    {ρ U : ℝ} (hρ : 0≤ρ) (hval : (L.query i j n (L.J j) (BadMass.badTags L i j n (L.J j))).value L ≤ ρ)
    (hU : 0≤U) (hb : ∀ x∈L.nearDomain i j n, w x*w (n-x) ≤ U) :
    L.badMass w i j n ≤ 36*ρ*(refMass n (L.nearDomain i j n) + L.M j*U) := by
  let E := BadMass.badTags L i j n (L.J j)
  let ok := fun p : ℕ × ℕ => (⟨p.1%(L.J j), Nat.mod_lt _ (L.hJ j)⟩ : Fin (L.J j)) ∈ E
  have hbound := L.tagged_upper hij hi hd (Subset.rfl (s:=L.nearDomain i j n)) E hρ hval hU hb
  apply (L.badMass_le_tag w_nonneg i j n _ (L.hJ j) hi dvd_rfl).trans
  have ZZ := (L.blockNom_indicator_full (n:=n) hij w (tagInd (L.hJ j) E) ok (fun q _=>by simp [tagInd,ok])).symm.trans_le hbound
  unfold nominal cellMass
  simp only [sum_filter] at ZZ ⊢
  refine le_trans (le_of_eq (sum_congr rfl (fun q hq=>?_))) ZZ
  by_cases hh : ok q <;> simp_all only [ok,E,if_pos,if_neg]
end E66.Layout
