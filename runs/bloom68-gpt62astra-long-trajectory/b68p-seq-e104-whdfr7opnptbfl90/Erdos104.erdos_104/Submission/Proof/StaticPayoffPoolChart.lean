import Submission.Proof.StaticPayoffPools
import Submission.Proof.StaticPayoffChart
import Submission.Proof.StaticPayoffRates

/-! Horizontal/function/vertical with freely decoded alphabets and no
assumption on the multiplicity of the auxiliary site `(x,y)`. -/
namespace StaticPayoff
noncomputable section
open Finset Polynomial MesoPack MateGate PacketBlock PacketBlock.Velocity
open scoped Classical
variable {T : Table} {S : Finset ℂ} {M : Layout T} {κ : Type}

def PoolReading.restrict (A : PoolReading M S κ) {G : Finset ℂ} (sub : G ⊆ S) : PoolReading M G κ :=
  { A with decode := fun z h ↦ A.decode z (sub h) }

theorem pool_chart_count (A : PoolReading M S κ) (hs : S ⊆ T.sites) {n d : ℕ} (hn : 0<n)
    (lx : (S.image A.x).card ≤ n) (ly : (S.image A.y).card ≤ n) (lc : (S.image A.c).card ≤ n)
    (P Q : κ → ℂ[X]) (dp : ∀ c, (P c).natDegree ≤ d) (dq : ∀ c, (Q c).natDegree ≤ d)
    (ok : ∀ z ∈ S, chartRow (P (A.c z)) (Q (A.c z)) (cx (A.x z)) (cx (A.y z))) :
    (S.card:ℝ) ≤ ((graphPrice (4*(d+1)):ℝ)+2)*(n:ℝ)^(2-sigma) := by
  let good z := Nonconstant (P (A.c z)) (Q (A.c z))
  let G := S.filter good; let B := S.filter fun z ↦ ¬good z
  let V := A.restrict (G := G) (filter_subset ..)
  choose f ha hd fmt using fun c ↦ screened_format _ _ (dp c) (dq c)
  have save := pool_power (v := Fin 6 × Bool) (by decide) V ((filter_subset ..).trans hs) hn
    ((card_le_card (image_subset_image (filter_subset ..))).trans lx) ((card_le_card (image_subset_image (filter_subset ..))).trans ly)
    ((card_le_card (image_subset_image (filter_subset ..))).trans lc) _
    (fun c ↦ present (fun x y ↦ Nonconstant (P c) (Q c) ∧ chartRow (P c) (Q c) x y) (f c) (fmt c))
    (fun c ↦ (tests_bound _).trans (Nat.mul_le_mul (ha c) (hd c))) (fun c ↦ screened_finite _ _)
    (fun z hz ↦ ⟨(mem_filter.mp hz).2,ok z (mem_filter.mp hz).1⟩)
  have cheap : B.card ≤ 2*n := by
    apply (card_le_mul_card_image_of_maps_to (f := A.c) (t := S.image A.c) (fun _ h ↦ mem_image_of_mem _ (mem_filter.mp h).1) 2 ?_).trans (Nat.mul_le_mul_left _ lc)
    intro c _; let W := B.filter (fun z ↦ A.c z=c)
    rcases W.eq_empty_or_nonempty with e|⟨z,hz⟩
    · change W.card ≤ _; simp [e]
    have nc : ¬Nonconstant (P c) (Q c) := (mem_filter.mp hz).2 ▸ (mem_filter.mp (mem_filter.mp hz).1).2
    obtain ⟨u,eq⟩ : ∃ u, P c=C u*Q c := by simpa [Nonconstant] using nc
    apply Seven.two_sites _ (A.pc c) (A.py (pt u)); intro s h
    obtain ⟨hb,hc⟩ := mem_filter.mp h; have mem := (mem_filter.mp hb).1
    have dec := A.decode s mem; have pass := ok s mem; rw [hc] at dec pass
    obtain ⟨nz,hit⟩ := pass; rw [eq,eval_mul,eval_C] at hit
    have same : pt u=A.y s := (congrArg pt (mul_right_cancel₀ nz hit)).trans (pt_cx _)
    rw [same,dec.2.1,dec.2.2]; exact ⟨(M.distinct _ (hs mem)).2.1,(M.units _ (hs mem)).1,(M.units _ (hs mem)).2.2⟩
  have nle : (n:ℝ) ≤ (n:ℝ)^(2-sigma) := (Real.rpow_one _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith only [sigma_le_half]))
  have e : G.card+B.card=S.card := card_filter_add_card_filter_not _
  rw [←e,Nat.cast_add,add_mul]; apply add_le_add (real_of_power (scale_ge k0) save)
  exact (by exact_mod_cast cheap : (B.card:ℝ) ≤ 2*(n:ℝ)).trans (mul_le_mul_of_nonneg_left nle (by norm_num))

end
end StaticPayoff
