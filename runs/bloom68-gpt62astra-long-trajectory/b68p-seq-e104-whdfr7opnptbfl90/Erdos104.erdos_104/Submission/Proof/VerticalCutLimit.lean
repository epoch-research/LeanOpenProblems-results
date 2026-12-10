import Submission.Proof.VerticalCutCatalog

/-! Quantifier order in the finite-catalog contradiction. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack Audit104.FiberPacket
open scoped Classical

/-- A scale ledger on actual physical sites. The number of fine bins is
unrestricted; in particular one does not pay the catalog price per fine bin. -/
structure Cut (T : Table) (n t A U K : ℕ) (loss : ℝ) where
  fine : ℕ
  coarseCount : ℕ
  bins : Bins T (Fin fine) (Fin coarseCount)
  cap : ∀ i, (bins.part i).card ≤ A*t^2
  width : ∀ j, (bins.pool j).card ≤ U*t
  coarse_bill : coarseCount*t ≤ K*n
  visit_bill : t*(∑ i, (visitors T (bins.part i)).card) ≤ K*n^2
  total : (T.sites.card:ℝ) ≤ loss*(n:ℝ)^2 + ∑ i, ((bins.part i).card:ℝ)

/-- Uniform threshold form of little-oh, for ANY class of marked charts.
The construction need only work on parents which are still dense. -/
theorem little_of_cuts (P : Table → Prop)
    (cuts : ∀ ε : ℝ, 0<ε → ∃ A U K t₀ : ℕ, 0<U ∧ ∀ t≥t₀, ∃ N : ℕ, ∀ n≥N,
      ∀ T : Table, T.pins.card≤n → P T → ε*(n:ℝ)^2 < T.sites.card → Nonempty (Cut T n t A U K (ε/2))) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n≥N, ∀ T : Table, T.pins.card≤n → P T →
      (T.sites.card:ℝ) ≤ ε*(n:ℝ)^2 := by
  intro ε he; obtain ⟨A,U,K,t₀,u,c⟩ := cuts ε he
  obtain ⟨H,h⟩ := exists_nat_gt (4*(K:ℝ)/ε+1)
  have hp : (0:ℝ)<H := (by positivity : 0<4*(K:ℝ)/ε+1).trans h
  let t := max (max t₀ 1) (cutoff (childDensity ((1/((H:ℝ)*U)^2)/8) (A*H+1)))
  have tp : 0<t := (le_max_right t₀ 1).trans (le_max_left ..)
  obtain ⟨N,cc⟩ := c t ((le_max_left ..).trans (le_max_left ..))
  let C : ℝ := 16*A*H^2*(K:ℝ)*catalogPrice ((A*H+1)*(U*t)) (U*t)
  obtain ⟨M,hm⟩ := exists_nat_gt (4*C/ε)
  refine ⟨max N M,?_⟩; intro n hn T sz hP; by_contra! dense
  obtain ⟨F⟩ := cc n ((le_max_left ..).trans hn) T sz hP dense
  have pay := F.bins.bill tp (Nat.cast_pos.mp hp) u F.cap F.width ((le_max_right ..).trans (Nat.le_mul_of_pos_left t u))
  simp only [Fintype.card_fin] at pay
  have hc : F.coarseCount ≤ K*n := (Nat.le_mul_of_pos_right _ tp).trans F.coarse_bill
  have Hc : (F.coarseCount:ℝ) ≤ K*n := by exact_mod_cast hc
  have hK : (K:ℝ) ≤ ε/4*H := by have := (div_lt_iff₀ he).mp (show 4*(K:ℝ)/ε<H by linarith); linarith
  have hv : (t:ℝ)*(∑ i, ((visitors T (F.bins.part i)).card:ℝ)) ≤ K*(n:ℝ)^2 := by exact_mod_cast F.visit_bill
  have vb : (t:ℝ)/H * (∑ i, ((visitors T (F.bins.part i)).card:ℝ)) ≤ ε/4*(n:ℝ)^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]; nlinarith only [hv,mul_le_mul_of_nonneg_right hK (sq_nonneg (n:ℝ))]
  have cb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hc (by positivity : (0:ℝ)≤16*A*H^2)) (Nat.cast_nonneg (catalogPrice ((A*H+1)*(U*t)) (U*t)))
  have under : C ≤ ε/4*n := by
    have := (div_lt_iff₀ he).mp (hm.trans_le (Nat.cast_le.mpr ((le_max_right ..).trans hn) : (M:ℝ)≤n)); linarith
  dsimp only [C] at under
  nlinarith only [pay,F.total,vb,cb,dense,mul_le_mul_of_nonneg_right under (Nat.cast_nonneg n)]

end
end Research104.VerticalCut
