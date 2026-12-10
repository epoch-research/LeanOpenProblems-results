import Submission.FoldedShot
import Submission.BlockQuota

/-! The uniform visited-pair output for a four-branch correspondence, including
the conversion to a literal-static realization and its use at actual calibrated
finite shots. `FoldBlocks.partition` discharges the one partition input. -/
namespace Erdos104.FoldSparse
noncomputable section
open Finset MarkedTiles SnapshotCore FoldedShot
universe u v

/-- The part of the geometric partition interface used by the finite obstruction. -/
def Partition (c : ℕ) :=
  ∀ {X : Type u} {A : Fin 3 → Type v} [Fintype X] [∀ r, Fintype (A r)]
    (F : Frame ℝ X A) (g : A 0 → FoldGeometry.V ℝ) (n k j : ℕ),
    Facts F g n → 0<k → n^2 ≤ j*Fintype.card X →
    ∃ (u : A 1 → ℕ) (v : A 2 → ℕ), (BlockQuota.tagged F u v).BlockCount n k c 2 j

/-- A uniform strict small-mass inequality on genuine folded marked frames.
No quotients or random losses in the mark IDs. -/
theorem frame_bound (HQ : AdditiveStatic.StaticQuota ℝ) {c : ℕ} (hc : Partition.{u,v} c)
    (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ {X : Type u} {A : Fin 3 → Type v}
    [Fintype X] [∀ r, Fintype (A r)] (F : Frame ℝ X A) (g : A 0 → FoldGeometry.V ℝ),
    Facts F g n → j*Fintype.card X < n^2 := by
  obtain ⟨k,N,hk,hit⟩ := BlockQuota.threshold ℝ HQ c 2 j
  refine ⟨N,?_⟩
  intro n hn X A _ _ F g H
  by_contra! h
  obtain ⟨l,r,C⟩ := hc F g n k j H hk h
  exact hit n hn F l r ⟨H.units,H.roles⟩ C

/-- Under the uniform geometric partition, the literal calibrated opposite case
cannot occur at quadratic density. This can be applied even if the given ambient
integer `n` is merely an upper bound for the site's population. -/
theorem colored (HQ : AdditiveStatic.StaticQuota ℝ) {c : ℕ} (hc : Partition.{u,v} c)
    (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ {E : Type u} {I : Type v} [Fintype I]
    (s : Shot E I), Fintype.card I ≤ n → ∀ (g : I → ℝ × ℝ) (a : I → Fin 3) (v : Fin 3) (T : Finset E),
    (∀ e∈T, s.foldedFlag g v e ∧ ∀ r, a (s.idx e r) = r) → j*T.card < n^2 := by
  obtain ⟨N,hN⟩ := frame_bound HQ hc j
  refine ⟨N,?_⟩
  intro n hn E I _ s hsize g a v T H
  let f := frame s a v T (fun e he => (H e he).2)
  have D := register s g a v T H
  have D' : Facts f (ghost s g) n := { D with size := fun r => (D.size r).trans hsize }
  simpa only [Fintype.card_coe] using hN n hn f (ghost s g) D'

/-- A disjoint tripartite coloring is optional for the incoming marked frame;
choosing one loses only the absolute factor 27. -/
theorem uncolored (HQ : AdditiveStatic.StaticQuota ℝ) {c : ℕ} (hc : Partition.{u,v} c)
    (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ {E : Type u} {I : Type v} [Fintype I] [Fintype E]
    (s : Shot E I), Fintype.card I ≤ n → ∀ (g : I → ℝ × ℝ) (v : Fin 3) (T : Finset E),
    (∀ e∈T, s.foldedFlag g v e) → j*T.card < n^2 := by
  classical
  obtain ⟨N,hN⟩ := colored HQ hc (j*27)
  refine ⟨N,?_⟩
  intro n hn E I _ _ s hsize g v T H
  obtain ⟨a,V,hV,hcard,hcol⟩ := s.separate T
  have hout := hN n hn s hsize g a v V (fun e he => ⟨H e (hV he),hcol e he⟩)
  exact (Nat.mul_le_mul_left j hcard).trans_lt (by simpa only [mul_assoc] using hout)

/-- The actual (bright-free) side of `Shot.calibrated` at every sufficiently
large population, with both `J` and the cap-tuning parameter `k` fixed first. -/
theorem clean (HQ : AdditiveStatic.StaticQuota ℝ) {c : ℕ} (hc : Partition.{u,v} c)
    {J k : ℕ} (hJ : 0<J) (hk : 0<k) : ∃ N : ℕ,
    ∀ n ≥ N, ∀ {E : Type u} {I : Type v} [Fintype E] [Fintype I] [DecidableEq I]
    (s : Shot E I), Fintype.card I ≤ n → n^2 ≤ J*Fintype.card E →
    ∃ U : Finset I, Disjoint U (s.bright (n/(16*J*k))) ∧
      n^2 ≤ 2*J*(induced s.cleanRows s.sites U).card ∧
      ∀ i : U, n ≤ 32*J*((s.restrict U (induced s.cleanRows s.sites U) Subset.rfl).star i).card := by
  obtain ⟨N,hN⟩ := colored HQ hc (324*(16*J)^2*k)
  refine ⟨max N (max (3*(16*J)^2) (4*(16*J*k))),?_⟩
  intro n hn E I _ _ _ s hsize hden
  apply (s.calibrated hJ hk hsize hden ((le_max_right ..).trans hn)).resolve_right
  rintro ⟨g,a,v,T,H₂,H⟩
  exact (hN n ((le_max_left ..).trans hn) s hsize g a v T H).not_ge H₂

end
end Erdos104.FoldSparse
