import Submission.ChartPacking
import Submission.HeavyTriangles

/-! # Bounded-height covers using small squared chord scores -/

namespace Erdos104.HeightFrame
open Finset HeavyTriangles
variable {V K : Type*} [Field K] [Fintype V] [DecidableEq V]

def Linear (T : Finset (Finset V)) :=
  (T : Set (Finset V)).Pairwise fun t e ↦ ((t : Set V) ∩ e).Subsingleton

def scoreGraph (H : DegreeHeight K) (x : V → Pt K) (R : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ H.h (chord (x i) (x j)) ≤ R
  symm := ⟨fun i j h ↦ ⟨h.1.symm,chord_symm (x i) (x j) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma rich_ball (H : DegreeHeight K) (x : V → Pt K) (Γ : Set K)
    (hz : Function.Injective (fun v ↦ (x v).1)) (hw : Function.Injective (fun v ↦ (x v).2))
    {A : ℕ} {R : ℝ} (hr : 0≤R) {t : Finset V} {q : Pt K} (hu : ∀ i ∈ t, unit (x i) q)
    (hg : ∀ i∈t,(x i).1-q.1 ∈ Γ) (hR : ∀ i∈t,∀ j∈t,i≠j → H.h (chord (x i) (x j)) ≤ R)
    {p r : V} (hp : p∈t) (hr' : r∈t) (hpr : p≠r)
    (hbig : Fintype.card V ≤ A*(thirds (scoreGraph H x R) p r).card) :
    ∃ B : Finset V,t ⊆ B ∧ Charted H x Γ (14*R) B ∧ Fintype.card V ≤ A*B.card := by
  classical
  let g := (x p).1-q.1
  have hg' : g ≠ 0 := left_ne_zero_of_mul_eq_one (show g*((x p).2-q.2)=1 from hu p hp)
  have hs (s : V) (ht : s∈t) : gaugeDist H g (x p) (x s) ≤ 2*R := by
    by_cases hps : p=s
    · rw [hps,dist_self]; linarith
    · exact (spoke_base H (hu p hp) (hu s ht)).trans (by linarith [hR p hp s ht hps])
  let N := thirds (scoreGraph H x R) p r
  refine ⟨t∪N,subset_union_left,⟨x p,g,hg p hp,hg',?_⟩,hbig.trans (Nat.mul_le_mul_left A (card_le_card subset_union_right))⟩
  intro s h
  rcases mem_union.mp h with h|h
  · linarith [hs s h]
  obtain ⟨⟨_,h1⟩,⟨_,h2⟩,⟨_,h3⟩⟩ := mem_thirds.mp h
  have h := trilaterate H hg' (s:=x s) (hz.ne hpr.symm) (hw.ne hpr.symm)
  rw [dist_symm H g (x s) (x p),dist_symm H g (x r) (x p),chord_symm (x r) (x p),
      chord_symm (x s) (x p),chord_symm (x s) (x r)] at h
  linarith [hs r hr']

/-- The number `A` and enlargement factor are independent of the field, heights and
coordinates. All but `ε n²` all-small-chord edges lie in the returned charts. -/
theorem chart_cover (ε : ℝ) (he : 0<ε) : ∃ A : ℕ, A>0 ∧
    ∀ {K V : Type*} [Field K] [Fintype V] [DecidableEq V] (H : DegreeHeight K) (x : V → Pt K)
    (Γ : Set K) (T : Finset (Finset V)) (q : Finset V → Pt K) {R : ℝ}, 0≤R →
    Function.Injective (fun i ↦ (x i).1) → Function.Injective (fun i ↦ (x i).2) →
    A*(A+1)^2 < Fintype.card V → (∀ t∈T,t.card=3) → Linear T →
    (∀ t∈T,∀ i∈t,unit (x i) (q t) ∧ (x i).1-(q t).1∈Γ) →
    (∀ t∈T,∀ i∈t,∀ j∈t,i≠j → H.h (chord (x i) (x j)) ≤ R) →
    ∃ L⊆T, ((T\L).card:ℝ) ≤ ε*(Fintype.card V:ℝ)^2 ∧
      ∃ J : Finset (Finset V), J.card ≤ A ∧ ((J : Set (Finset V)).Pairwise fun B C ↦ (B∩C).card ≤ 1) ∧
      (∀ t∈L,∃ B∈J,t⊆B) ∧ ∀ B∈J,Charted H x Γ (11^(A+1)*(14*R)) B := by
  classical
  obtain ⟨A,hA,haux⟩ := few_without_rich_pair ε he
  refine ⟨A,hA,?_⟩
  intro K V _ _ _ H x Γ T q R hr hz hw hn h3 hlin hu hR
  let G := scoreGraph H x R
  have hg : HeavyTriangles.shadow T ≤ G := by
    rintro i j ⟨hij,t,ht,hi,hj⟩
    exact ⟨hij,hR t ht i hi j hj hij⟩
  obtain ⟨L,hl,hsmall,hL⟩ := haux (Nat.zero_lt_of_lt hn) T G hg h3 hlin
  refine ⟨L,hl,hsmall,bounded_catalog hz A hn (by linarith : 0≤14*R) L ?_⟩
  intro t ht
  obtain ⟨a,ha,b,hb,hab,hg⟩ := hL t ht
  exact rich_ball H x Γ hz hw hr (fun i hi ↦ (hu t (hl ht) i hi).1) (fun i hi ↦ (hu t (hl ht) i hi).2)
    (hR t (hl ht)) ha hb hab hg

end Erdos104.HeightFrame
