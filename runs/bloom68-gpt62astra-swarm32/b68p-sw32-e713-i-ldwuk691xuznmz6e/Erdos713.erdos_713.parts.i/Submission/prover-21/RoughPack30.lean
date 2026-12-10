import Submission.RoughNum
import Submission.RoughPackNum
import Submission.W6Extract
import Submission.RawTable18
import Submission.WQuotTail

/-! # Rough forcing of a pack of two-swap arrangements on one frame

Only a fixed-threshold *first*-moment off-diagonal codegree bound is needed on each
side of the relation. Numeric constants may depend on all fixed parameters, including
this cutoff. The conclusion is for a prescribed point/line orientation. -/

namespace Erdos713.RoughPack
open Filter Function Finset SimpleGraph
open scoped Classical

private lemma bad_eq {U V : Type*} [Fintype U] [Fintype V] (R : U → V → Prop) (k : ℕ) :
    Rough.bad R k = Rough.flags R + QuotTail.tailMass R k := by
  classical
  rw [Rough.bad_eq_flags_add_tailDistinct]; congr 1
  simp only [Rough.tailDistinct,QuotTail.tailMass,QuotTail.wt,QuotTail.coIn,Rough.co_eq_card_filter]
  congr 1

private lemma table_card_le_cube {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]
    (t : Finset (X×Y×D)) : t.card ≤ (W6Table.size X Y D)^3 := by
  have h := Finset.card_le_univ t
  rw [Fintype.card_prod,Fintype.card_prod] at h
  apply h.trans; unfold W6Table.size
  rw [pow_succ,sq,mul_assoc]; gcongr <;> omega

/-- Positive `n^(3/2)`-scale density and a sufficiently small `n^2`-scale tail above
`k` force `M` open-or-closed W6s at a shared frame. The point/line types need only have
the same finite cardinality; no disjointness assumption on their actual codes is made. -/
theorem eventually_pack {K eps : ℝ} (hK : 0 < K) (heps : 0 < eps) (k M : ℕ) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {U V : Type*} [Fintype U] [Fintype V], Fintype.card U = n → Fintype.card V = n →
      ∀ R : U → V → Prop,
        (∀ x, ((Rough.nb R x).card : ℝ) ≤ K * Real.sqrt n) →
        (∀ x, ((Rough.nb (swap R) x).card : ℝ) ≤ K * Real.sqrt n) →
        eps * n * Real.sqrt n ≤ (Rough.flags R : ℝ) →
        (QuotTail.tailMass R k : ℝ) ≤ rho * (n:ℝ)^2 →
        (QuotTail.tailMass (swap R) k : ℝ) ≤ rho * (n:ℝ)^2 →
        Nonempty (WClosed.Pack (@WPattern.Inc M) R) := by
  classical
  obtain ⟨lam,rho,hlam,hrho,hnum⟩ := RoughNum.path_cube_budget hK heps k
  let H : ℕ := 27*(k*k)^3*k^3 + 1
  obtain ⟨e,he,hbudget⟩ := RoughNum.pack_budget hK hlam H M (by dsimp [H]; omega)
  refine ⟨rho,hrho,?_⟩
  filter_upwards [hnum,hbudget] with n hn hp
  intro U V _ _ hU hV R hrow hcol hf hb hc
  let q := Real.sqrt (n:ℝ)
  let d := ⌊K*q⌋₊
  let t := ⌊eps*q/4⌋₊
  let L := ⌊lam*(n:ℝ)⌋₊
  have hd : (d:ℝ) ≤ K*q := Nat.floor_le (by dsimp [q]; positivity)
  have hrn (x : U) : #(Rough.nb R x) ≤ d := Nat.le_floor (hrow x)
  have hcn (x : V) : #(Rough.nb (swap R) x) ≤ d := Nat.le_floor (hcol x)
  have hfmax : Rough.flags R ≤ n*d := by
    rw [← hU]; exact Finset.sum_le_card_nsmul (univ : Finset U) _ _ (fun x _ => hrn x)
  have hbr : ((Rough.bad R k):ℝ) ≤ Rough.flags R + rho*(n:ℝ)^2 := by rw [bad_eq,Nat.cast_add]; linarith
  have hcr : ((Rough.bad (swap R) k):ℝ) ≤ Rough.flags R + rho*(n:ℝ)^2 := by
    rw [bad_eq,Rough.flags_swap,Nat.cast_add]; linarith
  have hpath := Rough.path_count R k t d hrn hcn
  rw [hU,hV] at hpath
  have hw := hn _ _ _ _ hf hfmax hbr hcr hpath
  obtain ⟨o,axes,hcard⟩ := Rough.exists_frameRows R hrn hcn (k:=k) (T:=k) (K:=L) (by
    rw [hU,hV]; exact hw)
  obtain ⟨X,Y,D,T,hT,hsize,hEd,⟨frame⟩⟩ := Raw18.table_of_frameRows R hcn (Finset.card_pos.mp <| Nat.zero_lt_of_lt hcard)
  let := hEd
  let N := W6Table.size ↥X ↥Y ↥D
  have hN : N ≤ 3*d := by simpa [N,W6Table.size] using hsize
  have hmul : #(Rough.frameRows R k k o axes) ≤ H*T.card := hT.trans <|
    Nat.mul_le_mul_right _ (by dsimp only [H]; omega)
  obtain ⟨hrem,hcount⟩ := hp d N _ T.card hd hcard hmul hN (table_card_le_cube T)
  exact W6Table.closed_pack_of_dense frame e hrem M (by
    change e*(N:ℝ)^2 + ((M*10*N : ℕ):ℝ) ≤ (T.card:ℝ)
    push_cast; linarith)

/-- Signature directly matching the rough forcing parameter of
`Erdos713.BundleCap.clean_sparse_of_rough`. -/
theorem clean_rough {K : ℝ} (hK : 0 < K) (h M : ℕ) :
    ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ Z : Fin n → Fin n → Prop,
      δ * n * Real.sqrt n ≤ (QuotTail.edgeMass Z univ univ : ℝ) →
      (∀ v, (#(univ.filter (Z v)) : ℝ) ≤ K * Real.sqrt n) →
      (∀ v, (#(univ.filter (fun x ↦ Z x v)) : ℝ) ≤ K * Real.sqrt n) →
      (QuotTail.tailMass Z h : ℝ) ≤ ρ * (n:ℝ)^2 →
      (QuotTail.tailMass (Function.swap Z) h : ℝ) ≤ ρ * (n:ℝ)^2 →
      Nonempty (WClosed.Pack (@WPattern.Inc M) Z) := by
  intro δ hδ
  obtain ⟨ρ,hρ,hfe⟩ := eventually_pack.{0,0} hK hδ h M
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hfe] with n hn
  intro Z he hd hd' ht ht'
  exact hn (Fintype.card_fin _) (Fintype.card_fin _) Z hd hd' he ht ht'

end Erdos713.RoughPack

#print axioms Erdos713.RoughPack.clean_rough
