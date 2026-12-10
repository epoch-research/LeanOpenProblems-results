import Submission.LocalGauge26
import Submission.RawMass10

/-! RawResidue10. -/

namespace Erdos101.RawResidue10
open Finset Matrix TauCeti AlgebraicGeometry LocalGauge26 RawMass10 LevelSample
open scoped Classical BigOperators WithZero

variable {k F B J E A : Type*} [Field k] [Field F] [Algebra k F]
variable [Fintype J] [Nonempty J]

lemma reduced_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (x : J → F) (hx : x≠0) (j : J) : reduced v x j ≠ 0 ↔ v (x j)=ht v x := by
  rw [reduced, ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  change ¬ v (x j / x (pivot v x)) < 1 ↔ _
  rw [v.map_div, pivot_val, div_lt_one₀ (ht_pos v hx), not_lt]
  exact ⟨(entry_le v x j).antisymm,Eq.ge⟩

lemma mask_covector [Fintype B] (p : Place k F) (q : B → J → F) (hq : ∀ i,q i≠0)
    (G : (Matrix J J F)ˣ) (j : J) :
    ∃ w : J → IsLocalRing.ResidueField p.valuation.integer, w ≠ 0 ∧ ∀ i,
      (i ∈ mask p q G j ↔ w ⬝ᵥ reduced p.valuation (G.val*ᵥq i) ≠ 0) := by
  classical
  let w : J → IsLocalRing.ResidueField p.valuation.integer := Pi.single j 1
  refine ⟨w,fun h ↦ (one_ne_zero : (1:IsLocalRing.ResidueField p.valuation.integer) ≠ 0) (by simpa [w] using congrFun h j),?_⟩
  intro i
  have hx : G.val*ᵥq i ≠ 0 := by
    intro h; apply hq i; apply Matrix.mulVec_injective_iff_isUnit.mpr G.isUnit
    simpa only [Matrix.mulVec_zero] using h
  simp only [mask,mem_filter,mem_univ,true_and,w,single_dotProduct,one_mul]
  exact (reduced_iff p.valuation _ hx j).symm

lemma residueCharZero [CharZero k] (p : Place k F) : CharZero (IsLocalRing.ResidueField p.valuation.integer) := by
  change CharZero p.ResidueField
  exact (RingHom.charZero_iff (algebraMap k p.ResidueField).injective).mp inferInstance

variable [Fintype A] [Fintype E]
noncomputable def straddle (pt : E → Fin 4 → B) (f : B → Bool) : Finset E :=
  univ.filter fun e ↦ ∃ i j, f (pt e i) ≠ f (pt e j)

theorem mixed_le (pt : E → Fin 4 → B) (host : A → E) (b u v : A → B)
    (su : ∀ a, ∃ i, pt (host a) i = u a) (sv : ∀ a, ∃ i, pt (host a) i = v a)
    (D : Finset B) (f : B → Bool) (hD : ∀ z, z∈D ↔ f z = false)
    (K : ℕ) (hK : ∀ e, #(univ.filter fun a ↦ host a = e) ≤ K) :
    (Levels.mixed b u v D).card ≤ K * (straddle pt f).card := by
  classical
  refine card_le_mul_card_image_of_maps_to (f:=host) ?_ K ?_
  · intro a ha
    obtain ⟨_,_,huv⟩ := mem_filter.mp ha
    obtain ⟨i,hi⟩ := su a; obtain ⟨j,hj⟩ := sv a
    refine mem_filter.mpr ⟨mem_univ _,i,j,?_⟩
    intro he; apply huv
    rw [hD,hD,←hi,←hj,he]
  · intro e _; apply le_trans _ (hK e)
    apply card_le_card; intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩

theorem rare_of_residual_hosts [Fintype B] (q : B → J → F) (hq : ∀ i, q i≠0)
    (pt : E → Fin 4 → B) (host : A → E) (b u v : A → B)
    (su : ∀ a, ∃ i, pt (host a) i = u a) (sv : ∀ a, ∃ i, pt (host a) i = v a)
    (K C : ℕ) (hK : ∀ e, #(univ.filter fun a ↦ host a=e) ≤ K)
    (rare : ∀ (p : Place k F) (G : (Matrix J J F)ˣ) (w : J → IsLocalRing.ResidueField p.valuation.integer), w ≠ 0 →
      C*K*(straddle pt (fun i ↦ decide (w ⬝ᵥ reduced p.valuation (G.val*ᵥq i) = 0))).card ≤ (Fintype.card B)^2) :
    ∀ (p : Place k F) (G : (Matrix J J F)ˣ) j, C*(Levels.mixed b u v (mask p q G j)).card ≤ (Fintype.card B)^2 := by
  classical
  intro p G j; obtain ⟨w,hw,h⟩ := mask_covector p q hq G j
  let f i := decide (w ⬝ᵥ reduced p.valuation (G.val*ᵥq i)=0)
  have hm := mixed_le pt host b u v su sv (mask p q G j) f (fun z ↦ (h z).trans (by simp [f])) K hK
  exact ((Nat.mul_le_mul_left C hm).trans_eq (Nat.mul_assoc ..).symm).trans (rare p G w hw)

lemma product_host {R : Type*} [Fintype R] (e : E) :
    #(univ.filter (fun a : E × R ↦ a.1=e)) ≤ Fintype.card R := by
  classical
  apply card_le_card_of_injOn (t:=univ) (f:=Prod.snd) (fun _ _ ↦ mem_univ _)
  intro a ha b hb hab
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab

lemma product_host48 (e : E) : #(univ.filter (fun a : E × Equiv.Perm (Fin 4) × Bool ↦ a.1=e)) ≤ 48 := by
  apply (product_host (R:=Equiv.Perm (Fin 4) × Bool) e).trans
  simp [Fintype.card_perm, Nat.factorial]

end Erdos101.RawResidue10
