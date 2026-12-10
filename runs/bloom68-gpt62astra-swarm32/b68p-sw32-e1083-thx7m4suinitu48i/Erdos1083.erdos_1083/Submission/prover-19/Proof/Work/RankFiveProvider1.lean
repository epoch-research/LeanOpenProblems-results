import Submission.Proof.Work.RankFiveMenu1
import Submission.Proof.NarrowInputs16
import Submission.Proof.Work.JointCalls19

/-! .                                                                                    -/

namespace Erdos1083.RankFiveRule1
open Finset Module QuadraticMap PolarClaims5 PolarForest32 QuadCorePackages21
open scoped Classical

private theorem cover_bill {α κ : Type*} (E : Finset α) (K : Finset κ) (hit : κ → α → Prop)
    {b : ℕ} {cost extra p : ℝ} (hb : K.card ≤ b) (hc : 0 ≤ cost) (hp : 0 ≤ p)
    (hs : ∀ k ∈ K, ((E.filter (hit k)).card : ℝ) ≤ cost * p)
    (hr : ((E.filter fun z ↦ ¬∃ k ∈ K, hit k z).card : ℝ) ≤ extra * p) :
    (E.card : ℝ) ≤ (b * cost + extra) * p := by
  classical
  let T := E.filter fun z ↦ ¬∃ k ∈ K, hit k z
  let S (k : κ) := E.filter (hit k)
  have cov : E ⊆ K.biUnion S ∪ T := by
    intro z hz
    by_cases h : ∃ k ∈ K, hit k z
    · obtain ⟨k,hk,h⟩ := h
      exact mem_union_left _ (mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hz,h⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
  have cnt : E.card ≤ (∑ k ∈ K, (S k).card) + T.card :=
    ((card_le_card cov).trans (card_union_le ..)).trans (Nat.add_le_add_right card_biUnion_le _)
  calc
    (E.card : ℝ) ≤ (∑ k ∈ K, ((S k).card:ℝ)) + T.card := by exact_mod_cast cnt
    _ ≤ (∑ _k ∈ K, cost*p) + extra*p := add_le_add (sum_le_sum hs) hr
    _ = (K.card * cost + extra) * p := by simp [add_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right (show (K.card : ℝ) ≤ (b : ℝ) by exact_mod_cast hb) hc) le_rfl) hp

section
variable {A : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
variable {d e f R L t : ℕ} {ε : ℝ}

private theorem price_of_nat_bill {n c a b : ℕ} (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (h : n ≤ c * R ^ (a+b-1)) : (n : ℝ) ≤ c * price a b R ε := by
  have hp : (R : ℝ) ^ (a+b-1) ≤ price a b R ε := by
    rw [price, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (le_add_of_nonneg_right hε)
  exact (show (n : ℝ) ≤ c * (R : ℝ) ^ (a+b-1) by exact_mod_cast h).trans
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg c))

private theorem small_column_bill (Q : QuadraticForm ℝ A) (he : e < d) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (X Y : Finset (Space A)) (hY : Good (RealCanon (associated Q)) d f R Y)
    (H : Finset (Space A × Space A)) (hH : H ⊆ ordinary (associated Q) d e f R L X Y)
    (small : ∀ v ∈ Y, (X.filter fun u ↦ (u,v) ∈ H).card ≤ t) :
    (H.card : ℝ) ≤ t * price (d-e) (d-f) R ε := by
  classical
  let col (v : Space A) := X.filter fun u ↦ (u,v) ∈ H
  have sub : H ⊆ Y.biUnion (fun v ↦ col v ×ˢ {v}) := by
    rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv,_⟩ := mem_flags.mp (hH huv)
    exact mem_biUnion.mpr ⟨v,hv,mem_product.mpr ⟨mem_filter.mpr ⟨hu,huv⟩,mem_singleton_self _⟩⟩
  apply price_of_nat_bill hR hε
  calc H.card ≤ _ := card_le_card sub
       _ ≤ ∑ v ∈ Y, (col v ×ˢ {v}).card := card_biUnion_le
       _ ≤ ∑ _v ∈ Y, t := sum_le_sum fun v hv ↦ by simpa [col] using small v hv
       _ = t * Y.card := by simp [Nat.mul_comm]
       _ ≤ t * R ^ ((d-e)+(d-f)-1) := Nat.mul_le_mul_left t
         (hY.size.trans (Nat.pow_le_pow_right hR (by omega)))

end

theorem menu_of_gate {d e : ℕ} {ε : ℝ} (D F : ℕ) (he : e < d) (hε : 0 < ε)
    (calls : PolarJoint19.SplitGate d e 0) : Menu D F d e ε := by
  classical
  have witt : TermClaim RealCanon .witt (d-e) d 0 0 ε := by
    simpa only [Nat.sub_zero] using calls.starTerm .witt he 0 (Nat.zero_le _) ε hε
  have neg (r : ℕ) (hr : r ≤ e) := calls.starTerm .neg he r hr ε hε
  obtain ⟨C,hC,one⟩ := NarrowInputs16.nonnull_star_selected he hε.le witt neg
  let b := TopQuad17.bound (2*d+2) F
  let t := max D 1
  have ht : 0 < t := by dsimp [t]; omega
  refine ⟨(b:ℝ)*C+t,add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hC.le) (Nat.cast_pos.mpr ht),?_⟩
  intro L i σ _ red blue scene E mask ends
  let B : LinearMap.BilinForm ℝ i.A.V := associated i.A.Q
  let blueRow (v : blue) := red.filter fun u ↦ (u,v.val) ∈ E
  obtain ⟨Ks,hb,core,low⟩ := QuadCore21Client.rank_five_selected B ⟨associated_isSymm ℝ i.A.Q⟩
    (NonNullInertia16.split_nondegenerate i.hdim i.hpos i.hneg) scene.A scene.S scene.degree scene.cert
    scene.rank_ge scene.ambientRank red blue scene.testDim scene.nonflat scene.signs scene.full
    blueRow (fun _ ↦ filter_subset ..) scene.x scene.marker scene.null scene.tangent
  have n_eq : Fintype.card σ = 2*d+2 := by rw [← Module.finrank_pi ℝ,scene.A.finrank_eq,i.hdim]
  let T := E.filter fun z ↦ ¬∃ K ∈ Ks, K ≤ z.1
  apply cover_bill E Ks (fun K z ↦ K ≤ z.1) (b := b) (cost := C) (extra := (t:ℝ))
    (by simpa only [b,n_eq] using hb) hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro K hK
    exact one i.A.V i.A.Q i.hdim i.hpos i.hneg i.R i.R_one i.X i.Y i.hX i.hY L _
      ((filter_subset ..).trans mask) ⟨K,(core K hK).1,fun z hz ↦
        ⟨(mem_filter.mp hz).2,scene.testDim _ (mem_product.mp (ends (mem_filter.mp hz).1)).1⟩⟩
  · change (T.card : ℝ) ≤ (t:ℝ) * price (d-e) d i.R ε
    suffices (T.card:ℝ) ≤ t * price (d-e) (d-0) i.R ε by simpa only [Nat.sub_zero] using this
    apply small_column_bill i.A.Q he i.R_one hε.le i.X i.Y i.hY T ((filter_subset ..).trans mask)
    intro v _
    by_cases hv : v ∈ blue
    · let v' : blue := ⟨v,hv⟩
      apply (card_le_card (t := residual B v (blueRow v') Ks) ?_).trans (low v')
      intro u hu
      obtain ⟨hz,no⟩ := mem_filter.mp (mem_filter.mp hu).2
      exact mem_residual.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (ends hz)).1,hz⟩,
        (mem_flags.mp (mask hz)).2.2.1,no⟩
    · have hempty : i.X.filter (fun u ↦ (u,v) ∈ T) = ∅ := filter_eq_empty_iff.mpr
        (fun _ _ hz ↦ hv (mem_product.mp (ends (mem_filter.mp hz).1)).2)
      simp only [hempty,card_empty,Nat.zero_le]

end Erdos1083.RankFiveRule1
