import Submission.Global184Graph
import Submission.Cores184

/-! # Local retirement certificates for the weighted reduction

Only stars at vertices of the Pósa set need be wholly deleted. A certificate
may spend additional edges, provided its pieces partition exactly the batch.
The sparse and dense rules below are uniform in the ambient vertex type.
-/

namespace EG184.Global

universe u
variable {V : Type*} {E : Finset (Sym2 V)} {S : Finset V} {B : ℝ}

/-- Remove `F` at a cost charged to `R`, clearing all original neighbors there. -/
def Retires (E : Finset (Sym2 V)) (S : Finset V) (B : ℝ) : Prop :=
  ∃ (R : Finset V) (F : Finset (Sym2 V)), R ⊆ S ∧ S.card ≤ 3 * R.card ∧ F ⊆ E ∧
    bound F (B * R.card) ∧ ∀ v ∈ R, ∀ w ∈ adj E v, s(v,w) ∈ F

/-- The only local input that depends on the class of graphs. -/
def HighRule (E : Finset (Sym2 V)) (B : ℝ) : Prop := ∀ S : Finset V, S.Nonempty →
  (closed E S).card ≤ 3 * S.card → S.card ≤ 2 * (high E S).card → Retires E S B

theorem leaf_retirement (hE : proper E) {v : V} (hv : (adj E v).card = 1) (hB : 1 ≤ B) :
    Retires E {v} B := by
  classical
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hv
  have he := (mem_adj_iff hE).mp (show w ∈ adj E v by simp [hw])
  refine ⟨{v},{s(v,w)},Finset.Subset.rfl,by simp,Finset.singleton_subset_iff.mpr he,?_,?_⟩
  · apply bound_mono (bound_singles _)
    simpa using hB
  · intro x hx y hy
    obtain rfl := Finset.mem_singleton.mp hx
    obtain rfl := Finset.mem_singleton.mp (hw ▸ hy)
    simp

/-- At bounded order, spend the whole induced edge set as single edges.
Crucially, the original stars on `S` are internal to the closed neighborhood. -/
private theorem bounded_retirement (hE : proper E) (hsize : (closed E S).card ≤ 3 * S.card)
    {n : ℕ} (hq : (closed E S).card ≤ n) (hB : 3 * (n : ℝ) ≤ B) : Retires E S B := by
  classical
  let W := closed E S
  let I := inside E W
  have hc : I.card ≤ W.card ^ 2 := calc
    _ ≤ W.sym2.card := Finset.card_le_card fun _ he => Finset.mem_sym2_iff.mpr (Finset.mem_filter.mp he).2
    _ ≤ (W ×ˢ W).card := by rw [Finset.sym2_eq_image]; exact Finset.card_image_le
    _ = W.card ^ 2 := by rw [Finset.card_product, pow_two]
  have hnum : I.card ≤ 3 * n * S.card := calc
    _ ≤ W.card * W.card := by simpa only [pow_two] using hc
    _ ≤ n * (3 * S.card) := Nat.mul_le_mul hq hsize
    _ = _ := by ring
  refine ⟨S,I,Finset.Subset.rfl,by omega,Finset.filter_subset ..,?_,fun _ hv _ hw => star_inside hE hv hw⟩
  apply bound_mono (bound_singles I)
  exact (show (I.card : ℝ) ≤ 3 * (n : ℝ) * S.card by exact_mod_cast hnum).trans
    (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))

/-- Count high-degree incidences *in the neighborhood*: every edge has at most
 two ends, and for each high vertex every original neighbor contributes. -/
private theorem high_mass (hE : proper E) (S : Finset V) :
    ((high E S).card : ℝ) * ((closed E S).card : ℝ) ^ highExp ≤
      ((inside E (closed E S)).card : ℝ) * 2 := by
  classical
  let H := high E S
  let I := inside E (closed E S)
  let inc (v : V) (e : Sym2 V) := v ∈ e
  have lo (v : V) (hv : v ∈ H) : ((closed E S).card : ℝ) ^ highExp ≤
      ((I.bipartiteAbove inc v).card : ℝ) := by
    obtain ⟨hvs,hd⟩ := Finset.mem_filter.mp hv
    apply hd.trans
    have hh : (adj E v).card ≤ (I.bipartiteAbove inc v).card := by
      apply Finset.card_le_card_of_injOn (fun w : V => s(v,w)) ?_ (fun _ _ _ _ h => Sym2.congr_right.mp h)
      exact fun w hw => (Finset.mem_bipartiteAbove inc).mpr ⟨star_inside hE hvs hw,Sym2.mem_mk_left _ _⟩
    exact_mod_cast hh
  have hi (e : Sym2 V) (_ : e ∈ I) : ((H.bipartiteBelow inc e).card : ℝ) ≤ 2 := by
    have hsub : H.bipartiteBelow inc e ⊆ e.toFinset := fun _ hv =>
      Sym2.mem_toFinset.mpr ((Finset.mem_bipartiteBelow inc).mp hv).2
    have hp : e.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
    exact_mod_cast (Finset.card_le_card hsub).trans hp
  simpa only [nsmul_eq_mul] using Finset.card_nsmul_le_card_nsmul inc lo hi

private noncomputable abbrev gap : ℝ := 1 + highExp - (2 - 1/128)

private theorem sparse_threshold : ∃ n : ℕ, ∀ m : ℕ, n ≤ m → 12289 ≤ (m : ℝ) ^ gap := by
  apply Filter.eventually_atTop.mp
  exact ((tendsto_rpow_atTop (by norm_num [gap, highExp] : 0 < gap)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 12289

/-- High case for a hereditary sparse graph. At large `q` it would give
`q^(1+.9999) ≤ 12288 q^(2-1/128)`, contradicting the positive exponent gap. -/
theorem sparse_high_rule : ∃ B : ℝ, 3 ≤ B ∧ ∀ {V : Type u} (E : Finset (Sym2 V)),
    proper E → sparse E → HighRule E B := by
  classical
  obtain ⟨n,hn⟩ := sparse_threshold
  refine ⟨max 3 (3 * (n : ℝ)),le_max_left ..,?_⟩
  intro V E hE hSp S hSne hsize hhalf
  apply bounded_retirement hE hsize (n := n) ?_ (le_max_right ..)
  by_contra! hlarge
  let q : ℝ := (closed E S).card
  have hp : 0 < q := Nat.cast_pos.mpr (Finset.card_pos.mpr (hSne.mono (subset_closed E S)))
  have hcount : q ≤ 6 * (high E S).card := by
    dsimp [q]; exact_mod_cast (show (closed E S).card ≤ 6 * (high E S).card by omega)
  have hmass := high_mass hE S
  have hs := hSp (closed E S)
  change ((high E S).card : ℝ) * q ^ highExp ≤ _ at hmass
  change _ ≤ 1024 * q ^ (2 - 1/128 : ℝ) at hs
  have hbound : q ^ (1 + highExp) ≤ 12288 * q ^ (2 - 1/128 : ℝ) := by
    rw [Real.rpow_add hp, Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hp.le highExp), hmass, hs]
  have hgap : 12289 ≤ q ^ gap := hn _ hlarge.le
  have hprod := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hp.le (2 - 1/128 : ℝ))
  rw [← Real.rpow_add hp, show gap + (2 - 1/128) = 1 + highExp by dsimp [gap]; ring] at hprod
  linarith only [hbound, hprod, Real.rpow_pos_of_pos hp (2 - 1/128 : ℝ)]

/-- High case with the dense partition oracle. Localize in `inside E W`, not in
`E`; a core vertex in `S` nevertheless loses its *full original star*. -/
theorem dense_high_rule (K : ℝ) (hK : 0 ≤ K) : ∃ B : ℝ, 3 ≤ B ∧
    ∀ {V : Type u} (E : Finset (Sym2 V)), proper E → DenseBound V K → HighRule E B := by
  classical
  obtain ⟨n,hn⟩ := high_degree_localization.{u}
  let B : ℝ := max (max 3 (3 * (n : ℝ))) (9*K)
  have hBn : 3 * (n : ℝ) ≤ B := (le_max_right ..).trans (le_max_left ..)
  have hBK : 9*K ≤ B := le_max_right ..
  refine ⟨B,(le_max_left ..).trans (le_max_left ..),?_⟩
  intro V E hE dense S _ hsize hhalf
  let W := closed E S
  by_cases hq : n ≤ W.card
  swap
  · exact bounded_retirement hE hsize (le_of_not_ge hq) hBn
  let I := inside E W
  let H := high E S
  have hIE : I ⊆ E := Finset.filter_subset ..
  have hI := proper_sub hE hIE
  have hIW : supported I W := fun _ he => (Finset.mem_filter.mp he).2
  obtain ⟨A,hdis,hgood,hcount,_,hmiss⟩ := hn I W hI hIW hq
  let C := A.biUnion id
  let R := H ∩ C
  let F := incident I C
  have hRS : R ⊆ S := fun _ hv => (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).1
  have hmissing : H \ C ⊆ (W.filter (fun v => (W.card : ℝ) ^ highExp ≤ ((adj I v).card : ℝ))) \ C := by
    intro v hv
    obtain ⟨hvh,hvc⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvs,hd⟩ := Finset.mem_filter.mp hvh
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨subset_closed _ _ hvs,?_⟩,hvc⟩
    exact (adj_inside_closed hE hvs).symm ▸ hd
  have hm : ((H \ C).card : ℝ) ≤ W.card / 100 :=
    (Nat.cast_le.mpr (Finset.card_le_card hmissing)).trans hmiss
  have hret : S.card ≤ 3 * R.card := by
    have hh : (S.card : ℝ) ≤ 2 * H.card := by exact_mod_cast hhalf
    have hw : (W.card : ℝ) ≤ 3 * S.card := by exact_mod_cast hsize
    have hc : ((H \ C).card : ℝ) + R.card = H.card := by exact_mod_cast Finset.card_sdiff_add_card_inter H C
    exact_mod_cast (show (S.card : ℝ) ≤ 3 * R.card by linarith only [hh,hw,hc,hm])
  have hw : (W.card : ℝ) ≤ 9 * R.card := by
    change W.card ≤ 3 * S.card at hsize
    exact_mod_cast (show W.card ≤ 9 * R.card by omega)
  have hcost : K * (W.card : ℝ) ≤ B * R.card := calc
    _ ≤ K * (9 * R.card) := mul_le_mul_of_nonneg_left hw hK
    _ = (9*K)*R.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBK (Nat.cast_nonneg _)
  refine ⟨R,F,hRS,hret,(Finset.filter_subset ..).trans hIE,
    bound_mono (dense I W A hI hIW hdis hgood hcount) hcost,?_⟩
  intro v hv w hw
  exact Finset.mem_filter.mpr ⟨star_inside hE (hRS hv) hw,⟨v,Sym2.mem_mk_left _ _,(Finset.mem_inter.mp hv).2⟩⟩

end EG184.Global
