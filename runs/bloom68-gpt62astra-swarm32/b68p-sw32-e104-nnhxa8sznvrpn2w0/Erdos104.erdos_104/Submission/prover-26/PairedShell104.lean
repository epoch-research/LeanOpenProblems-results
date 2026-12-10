import Submission.PairedTransfer104
import Submission.MultiExchange104
import Submission.StaticShell104

/-! # A finite seed from simultaneous (injective) opposite lenses

Only the static estimate for two injective hub/site correspondences is used. The off-field
hubs in one shell are considered in one finite multiquadratic extension, and a single
permutation moves a positive fraction of them. This is stronger than applying the
rational-or-twin alternative separately at every hub.
-/
namespace Erdos104.PairedTransfer
open Finset Filter Asymptotics ShellSeed RealLens
open Erdos104.TwinTransfer (OccCap)
noncomputable section
variable {K V M : Type*} [Field K] {p : V → Pt K} {old fresh : Finset V}

/-- Removing the marks with an off-field earlier endpoint costs at most two sites for
any single such earlier label, uniformly for each fresh hub. -/
private theorem clean_pred (P : Patch p old fresh M) (F : Subfield K) :
    ∃ E : V → Finset M, ∀ i ∈ fresh, E i ⊆ P.pred i ∧
      (∀ m ∈ E i, Based F (p (P.a m)) ∧ Based F (p (P.b m))) ∧
      (P.pred i).card ≤ (E i).card + 2*(off F p old).card := by
  classical
  let E i := (P.pred i).filter fun m => Based F (p (P.a m)) ∧ Based F (p (P.b m))
  refine ⟨E,fun i hi => ⟨filter_subset ..,fun _ hm => (mem_filter.mp hm).2,?_⟩⟩
  let U := off F p old
  let hit (v : V) := (P.pred i).filter fun m => P.a m = v ∨ P.b m = v
  have hcov : P.pred i ⊆ E i ∪ U.biUnion hit := by
    intro m hm
    obtain ⟨ha,hb⟩ := P.ends i hi m hm
    by_cases h₁ : Based F (p (P.a m))
    · by_cases h₂ : Based F (p (P.b m))
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,h₁,h₂⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_off.mpr ⟨hb,h₂⟩,mem_filter.mpr ⟨hm,Or.inr rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_off.mpr ⟨ha,h₁⟩,mem_filter.mpr ⟨hm,Or.inl rfl⟩⟩)
  have hh (v) (hv : v ∈ U) : (hit v).card ≤ 2 := P.pairCap _ hi _ (mem_off.mp hv).1 _
    (filter_subset ..) (fun _ hm => (mem_filter.mp hm).2)
  calc
    _ ≤ (E i).card + (U.biUnion hit).card := (card_le_card hcov).trans (card_union_le ..)
    _ ≤ (E i).card + ∑ v ∈ U, (hit v).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ (E i).card + ∑ _ ∈ U, 2 := Nat.add_le_add_left (sum_le_sum hh) _
    _ = _ := by simp [U,Nat.mul_comm]

private theorem inc_flip {a b q : Pt K} (ha : Inc a q) (hb : Inc b q) :
    Inc a (flip a b q) ∧ Inc b (flip a b q) := by
  unfold Inc distSq RealLens.flip at *; constructor <;> first | linear_combination ha | linear_combination hb

/-- Finite many-hub bound in a form usable in a radius induction. It exhibits the set of
centers and both injective role correspondences in a single simultaneous paired drawing. -/
theorem shell_exchange [LinearOrder K] [IsStrictOrderedRing K]
    (P : Patch p old fresh M) (F : Subfield K) (D : ℝ) (J : ℕ)
    (rich : ∀ i ∈ fresh, i ∉ P.bad → D ≤ (P.pred i).card)
    (room : 2*((off F p old).card:ℝ)+2 < D) (hI : Function.Injective p) (hdis : Disjoint old fresh)
    (hocc : OccCap J P) :
    ∃ (C Q : Finset (Pt K)) (f : Pt K → Pt K), C ⊆ fresh.image p ∧ Set.InjOn f C ∧ Set.InjOn f Q ∧
      (∀ q ∈ Q, PairedWitness (old.image p) (old.image p) C f f q) ∧
      ((off F p fresh).card : ℝ) ≤ P.bad.card + 2*J*Q.card / (D-2*(off F p old).card-2) := by
  classical
  let U := off F p old
  let G := off F p fresh \ P.bad
  have hG {i} (hi : i ∈ G) : i ∈ fresh ∧ ¬Based F (p i) ∧ i ∉ P.bad := by
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
    exact ⟨(mem_off.mp hin).1,(mem_off.mp hin).2,hout⟩
  let l := D-2*(U.card:ℝ)-2
  have hl : 0 < l := by change 0 < D-2*((off F p old).card:ℝ)-2; linarith
  obtain ⟨E,he⟩ := clean_pred P F
  have he' (i) (hi : i ∈ G) : l+2 ≤ (E i).card := by
    have hpred := rich i (hG hi).1 (hG hi).2.2
    have hm : ((P.pred i).card : ℝ) ≤ (E i).card + 2*(U.card:ℝ) := by exact_mod_cast (he i (hG hi).1).2.2
    dsimp [l]; linarith
  obtain ⟨L,hfin,hgal,_,g,hh,hmarks⟩ := MultiExchange.many_moved_galois F G p E
    (p ∘ P.a) (p ∘ P.b) P.q (fun _ hi => (hG hi).2.1)
    (fun i hi => by exact_mod_cast lt_of_lt_of_le (by linarith : (2:ℝ)<l+2) (he' i hi))
    (fun i hi => (he i (hG hi).1).2.1)
    (fun i hi m hm => P.proper _ (hG hi).1 _ ((he _ (hG hi).1).1 hm))
    (fun i hi m hm => P.incs _ (hG hi).1 _ ((he _ (hG hi).1).1 hm))
    (fun i hi => (P.inj i (hG hi).1).mono (he _ (hG hi).1).1)
  let f := MultiExchange.pointPerm L g
  let H := G.filter fun i => f (p i) ≠ p i
  change G.card ≤ 2*H.card at hh
  have hHG : H ⊆ G := filter_subset ..
  have hH {i} (hi : i ∈ H) : i ∈ fresh := (hG (hHG hi)).1
  change ∀ i∈H, ∃ Z ⊆ E i, (E i).card ≤ Z.card+2 ∧
    ∀ m ∈ Z, f (P.q m) = flip (p (P.a m)) (p (P.b m)) (P.q m) ∧ f (P.q m) ≠ P.q m ∧ Inc (f (P.q m)) (f (p i)) at hmarks
  choose! Z hZE hcZ hZ using hmarks
  let T := H.sigma Z
  let q (v : Σ _ : V, M) := P.q v.2
  let Q := T.image q
  let C := H.image p
  have hsub : T ⊆ fresh.sigma P.pred := by
    intro v hv
    obtain ⟨hi,hm⟩ := mem_sigma.mp hv
    exact mem_sigma.mpr ⟨hH hi,(he _ (hH hi)).1 (hZE _ hi hm)⟩
  have hload : T.card ≤ J * Q.card := by
    apply card_le_mul_card_image_of_maps_to (s := T) (t := Q) (f := q) (fun v hv => mem_image_of_mem _ hv) J
    intro z _
    refine (card_le_card ?_).trans (hocc z)
    intro v hv
    simp only [mem_filter] at hv ⊢; exact ⟨hsub hv.1,hv.2⟩
  refine ⟨C,Q,f,image_subset_image (fun _ hi => hH hi),f.injective.injOn,f.injective.injOn,?_,?_⟩
  · intro z hz
    obtain ⟨⟨i,m⟩,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,hm⟩ := mem_sigma.mp hv
    have hm' := (he i (hH hi)).1 (hZE i hi hm)
    obtain ⟨ha,hb⟩ := P.ends _ (hH hi) _ hm'
    obtain ⟨haq,hbq,hqc⟩ := P.incs _ (hH hi) _ hm'
    have hdif {j} (hj : j ∈ old) : p j ≠ p i := fun h => disjoint_left.mp hdis (hI h ▸ hj) (hH hi)
    obtain ⟨hflip,hneq,hr⟩ := hZ i hi m hm
    have hinc : Inc (p (P.a m)) (f (P.q m)) ∧ Inc (p (P.b m)) (f (P.q m)) :=
      hflip.symm ▸ inc_flip haq hbq
    exact ⟨_,mem_image_of_mem p ha,_,mem_image_of_mem p hb,_,mem_image_of_mem p hi,P.proper _ (hH hi) _ hm',
      hdif ha,hdif hb,(mem_filter.mp hi).2,hneq,haq,hbq,hqc,hinc.1,hinc.2,hr⟩
  · have ht : (H.card : ℝ)*l ≤ T.card := by
      calc (H.card:ℝ)*l = ∑ _∈H,l := by simp
        _ ≤ ∑ i∈H, ((Z i).card:ℝ) := by
          apply sum_le_sum; intro i hi
          have h := he' i (hHG hi)
          have hh : ((E i).card : ℝ) ≤ (Z i).card+2 := by exact_mod_cast hcZ i hi
          linarith
        _ = _ := by simp [T,card_sigma]
    have hld : ((T.card : ℝ)) ≤ J*(Q.card : ℝ) := by exact_mod_cast hload
    have hG' : (G.card:ℝ) ≤ 2*H.card := by exact_mod_cast hh
    have hquota : (G.card:ℝ) ≤ 2*J*Q.card/l := (le_div_iff₀ hl).2 <|
      (mul_le_mul_of_nonneg_right hG' hl.le).trans (by linarith [ht.trans hld])
    have hcov : off F p fresh ⊆ P.bad ∪ G := by
      intro i hi; by_cases hh : i ∈ P.bad
      · exact mem_union_left _ hh
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hh⟩)
    have ht : ((off F p fresh).card:ℝ) ≤ P.bad.card + G.card := by
      exact_mod_cast (card_le_card hcov).trans (card_union_le ..)
    change ((off F p fresh).card:ℝ) ≤ P.bad.card + 2*J*Q.card/l
    linarith

/-- Abstract geometric-scale bootstrap: sublinear increments whenever the old unresolved
set is small install one seed for the whole tail. The condition is uniform in `F`. -/
private theorem of_increment [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq V] (r κ : ℝ) (hr : 1 < r) (hκ : 0 < κ)
    (p : V → Pt K) (S : ℕ → Finset V)
    (step : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ F : Subfield K,
      ((off F p (S n)).card : ℝ) ≤ κ*r^n/8 →
        ((off F p (S (n+1))).card : ℝ) ≤ (off F p (S n)).card + ε*r^n) :
    ∃ n₀ : ℕ, (fun n => ((off (seedField p (S n₀)) p (S n)).card : ℝ)) =o[atTop] (fun n => r^n) := by
  classical
  have hrr : 0 < r := zero_lt_one.trans hr
  have lim := tendsto_pow_atTop_atTop_of_one_lt hr
  let U (F : Subfield K) (n : ℕ) : ℝ := (off F p (S n)).card
  obtain ⟨n₀,hstep⟩ := eventually_atTop.1 (step ((r-1)*κ/8) (by positivity))
  let F := seedField p (S n₀)
  have hz : U F n₀ = 0 := by
    have base {i} (hi : i ∈ S n₀) : Based F (p i) :=
      ⟨Subfield.subset_closure (mem_union_left _ (mem_image_of_mem _ hi)),
       Subfield.subset_closure (mem_union_right _ (mem_image_of_mem _ hi))⟩
    have he : off F p (S n₀) = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      (mem_off.mp hi).2 (base (mem_off.mp hi).1)
    simp [U,he]
  have keep (n : ℕ) (hn : n₀ ≤ n) : U F n ≤ κ*r^n/8 := by
    induction n, hn using Nat.le_induction with
    | base => rw [hz]; positivity
    | succ k hk ih =>
      have hh : U F (k+1) ≤ U F k+ ((r-1)*κ/8)*r^k := hstep k hk F ih
      rw [pow_succ]; linarith
  refine ⟨n₀,isLittleO_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨n₁,h₁⟩ := eventually_atTop.1 (step (ε*(r-1)/2) (by positivity))
  let j := max n₀ n₁
  have hm (n : ℕ) (hn : j ≤ n) : U F n ≤ U F j + ε/2*r^n := by
    induction n, hn using Nat.le_induction with
    | base => linarith [show 0 ≤ ε/2*r^j by positivity]
    | succ k hk ih =>
      have hh : U F (k+1) ≤ U F k + (ε*(r-1)/2)*r^k :=
        h₁ k (le_trans (le_max_right _ _) hk) F (keep k (le_trans (le_max_left _ _) hk))
      rw [pow_succ]; linarith
  filter_upwards [eventually_ge_atTop j, lim.eventually_ge_atTop (U F j / (ε/2))] with n hn hfn
  have hf := (div_le_iff₀ (by positivity : 0 < ε/2)).mp hfn
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hrr, abs_of_nonneg (Nat.cast_nonneg (off (seedField p (S n₀)) p (S n)).card : 0 ≤ ((off (seedField p (S n₀)) p (S n)).card:ℝ))]
  change U F n ≤ ε*r^n
  linarith [hm n hn]

/-- The **narrower** static estimate, restricted to injective hub companions and injective
flipped sites, suffices to install a fixed subfield on a cofull set of the true primaries. -/
theorem cofull_of_real_paired {V M : Type*} [DecidableEq V] (static : RealPaired)
    (r κ W : ℝ) (hr : 1 < r) (hκ : 0 < κ) (hW : 0 < W) (J : ℕ) (hJ : 0 < J)
    (p : V → Pt Hyperreal) (S : ℕ → Finset V) (P : ∀ n, Patch p (S n) (S (n+1) \ S n) M)
    (rich : ∀ n, ∀ i ∈ S (n+1) \ S n, i ∉ (P n).bad → κ * r^n ≤ ((P n).pred i).card)
    (fails : (fun n => ((P n).bad.card : ℝ)) =o[atTop] (fun n => r^n))
    (hI : Function.Injective p) (hsize : ∀ᶠ n in atTop,
      ((S n).card : ℝ) ≤ W*r^n ∧ ((S (n+1) \ S n).card : ℝ) ≤ W*r^n)
    (hmult : ∀ n, OccCap J (P n)) :
    ∃ n₀ : ℕ, (fun n => ((off (seedField p (S n₀)) p (S n)).card : ℝ)) =o[atTop] (fun n => r^n) := by
  classical
  let N (n : ℕ) := ⌈W*r^n⌉₊
  have lim := tendsto_pow_atTop_atTop_of_one_lt hr
  have hN : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp (lim.const_mul_atTop hW)
  have hr' := zero_lt_one.trans hr
  have hJ' : 0 < (J:ℝ) := by exact_mod_cast hJ
  apply of_increment r κ hr hκ p S
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge (8*(J:ℝ)*(W+1)^2/(ε*κ))
  have hk' : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have hK := (div_le_iff₀ (mul_pos hε hκ)).mp hk
  have hfails := isLittleO_iff.mp fails (by positivity : 0 < ε/2)
  filter_upwards [hsize,hfails,hN.eventually (static k), lim.eventually_ge_atTop (8/κ)] with n hs hb hreal hn
  intro F hU
  let old := S n
  let fresh := S (n+1) \ S n
  let U : ℝ := (off F p old).card
  change U ≤ κ*r^n/8 at hU
  have hroom := (div_le_iff₀ hκ).mp hn
  have hleft : 0 < κ*r^n-2*U-2 := by linarith
  have hc : κ*r^n/2 ≤ κ*r^n-2*U-2 := by linarith
  obtain ⟨C,Q,f,hC,hiC,hiQ,hq,hcharge⟩ := shell_exchange (P n) F (κ*r^n) J (rich n) (by linarith : 2*U+2 < _) hI
    disjoint_sdiff (hmult n)
  have hbudget : ∀ s : Finset V, (s.card:ℝ) ≤ W*r^n → s.card ≤ N n :=
    fun _ h => Nat.cast_le.mp (h.trans (Nat.le_ceil _))
  have hN' : (N n:ℝ) ≤ (W+1)*r^n := (Nat.ceil_lt_add_one (by positivity : 0 ≤ W*r^n)).le.trans (by
    have := one_le_pow₀ hr.le (n := n); linarith)
  have hO : (old.image p).card ≤ N n := card_image_le.trans (hbudget _ hs.1)
  have hQ := hreal.hyperreal (old.image p) (old.image p) C Q hO hO
    ((card_le_card hC).trans (card_image_le.trans (hbudget _ hs.2))) f f hiC hiQ hq
  have hkQ : (k:ℝ)*(Q.card:ℝ) ≤ (W+1)^2*(r^n)^2 := calc
    _ ≤ (N n:ℝ)^2 := by exact_mod_cast hQ
    _ ≤ ((W+1)*r^n)^2 := by gcongr
    _ = _ := by ring
  have hNQ : 2*(J:ℝ)*Q.card ≤ ε*r^n/2*(κ*r^n/2) := by
    apply (mul_le_mul_iff_right₀ hk').mp
    calc (k:ℝ)*(2*J*Q.card) = 2*J*((k:ℝ)*Q.card) := by ring
      _ ≤ 2*J*((W+1)^2*(r^n)^2) := by gcongr
      _ = (8*J*(W+1)^2)*((r^n)^2/4) := by ring
      _ ≤ ((k:ℝ)*(ε*κ))*((r^n)^2/4) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by ring
  have hqo : 2*(J:ℝ)*Q.card/(κ*r^n-2*U-2) ≤ ε/2*r^n := by
    apply (div_le_iff₀ hleft).mpr
    calc _ ≤ ε*r^n/2*(κ*r^n/2) := hNQ
      _ ≤ ε*r^n/2*(κ*r^n-2*U-2) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  have hcover : off F p (S (n+1)) ⊆ off F p old ∪ off F p fresh := by
    intro i hi
    obtain ⟨hs,hn⟩ := mem_off.mp hi
    by_cases ho : i ∈ old
    · exact mem_union_left _ (mem_off.mpr ⟨ho,hn⟩)
    · exact mem_union_right _ (mem_off.mpr ⟨mem_sdiff.mpr ⟨hs,ho⟩,hn⟩)
  have hh : ((off F p (S (n+1))).card:ℝ) ≤ U + (off F p fresh).card := by
    dsimp only [U]; exact_mod_cast (card_le_card hcover).trans (card_union_le ..)
  simp only [Real.norm_eq_abs,abs_pow,abs_of_pos hr',abs_of_nonneg (Nat.cast_nonneg (P n).bad.card : 0 ≤ ((P n).bad.card:ℝ))] at hb
  change ((off F p fresh).card:ℝ) ≤ (P n).bad.card+2*J*Q.card/(κ*r^n-2*U-2) at hcharge
  change ((off F p (S (n+1))).card:ℝ) ≤ U + ε*r^n
  linarith

end
end Erdos104.PairedTransfer
