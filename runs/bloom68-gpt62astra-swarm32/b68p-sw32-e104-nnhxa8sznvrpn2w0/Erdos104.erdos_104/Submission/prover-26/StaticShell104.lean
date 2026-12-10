import Submission.TwinTransfer104
import Submission.ShellSeed104

/-! # Shell bound from an asymptotic estimate on static real twins

A `Patch` only has within-hub uniqueness. The additional hypothesis `OccCap J P` bounds
the number of owners and predecessor occurrences of any one true center over the entire shell.
This is needed when applying a bound on distinct centers to a sum over hubs.
-/
namespace Erdos104.TwinTransfer
open RealLens ShellSeed Filter Finset Asymptotics
noncomputable section

variable {K V M : Type*} [Field K] {p : V → Pt K} {old fresh : Finset V}

open scoped Classical in
/-- Upper bound on the number of actual target/mark occurrences of any center. -/
def OccCap (J : ℕ) (P : Patch p old fresh M) : Prop :=
  ∀ z : Pt K, ((fresh.sigma P.pred).filter (fun v => P.q v.2 = z)).card ≤ J

open scoped Classical in
/-- It suffices to have at most `J` distinct possible target owners of any one site:
within an owner the patch's own center map is already injective. -/
theorem occCap_of_owners (J : ℕ) (P : Patch p old fresh M)
    (h : ∀ z, (fresh.filter fun i => ∃ m ∈ P.pred i, P.q m = z).card ≤ J) : OccCap J P := by
  intro z
  refine (card_le_card_of_injOn Sigma.fst (t := fresh.filter fun i => ∃ m ∈ P.pred i, P.q m = z) ?_ ?_).trans (h z)
  · rintro ⟨i,m⟩ hm
    have hh := mem_sigma.mp (mem_filter.mp hm).1
    exact mem_filter.mpr ⟨hh.1,m,hh.2,(mem_filter.mp hm).2⟩
  · rintro ⟨i,m⟩ hm ⟨i',m'⟩ hm' h
    dsimp at h; subst i'
    have hi := mem_sigma.mp (mem_filter.mp hm).1
    have hi' := mem_sigma.mp (mem_filter.mp hm').1
    have ha := P.inj i hi.1 hi.2 hi'.2 ((mem_filter.mp hm).2.trans (mem_filter.mp hm').2.symm)
    exact congrArg (Sigma.mk i) ha

open scoped Classical in
/-- Static bound applied to one radial shell, including repeated occurrences of each site.
`d` is any choice of companion per fresh primary, not a single global Galois conjugation. -/
theorem compat_bound (P : Patch p old fresh M) {k n J : ℕ} (H : Bound K k n)
    (hI : Set.InjOn p (old ∪ fresh : Finset V)) (hD : Disjoint old fresh)
    (hocc : OccCap J P) (ho : old.card ≤ n) (hf : fresh.card ≤ n) (d : V → Pt K) :
    k * (∑ i ∈ fresh, (P.compat i (d i)).card) ≤ J * n^2 := by
  classical
  let T := fresh.sigma fun i => P.compat i (d i)
  let q (v : Σ _ : V, M) := P.q v.2
  let Q := T.image q
  let A := old.image p
  let C := fresh.image p
  have hTi : T ⊆ fresh.sigma P.pred := sigma_mono Subset.rfl (fun _ => filter_subset ..)
  have hload : T.card ≤ J * Q.card := by
    apply card_le_mul_card_image_of_maps_to (s := T) (t := Q) (f := q) (fun v hv => mem_image_of_mem _ hv) J
    exact fun z _ => (card_le_card (filter_subset_filter _ hTi)).trans (hocc z)
  let e := fun i : fresh => p i
  have hei : Function.Injective e := fun _ _ he => Subtype.ext <| hI (mem_union_right _ (Subtype.property _))
    (mem_union_right _ (Subtype.property _)) he
  let g := Function.extend e (fun i : fresh => d i) 0
  have hg (i) (hi : i ∈ fresh) : g (p i) = d i := hei.extend_apply _ _ ⟨i,hi⟩
  have hQ : ∀ z ∈ Q, Witness A A C g z := by
    intro z hz
    obtain ⟨⟨i,m⟩,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,hm⟩ := mem_sigma.mp hv
    obtain ⟨hpred,hne,htwin⟩ := Patch.mem_compat.mp hm
    obtain ⟨ha,hb⟩ := P.ends i hi m hpred
    obtain ⟨haq,hbq,hqc⟩ := P.incs i hi m hpred
    have hdif {j} (hj : j ∈ old) : p j ≠ p i := by
      intro he
      have hi' := hI (mem_union_left _ hj) (mem_union_right _ hi) he
      exact disjoint_left.mp hD (hi' ▸ hj) hi
    refine ⟨p (P.a m),mem_image_of_mem p ha,p (P.b m),mem_image_of_mem p hb,p i,mem_image_of_mem p hi,
      P.proper i hi m hpred,hdif ha,hdif hb,by rwa [hg i hi],haq,hbq,hqc,?_⟩
    rwa [hg i hi]
  have hle := H A A C Q (card_image_le.trans ho) (card_image_le.trans ho) (card_image_le.trans hf) g hQ
  rw [←card_sigma]; change k*T.card ≤ _
  calc k*T.card ≤ k*(J*Q.card) := Nat.mul_le_mul_left _ hload
    _ = J*(k*Q.card) := by ring
    _ ≤ J*n^2 := Nat.mul_le_mul_left _ hle

private def compatCount (P : Patch p old fresh M) (d : V → Pt K) : ℕ :=
  ∑ i ∈ fresh, (P.compat i (d i)).card

private theorem bounded_compatCount (P : Patch p old fresh M) : BddAbove (Set.range (compatCount P)) := by
  classical
  refine ⟨∑ i ∈ fresh, (P.pred i).card,?_⟩
  rintro _ ⟨d,rfl⟩
  exact sum_le_sum (fun _ _ => card_filter_le ..)

/-- Canonical attained maximum for all `d` on a finite shell. -/
def shellMax (P : Patch p old fresh M) : ℕ := sSup (Set.range (compatCount P))

theorem le_shellMax (P : Patch p old fresh M) (d : V → Pt K) :
    (∑ i ∈ fresh, (P.compat i (d i)).card) ≤ shellMax P :=
  le_csSup (bounded_compatCount P) (Set.mem_range_self d)

open scoped Classical in
theorem shellMax_bound (P : Patch p old fresh M) {k n J : ℕ} (H : Bound K k n)
    (hI : Set.InjOn p (old ∪ fresh : Finset V)) (hD : Disjoint old fresh)
    (hocc : OccCap J P) (ho : old.card ≤ n) (hf : fresh.card ≤ n) :
    k * shellMax P ≤ J * n^2 := by
  obtain ⟨d,hd⟩ := Nat.sSup_mem (Set.range_nonempty (compatCount P)) (bounded_compatCount P)
  change compatCount P d = shellMax P at hd
  rw [← hd]; exact compat_bound P H hI hD hocc ho hf d

open scoped Classical in
/-- The real estimate suffices uniformly in the choice of any sequence of finite
hyperreal witness sets. Multiplicity is `J` and the radius/box growth constant is `W`. -/
theorem shellMax_littleO (static : RealStatic) {r W : ℝ} (hr : 1 < r) (hW : 0 < W)
    {p : V → Pt Hyperreal} (s t : ℕ → Finset V) (P : ∀ n, Patch p (s n) (t n) M)
    (hdis : ∀ n, Disjoint (s n) (t n)) (hI : ∀ n, Set.InjOn p (s n ∪ t n : Finset V))
    (hsize : ∀ᶠ n in atTop, ((s n).card : ℝ) ≤ W*r^n ∧ ((t n).card : ℝ) ≤ W*r^n)
    (J : ℕ) (hJ : 0 < J) (hmult : ∀ n, OccCap J (P n)) :
    (fun n => (shellMax (P n) : ℝ)) =o[atTop] (fun n => (r^n)^2) := by
  let N (n : ℕ) := ⌈W*r^n⌉₊
  have hN : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hW)
  have hr' := zero_lt_one.trans hr
  have hpW : 0 < (J : ℝ) * (W+1)^2 := by positivity
  apply isLittleO_iff_nat_mul_le.mpr
  intro k
  obtain ⟨K, hK⟩ := exists_nat_ge ((k : ℝ) * (J : ℝ) * (W+1)^2)
  filter_upwards [hsize, hN.eventually (static K)] with n hs hreal
  have hnr : W*r^n ≤ (N n : ℝ) := Nat.le_ceil _
  have H := shellMax_bound (P n) hreal.hyperreal (hI n) (hdis n) (hmult n)
    (Nat.cast_le.mp (hs.1.trans hnr)) (Nat.cast_le.mp (hs.2.trans hnr))
  have hnr' : (N n : ℝ) ≤ (W+1)*r^n := (Nat.ceil_lt_add_one (by positivity : 0 ≤ W*r^n)).le.trans (by
    have := one_le_pow₀ hr.le (n := n); linarith)
  have hr2 := pow_nonneg (le_of_lt hr') n
  simp only [Real.norm_eq_abs,abs_pow,abs_of_pos hr',abs_of_nonneg (Nat.cast_nonneg (shellMax (P n)) : 0 ≤ (shellMax (P n) : ℝ))]
  apply (mul_le_mul_iff_right₀ hpW).mp
  calc (J:ℝ)*(W+1)^2*((k:ℝ)*(shellMax (P n) : ℝ)) = ((k:ℝ)*J*(W+1)^2)*(shellMax (P n) : ℝ) := by ring
    _ ≤ (K:ℝ)*(shellMax (P n):ℝ) := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
    _ ≤ (J:ℝ)*(N n:ℝ)^2 := by exact_mod_cast H
    _ ≤ (J:ℝ)*((W+1)*r^n)^2 := by gcongr
    _ = _ := by ring

/-- Static real twin sparseness installs a single cofull finite seed field for actual
hyperreal predecessor patches. No transfer principle is an extra hypothesis. -/
theorem cofull_of_real_static {V M : Type*} [DecidableEq V] (static : RealStatic)
    (r κ W : ℝ) (hr : 1 < r) (hκ : 0 < κ) (hW : 0 < W) (J : ℕ) (hJ : 0 < J)
    (p : V → Pt Hyperreal) (S : ℕ → Finset V) (P : ∀ n, Patch p (S n) (S (n+1) \ S n) M)
    (rich : ∀ n, ∀ i ∈ S (n+1) \ S n, i ∉ (P n).bad → κ * r^n ≤ ((P n).pred i).card)
    (fails : (fun n => ((P n).bad.card : ℝ)) =o[atTop] (fun n => r^n))
    (hI : Function.Injective p) (hsize : ∀ᶠ n in atTop,
      ((S n).card : ℝ) ≤ W*r^n ∧ ((S (n+1) \ S n).card : ℝ) ≤ W*r^n)
    (hmult : ∀ n, OccCap J (P n)) :
    ∃ n₀ : ℕ, (fun n => ((off (seedField p (S n₀)) p (S n)).card : ℝ)) =o[atTop] (fun n => r^n) := by
  apply cofull_seed r κ hr hκ p S P rich fails (fun n => (shellMax (P n) : ℝ))
  · exact shellMax_littleO static hr hW S (fun n => S (n+1) \ S n) P (fun _ => disjoint_sdiff)
      (fun _ => hI.injOn) hsize J hJ hmult
  · intro n d; exact_mod_cast le_shellMax (P n) d

end
end Erdos104.TwinTransfer
