import Submission.Counting
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Colex

/-! # Partial results and conditional criteria for Erdős problem 104
It proves the pair bound, exact-three thinning estimate, a conditional counterexample criterion,
and an explicit lower bound using dyadically separated unit vectors. -/

open scoped EuclideanGeometry
open EuclideanGeometry
namespace Audit104
abbrev rich (P : Finset ℝ²) (k : ℕ) := {s : Sphere ℝ² | s.radius = 1 ∧ k ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}
noncomputable def pts (P : Finset ℝ²) (s : Sphere ℝ²) : Finset ℝ² := by classical exact P.filter (· ∈ s)
lemma mem_pts {P : Finset ℝ²} {s : Sphere ℝ²} {p : ℝ²} : p ∈ pts P s ↔ p ∈ P ∧ p ∈ s := by classical simp [pts]
lemma pts_sub (P : Finset ℝ²) (s : Sphere ℝ²) : pts P s ⊆ P := fun _ h => (mem_pts.mp h).1
lemma pts_card (P : Finset ℝ²) (s : Sphere ℝ²) : (pts P s).card = {p ∈ (P : Set ℝ²) | p ∈ s}.ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext; exact mem_pts
lemma rich_finite (P : Finset ℝ²) (k : ℕ) (hk : 3 ≤ k) : (rich P k).Finite := by
  classical
  apply Set.Finite.of_injOn (f := pts P) (t := ↑P.powerset) _ _ (Finset.finite_toSet _)
  · intro s _; exact Finset.mem_powerset.mpr (pts_sub _ _)
  · intro s hs t _ h
    by_contra hne
    have hn : 2 < (pts P s).card := by rw [pts_card]; exact hk.trans hs.2
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hn
    have g (p : ℝ²) (hp : p ∈ pts P s) : p ∈ t := (mem_pts.mp (h ▸ hp : p ∈ pts P t)).2
    obtain he|he := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (Fact.out : Module.finrank ℝ ℝ² = 2) hne hab (mem_pts.mp ha).2 (mem_pts.mp hb).2 (mem_pts.mp hc).2 (g _ ha) (g _ hb) (g _ hc)
    · exact hac he.symm
    · exact hbc he.symm
lemma unit_pair_of_three {a b : ℝ²} (hab : a ≠ b) {s t w : Sphere ℝ²}
    (hs : s.radius = 1) (ht : t.radius = 1) (hw : w.radius = 1) (hst : s ≠ t)
    (ha₁ : a ∈ s) (hb₁ : b ∈ s) (ha₂ : a ∈ t) (hb₂ : b ∈ t) (ha₃ : a ∈ w) (hb₃ : b ∈ w) : w = s ∨ w = t := by
  let U (p : ℝ²) : Sphere ℝ² := ⟨p, 1⟩
  have hU : U a ≠ U b := fun h => hab (congrArg Sphere.center h)
  have hst' : s.center ≠ t.center := fun he => hst (Sphere.ext he (hs.trans ht.symm))
  have g {p : ℝ²} {v : Sphere ℝ²} (h : p ∈ v) (hv : v.radius = 1) : v.center ∈ U p := (mem_sphere'.mp h).trans hv
  have h' := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (Fact.out : Module.finrank ℝ ℝ² = 2) hU hst' (g ha₁ hs) (g ha₂ ht) (g ha₃ hw) (g hb₁ hs) (g hb₂ ht) (g hb₃ hw)
  exact h'.imp (fun he => Sphere.ext he (hw.trans hs.symm)) (fun he => Sphere.ext he (hw.trans ht.symm))
lemma rich_pair_bound (P : Finset ℝ²) (k : ℕ) (hk : 3 ≤ k) : (rich P k).ncard * k.choose 2 ≤ P.card.choose 2 * 2 := by
  classical
  let S := (rich_finite P k hk).toFinset
  let F := P.powersetCard 2
  let R (s : Sphere ℝ²) (x : Finset ℝ²) := x ⊆ pts P s
  have habv (s : Sphere ℝ²) (hs : s ∈ S) : k.choose 2 ≤ (F.bipartiteAbove R s).card := by
    have hr : s ∈ rich P k := by simpa [S] using hs
    have hn : k ≤ (pts P s).card := (pts_card P s).symm ▸ hr.2
    apply (Nat.choose_le_choose 2 hn).trans
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card
    intro x hx; rw [Finset.mem_powersetCard] at hx
    exact (Finset.mem_bipartiteAbove R).mpr ⟨Finset.mem_powersetCard.mpr ⟨hx.1.trans (pts_sub _ _), hx.2⟩, hx.1⟩
  have hblw (x : Finset ℝ²) (hx : x ∈ F) : (S.bipartiteBelow R x).card ≤ 2 := by
    by_contra! hlt
    obtain ⟨s,t,w,hs,ht,hw,hst,hsw,htw⟩ := Finset.two_lt_card_iff.mp hlt
    obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hx).2
    have term {v : Sphere ℝ²} (hv : v ∈ S.bipartiteBelow R x) : v.radius = 1 ∧ a ∈ v ∧ b ∈ v := by
      obtain ⟨hS,hxv⟩ := (Finset.mem_bipartiteBelow R).mp hv
      have hv' : v ∈ rich P k := by simpa [S] using hS
      have h : x ⊆ pts P v := hxv
      exact ⟨hv'.1, (mem_pts.mp (h (by simp [he]))).2, (mem_pts.mp (h (by simp [he]))).2⟩
    obtain ⟨hsr,has,hbs⟩ := term hs
    obtain ⟨htr,hat,hbt⟩ := term ht
    obtain ⟨hwr,haw,hbw⟩ := term hw
    rcases unit_pair_of_three hab hsr htr hwr hst has hbs hat hbt haw hbw with he|he
    · exact hsw he.symm
    · exact htw he.symm
  have h := Finset.card_mul_le_card_mul R habv hblw
  simpa [S,F, Set.ncard_eq_toFinset_card (rich P k) (rich_finite P k hk)] using h
end Audit104


namespace Audit104
noncomputable section

def exactSet (P : Finset ℝ²) : Finset (Sphere ℝ²) := by
  classical exact (rich_finite P 3 (le_refl _)).toFinset.filter fun s => (pts P s).card = 3
lemma mem_exactSet {P : Finset ℝ²} {s : Sphere ℝ²} : s ∈ exactSet P ↔ s.radius = 1 ∧ (pts P s).card = 3 := by
  classical
  simp only [exactSet,Finset.mem_filter, Set.Finite.mem_toFinset, rich, Set.mem_ofPred_eq, ← pts_card]
  exact ⟨fun ⟨hs, h⟩ => ⟨hs.1,h⟩, fun ⟨hs,h⟩ => ⟨⟨hs, h.ge⟩,h⟩⟩
theorem thinning (P : Finset ℝ²) (k B : ℕ) (hk : 3 ≤ k) (hkn : k ≤ P.card)
    (hB : ∀ Q ⊆ P, (exactSet Q).card ≤ B) :
    Audit104.Counting.unitCircleCount P ≤ (rich P (k+1)).ncard + 2^k * B := by
  classical
  let S := (rich_finite P 3 (le_refl _)).toFinset
  let L := S.filter fun s => (pts P s).card ≤ k
  let R (s : Sphere ℝ²) (Q : Finset ℝ²) := (pts Q s).card = 3
  have lift (s : Sphere ℝ²) (hs : s ∈ L) : 2^(P.card-k) ≤ (P.powerset.bipartiteAbove R s).card := by
    obtain ⟨hsS,hsk⟩ : s ∈ S ∧ (pts P s).card ≤ k := Finset.mem_filter.mp hs
    have hsS' : s ∈ rich P 3 := by simpa [S] using hsS
    have hs3 : 3 ≤ (pts P s).card := by rw [pts_card]; exact hsS'.2
    obtain ⟨T,hT,hT3⟩ := Finset.exists_subset_card_eq hs3
    let V := P \ pts P s
    have hT' := hT.trans (pts_sub P s)
    have hV : V.card = P.card - (pts P s).card := Finset.card_sdiff_of_subset (pts_sub _ _)
    have hi : Set.InjOn (fun W : Finset ℝ² => W ∪ T) (↑V.powerset) := by
      apply (Finset.disjoint_injOn_union_left T).mono
      intro W hW
      have hW' : W ⊆ V := Finset.mem_powerset.mp hW
      exact Finset.disjoint_left.mpr (fun p hp h' => (Finset.mem_sdiff.mp (hW' h')).2 (hT hp))
    have hm : Set.MapsTo (fun W : Finset ℝ² => W ∪ T) (↑V.powerset) (↑(P.powerset.bipartiteAbove R s)) := by
      intro W hW
      have hW' : W ⊆ V := Finset.mem_powerset.mp hW
      have hWP : W ⊆ P := hW'.trans (Finset.sdiff_subset)
      apply (Finset.mem_bipartiteAbove R).mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.union_subset hWP hT'), ?_⟩
      have he : pts (W ∪ T) s = T := by
        ext p; rw [mem_pts,Finset.mem_union]
        constructor
        · rintro ⟨hw|ht,hp⟩
          · exact False.elim ((Finset.mem_sdiff.mp (hW' hw)).2 (mem_pts.mpr ⟨hWP hw,hp⟩))
          · exact ht
        · intro ht; exact ⟨Or.inr ht,(mem_pts.mp (hT ht)).2⟩
      exact (congrArg Finset.card he).trans hT3
    have hn : 2^(P.card-k) ≤ V.powerset.card := by
      rw [Finset.card_powerset,hV]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hsk _)
    exact hn.trans (Finset.card_le_card_of_injOn _ hm hi)
  have below (Q : Finset ℝ²) (hQ : Q ∈ P.powerset) : (L.bipartiteBelow R Q).card ≤ B := by
    apply le_trans (Finset.card_le_card ?_) (hB Q (Finset.mem_powerset.mp hQ))
    intro s hs
    obtain ⟨hsL,hq3⟩ := (Finset.mem_bipartiteBelow R).mp hs
    have hsS : s ∈ S := (Finset.mem_filter.mp hsL).1
    have hsr : s ∈ rich P 3 := by simpa [S] using hsS
    exact mem_exactSet.mpr ⟨hsr.1,hq3⟩
  have hle := Finset.card_mul_le_card_mul R lift below
  have he : 2^P.card*B = (2^k*B)*2^(P.card-k) := by
    calc
      _ = 2^(k+(P.card-k))*B := by rw [Nat.add_sub_of_le hkn]
      _ = _ := by rw [pow_add]; ring
  rw [Finset.card_powerset,he] at hle
  have hl : L.card ≤ 2^k*B := Nat.le_of_mul_le_mul_right hle (by positivity)
  let H := (rich_finite P (k+1) (by omega)).toFinset
  have sub : S ⊆ H ∪ L := by
    intro s hs
    apply Finset.mem_union.mpr
    have hsr : s ∈ rich P 3 := by simpa [S] using hs
    by_cases hs' : (pts P s).card ≤ k
    · exact Or.inr (Finset.mem_filter.mpr ⟨hs,hs'⟩)
    · left
      apply (rich_finite P (k+1) (by omega)).mem_toFinset.mpr
      exact ⟨hsr.1, (pts_card P s) ▸ (by omega : k+1 ≤ (pts P s).card)⟩
  have h := (Finset.card_le_card sub).trans ((Finset.card_union_le H L).trans (Nat.add_le_add_left hl _))
  change (rich P 3).ncard ≤ _
  simpa [S,H, ← Set.ncard_eq_toFinset_card] using h
end
end Audit104


namespace Audit104
lemma attained_le_max (P : Finset ℝ²) : Audit104.Counting.unitCircleCount P ≤ Audit104.Counting.maxUnitCircleCount P.card := by
  apply le_csSup (s := Audit104.Counting.possibleUnitCircleCounts P.card) _ ⟨P,rfl,rfl⟩
  use P.card.choose 2 * 2
  rintro _ ⟨Q,hQ,rfl⟩
  have h := rich_pair_bound Q 3 (by decide)
  norm_num [Nat.choose,← hQ] at h ⊢
  change (rich Q 3).ncard ≤ _; omega
lemma disproof_of_witnesses (C D : ℕ) (hC : 0 < C) (hD : 0 < D)
    (h : ∀ m : ℕ, ∃ P : Finset ℝ², m ≤ P.card ∧ P.card ≤ C*m ∧ m^2 ≤ D * Audit104.Counting.unitCircleCount P) :
    ¬ Audit104.Counting.Subquadratic := by
  intro ho
  let A : ℝ := (D : ℝ) * C^2
  have ha : 0 < A := by dsimp [A]; positivity
  have e := (Asymptotics.isLittleO_iff.mp ho) (show 0 < (1:ℝ)/(2*A) by positivity)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp e
  obtain ⟨P,hp1,hp2,hp3⟩ := h (N+1)
  have hz := hN P.card (by omega)
  change ‖(Audit104.Counting.maxUnitCircleCount P.card:ℝ)‖ ≤ 1/(2*A) * ‖(P.card:ℝ)^2‖ at hz
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hz
  have hq : (Audit104.Counting.unitCircleCount P : ℝ) ≤ (Audit104.Counting.maxUnitCircleCount P.card : ℝ) := by exact_mod_cast attained_le_max P
  have hp2' : (P.card : ℝ) ≤ C * ((N+1:ℕ):ℝ) := by exact_mod_cast hp2
  have hp3' : (((N+1:ℕ):ℝ))^2 ≤ D * (Audit104.Counting.unitCircleCount P : ℝ) := by exact_mod_cast hp3
  have hsq : (P.card:ℝ)^2 ≤ (C * ((N+1:ℕ):ℝ))^2 := by gcongr
  have h' : (((N+1:ℕ):ℝ))^2 ≤ D * ((1/(2*A)) * ((C:ℝ) * ((N+1:ℕ):ℝ))^2) := by
    apply hp3'.trans; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact hq.trans (hz.trans (mul_le_mul_of_nonneg_left hsq (by positivity)))
  have he : (D : ℝ) * (1 / (2*A) * ((C:ℝ) * ((N+1:ℕ):ℝ)) ^ 2) = (((N+1:ℕ):ℝ))^2/2 := by
    dsimp [A]; field_simp
  rw [he] at h'; nlinarith [show 0 < (((N+1:ℕ):ℝ))^2 by positivity]
end Audit104

open scoped EuclideanGeometry BigOperators
open EuclideanGeometry
namespace Lo104
noncomputable section

def x (m i : ℕ) : ℝ := (2:ℝ)^i / (2:ℝ)^m
def v (m i : ℕ) : ℝ² := !₂[x m i, Real.sqrt (1-(x m i)^2)]
lemma norm_v {m i : ℕ} (hi : i < m) : ‖v m i‖ = 1 := by
  have h : 0 ≤ x m i := by dsimp [x]; positivity
  have h' : x m i ≤ 1 := by simp only [x, div_le_one (by positivity : (0:ℝ)<2^m)]; exact pow_le_pow_right₀ (by norm_num) hi.le
  have h'' : 0 ≤ 1-(x m i)^2 := by nlinarith [mul_nonneg h (sub_nonneg.mpr h'),sq_nonneg (1-x m i)]
  have hv := EuclideanSpace.real_norm_sq_eq (v m i)
  simp only [Fin.sum_univ_two] at hv
  change ‖v m i‖^2 = (x m i)^2 + (Real.sqrt (1-(x m i)^2))^2 at hv
  rw [Real.sq_sqrt h''] at hv
  nlinarith [norm_nonneg (v m i)]
def vsum (m : ℕ) (s : Finset ℕ) : ℝ² := ∑ i ∈ s, v m i
lemma vsum_zeroCoord (m : ℕ) (s : Finset ℕ) : vsum m s 0 = (∑ i ∈ s, (2:ℕ)^i : ℕ) / (2:ℝ)^m := by
  change ((∑ i ∈ s, v m i).ofLp 0) = _
  rw [WithLp.ofLp_sum]; simp only [Finset.sum_apply]
  change (∑ i ∈ s, (2:ℝ)^i / (2:ℝ)^m) = _
  simp [Finset.sum_div]
lemma vsum_inj (m : ℕ) : Function.Injective (vsum m) := by
  intro a b h
  have h':= congrArg (fun v : ℝ² => v 0) h
  change vsum m a 0 = vsum m b 0 at h'
  rw [vsum_zeroCoord,vsum_zeroCoord, div_left_inj' (by positivity)] at h'
  have hs : ∑ i ∈ a, (2:ℕ)^i = ∑ i ∈ b, (2:ℕ)^i := Nat.cast_injective (R := ℝ) h'
  simpa using congrArg (fun z : ℕ => z.bitIndices.toFinset) hs

def P (m : ℕ) : Finset ℝ² := by classical exact ((Finset.range m).powersetCard 2).image (vsum m)
def C (m : ℕ) (s : Finset ℕ) : Sphere ℝ² := ⟨vsum m s,1⟩
lemma card_P (m : ℕ) : (P m).card = m.choose 2 := by
  classical
  simp [P, Finset.card_image_of_injective _ (vsum_inj m)]
lemma C_inj (m : ℕ) : Function.Injective (C m) := fun _ _ h => vsum_inj m (congrArg Sphere.center h)
lemma C_inc (m : ℕ) {s : Finset ℕ} (hs : s ∈ (Finset.range m).powersetCard 3) : (C m s).radius = 1 ∧ 3 ≤ {p ∈ ((P m):Set ℝ²) | p ∈ C m s}.ncard := by
  classical
  obtain ⟨hs',hs3⟩ := Finset.mem_powersetCard.mp hs
  constructor
  · rfl
  let f := fun i => vsum m (s.erase i)
  have hf : Set.InjOn f s := (vsum_inj m).comp_injOn s.erase_injOn
  have hf' : (s.image f).card = 3 := (Finset.card_image_iff.mpr hf).trans hs3
  rw [← hf', ← Set.ncard_coe_finset (s.image f)]
  refine Set.ncard_le_ncard ?_ ((P m).finite_toSet.sep _)
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  have hmem : s.erase i ∈ (Finset.range m).powersetCard 2 := Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hs', by simp [Finset.card_erase_of_mem hi, hs3]⟩
  refine ⟨Finset.mem_image_of_mem _ hmem, ?_⟩
  change dist (vsum m (s.erase i)) (vsum m s) = 1
  have he : vsum m (s.erase i) + v m i = vsum m s := Finset.sum_erase_add _ _ hi
  rw [← he, dist_eq_norm]; simpa using norm_v (Finset.mem_range.mp (hs' hi))
end
end Lo104


namespace Lo104
theorem lower (m : ℕ) : m.choose 3 ≤ Audit104.Counting.maxUnitCircleCount (m.choose 2) := by
  classical
  have h := Set.ncard_le_ncard_of_injOn (s := (↑((Finset.range m).powersetCard 3) : Set (Finset ℕ))) (t := Audit104.rich (P m) 3) (C m) (fun _ hs => C_inc m hs) (C_inj m).injOn (Audit104.rich_finite _ _ (le_refl _))
  have h' : m.choose 3 ≤ Audit104.Counting.unitCircleCount (P m) := by
    change m.choose 3 ≤ (Audit104.rich (P m) 3).ncard
    simpa only [Set.ncard_coe_finset, Finset.card_powersetCard,Finset.card_range] using h
  rw [← card_P m]; exact h'.trans (Audit104.attained_le_max _)
end Lo104

namespace Audit104
/-- Uniform subquadratic growth, stated entirely in the naturals. -/
def Sparse (f : Finset ℝ² → ℕ) : Prop := ∀ b : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card → b * f P ≤ P.card ^ 2
lemma exact_le (P : Finset ℝ²) : (exactSet P).card ≤ Audit104.Counting.unitCircleCount P := by
  classical
  change _ ≤ (rich P 3).ncard
  simpa [exactSet, ← Set.ncard_eq_toFinset_card] using
    (Finset.card_filter_le (rich_finite P 3 (le_refl _)).toFinset (fun s => (pts P s).card = 3))
lemma count_le_sq (P : Finset ℝ²) : Audit104.Counting.unitCircleCount P ≤ P.card^2 := by
  change (rich P 3).ncard ≤ _
  have h := (rich_pair_bound P 3 (le_refl _)).trans (Nat.mul_le_mul_right 2 (Nat.choose_le_pow _ _))
  norm_num [Nat.choose] at h; omega
lemma sparse_iff_full : Sparse Audit104.Counting.unitCircleCount ↔ Audit104.Counting.Subquadratic := by
  rw [Counting.Subquadratic, Asymptotics.isLittleO_iff_nat_mul_le]
  constructor
  · intro H b
    obtain ⟨N,hN⟩ := H b
    apply Filter.eventually_atTop.mpr; use N
    intro n hn
    change (b:ℝ) * ‖(Audit104.Counting.maxUnitCircleCount n:ℝ)‖ ≤ ‖(n:ℝ)^2‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hb : b = 0
    · simp [hb]
    have hb' : 0 < b := Nat.pos_of_ne_zero hb
    have hs : Audit104.Counting.maxUnitCircleCount n ≤ n^2/b := by
      apply csSup_le'; rintro _ ⟨P,hP,rfl⟩
      rw [← hP] at hn ⊢
      exact (Nat.le_div_iff_mul_le hb').mpr (by simpa only [Nat.mul_comm] using hN P hn)
    have hs' := (Nat.le_div_iff_mul_le hb').mp hs
    rw [Nat.mul_comm] at hs'; exact_mod_cast hs'
  · intro H b
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (H b)
    use N; intro P hp
    have h := hN P.card hp
    change (b:ℝ) * ‖(Audit104.Counting.maxUnitCircleCount P.card:ℝ)‖ ≤ ‖(P.card:ℝ)^2‖ at h
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at h
    have h' : b * Audit104.Counting.maxUnitCircleCount P.card ≤ P.card^2 := by exact_mod_cast h
    exact (Nat.mul_le_mul_left b (attained_le_max _)).trans h'
lemma sparse_of_exact (H : Sparse (fun P => (exactSet P).card)) : Sparse Audit104.Counting.unitCircleCount := by
  intro b
  by_cases hb : b=0
  · simp [hb]
  let k := 4*b+3
  let a := (2*b)*2^k
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N,hN⟩ := H a
  use max k (a*N^2)
  intro P hP
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hkn : k ≤ P.card := (le_max_left _ _).trans hP
  have hp2 : P.card ≤ P.card^2 := by nlinarith only [Nat.mul_le_mul_left P.card (by omega : 1 ≤ P.card)]
  let B := P.card^2 / a
  have hB (Q : Finset ℝ²) (hQ : Q ⊆ P) : (exactSet Q).card ≤ B := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_comm]
    by_cases hQN : N ≤ Q.card
    · exact (hN Q hQN).trans (Nat.pow_le_pow_left (Finset.card_le_card hQ) 2)
    · have h' : (exactSet Q).card ≤ N^2 := ((exact_le Q).trans (count_le_sq Q)).trans (Nat.pow_le_pow_left (by omega) 2)
      exact (Nat.mul_le_mul_left a h').trans (((le_max_right _ _).trans hP).trans hp2)
  let T := (rich P (k+1)).ncard
  have hT : 4*b ≤ (k+1).choose 2 := by
    rw [show (k+1).choose 2 = k.choose 1 + k.choose 2 from Nat.choose_succ_succ _ _, Nat.choose_one_right]
    dsimp [k]; omega
  have hhigh : T*(4*b) ≤ P.card^2*2 := ((Nat.mul_le_mul_left T hT).trans (rich_pair_bound P (k+1) (by omega))).trans (Nat.mul_le_mul_right 2 (Nat.choose_le_pow _ _))
  have hlow : B*((2*b)*2^k) ≤ P.card^2 := Nat.div_mul_le_self _ _
  have htot : b*Audit104.Counting.unitCircleCount P ≤ b*(T + 2^k*B) := Nat.mul_le_mul_left b (thinning P k B hk hkn hB)
  nlinarith only [htot,hhigh,hlow]
/-- The general conjecture is equivalent to a uniform estimate for circles containing exactly three points. -/
theorem exact_iff_problem : Sparse (fun P => (exactSet P).card) ↔ Audit104.Counting.Subquadratic := by
  refine ⟨fun h => sparse_iff_full.mp (sparse_of_exact h), ?_⟩
  intro h b
  obtain ⟨N,hN⟩ := sparse_iff_full.mpr h b
  exact ⟨N, fun P hp => (Nat.mul_le_mul_left b (exact_le _)).trans (hN P hp)⟩
end Audit104

namespace Audit104
/-- Bound degeneracy of a parametrized collection of rich circles by bounding its fibers.
For an additive grid, take `G = univ : Finset (Fin m × Fin m)`. -/
lemma witness_count {ι : Type*} (G : Finset ι) (P : Finset ℝ²) (g : ι → Sphere ℝ²) (D : ℕ)
    (hg : ∀ a ∈ G, g a ∈ rich P 3) (hf : ∀ s, {a ∈ (G : Set ι) | g a = s}.ncard ≤ D) :
    G.card ≤ Audit104.Counting.unitCircleCount P * D := by
  classical
  let S := (rich_finite P 3 (le_refl _)).toFinset
  let r (a : ι) (s : Sphere ℝ²) := g a = s
  have abv (a : ι) (ha : a ∈ G) : 1 ≤ (S.bipartiteAbove r a).card := by
    apply Finset.card_pos.mpr
    exact ⟨g a,(Finset.mem_bipartiteAbove r).mpr ⟨(rich_finite P 3 (le_refl _)).mem_toFinset.mpr (hg a ha),rfl⟩⟩
  have blw (s : Sphere ℝ²) (_ : s ∈ S) : (G.bipartiteBelow r s).card ≤ D := by
    rw [← Set.ncard_coe_finset,Finset.coe_bipartiteBelow]; exact hf s
  have h := Finset.card_mul_le_card_mul r abv blw
  change G.card ≤ (rich P 3).ncard * D
  simpa [S, ← Set.ncard_eq_toFinset_card] using h
end Audit104

namespace Audit104
/-- A coordinate version of the unit circumradius test (translate the first point to the origin).
The nonzero determinant hypothesis excludes repeated or collinear vertices. -/
theorem circumradius_test (u v w z : ℝ) (hd : u*z - v*w ≠ 0) :
    (∃ X Y : ℝ, X^2 + Y^2 = 1 ∧ (X-u)^2+(Y-v)^2 = 1 ∧ (X-w)^2+(Y-z)^2 = 1) ↔
    (u^2+v^2)*(w^2+z^2)*((u-w)^2+(v-z)^2) = 4*(u*z-v*w)^2 := by
  let A := u^2+v^2
  let B := w^2+z^2
  let D := u*z-v*w
  let U := A*z-B*v
  let V := B*u-A*w
  have hD : D ≠ 0 := hd
  have DD : (2*D) ≠ 0 := mul_ne_zero (by norm_num) hd
  have normUV : U^2+V^2 = A*B*((u-w)^2+(v-z)^2) := by dsimp [U,V,A,B]; ring
  have dot1 : u*U+v*V = A*D := by dsimp [U,V,D]; ring
  have dot2 : w*U+z*V = B*D := by dsimp [U,V,D]; ring
  change _ ↔ A*B*((u-w)^2+(v-z)^2) = 4*D^2
  rw [← normUV]
  constructor
  · rintro ⟨X,Y,h1,h2,h3⟩
    have hu : 2*(u*X+v*Y) = A := by dsimp [A]; linarith only [h1,h2]
    have hw : 2*(w*X+z*Y) = B := by dsimp [B]; linarith only [h1,h3]
    have hU : 2*D*X = U := by dsimp [U,D]; linear_combination z*hu-v*hw
    have hV : 2*D*Y = V := by dsimp [V,D]; linear_combination u*hw-w*hu
    rw [← hU,← hV]; linear_combination 4*D^2*h1
  · intro h
    let X := U/(2*D)
    let Y := V/(2*D)
    have hX : 2*D*X = U := by dsimp [X]; field_simp [hD]
    have hY : 2*D*Y = V := by dsimp [Y]; field_simp [hD]
    have hn : X^2+Y^2 = 1 := by dsimp [X,Y]; field_simp [hD]; linarith only [h]
    have h1 : 2*(u*X+v*Y) = A := by
      apply mul_right_cancel₀ (show D ≠ 0 from hd)
      linear_combination u*hX + v*hY + dot1
    have h2 : 2*(w*X+z*Y) = B := by
      apply mul_right_cancel₀ (show D ≠ 0 from hd)
      linear_combination w*hX + z*hY + dot2
    refine ⟨X,Y,hn,?_,?_⟩
    · dsimp [A] at h1; linarith only [hn,h1]
    · dsimp [B] at h2; linarith only [hn,h2]
end Audit104

namespace Audit104
/-- The explicit quadratic pair-counting upper bound on the maximum itself. -/
theorem max_pair_bound (n : ℕ) : Audit104.Counting.maxUnitCircleCount n ≤ n.choose 2 * 2 / 3 := by
  apply csSup_le'
  rintro _ ⟨P, hP, rfl⟩
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2
  rw [← hP]
  exact rich_pair_bound P 3 (by decide)
end Audit104

