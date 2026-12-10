import FormalConjecturesUtil

/-! Bounded overlap of two fat spatial partitions. The constants are not intended to be sharp.
Nearest-neighbour blocks enclose arbitrary finite clouds and require no general-position assumption.
-/
namespace Erdos1083.FatOverlay

open Set Metric Finset
open scoped BigOperators
noncomputable section
universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At bounded radius ratio there are boundedly many separated points in a ball, uniformly
under translations and dilations. -/
theorem packing (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (C : ℝ) : ∃ K : ℕ, ∀ {ι : Type v} (s : Finset ι) (p : ι → E) (a : E) (r : ℝ),
    0 < r → (∀ i ∈ s, dist (p i) a ≤ C * r) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → r ≤ dist (p i) (p j)) → s.card ≤ K := by
  classical
  obtain ⟨V, hv, hV⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : E) C).totallyBounded (1/2) (by norm_num)
  refine ⟨hv.toFinset.card, ?_⟩
  intro ι s p a r hr hdiam hsep
  let q (i : ι) : E := r⁻¹ • (p i - a)
  have hq (i) (hi : i ∈ s) : q i ∈ Metric.closedBall (0 : E) C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [q]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm_sub]
    calc
      r⁻¹ * dist (p i) a ≤ r⁻¹ * (C*r) := mul_le_mul_of_nonneg_left (hdiam _ hi) (by positivity)
      _ = C := by field_simp
  have hex (i : ι) (hi : i ∈ s) : ∃ v ∈ V, dist (q i) v < 1/2 := by
    obtain ⟨y,hy'⟩ := Set.mem_iUnion.mp (hV (hq i hi))
    obtain ⟨hy,hh⟩ := Set.mem_iUnion.mp hy'
    exact ⟨y, hy, hh⟩
  choose f hf using (fun i : s => hex i i.2)
  by_cases hs : s.Nonempty
  · let f' (i : ι) : E := if hi : i ∈ s then f ⟨i,hi⟩ else 0
    apply Finset.card_le_card_of_injOn f'
    · intro i hi
      change i ∈ s at hi
      change f' i ∈ hv.toFinset
      simp only [f', dif_pos hi, Set.Finite.mem_toFinset]
      exact (hf ⟨i,hi⟩).1
    · intro i hi j hj hf'
      simp only [Finset.mem_coe] at hi hj
      simp only [f', dif_pos hi, dif_pos hj] at hf'
      by_contra hij
      have hqdist : dist (q i) (q j) < 1 := by
        calc dist (q i) (q j) ≤ dist (q i) (f ⟨i,hi⟩) + dist (q j) (f ⟨i,hi⟩) :=
              dist_triangle_right ..
             _ < 1 := by
               have h₁ := (hf ⟨i,hi⟩).2
               have h₂ := (hf ⟨j,hj⟩).2
               rw [←hf'] at h₂
               linarith
      dsimp [q] at hqdist
      rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        dist_sub_right] at hqdist
      have := mul_le_mul_of_nonneg_left (hsep _ hi _ hj hij) (inv_nonneg.mpr hr.le)
      field_simp at this hqdist
      linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private def unitVec (v : E) : E := ‖v‖⁻¹ • v

private lemma norm_unitVec_le (v : E) : ‖unitVec v‖ ≤ 1 := by
  by_cases h : ‖v‖ = 0
  · simp [unitVec, h]
  · rw [unitVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ h]

private lemma smul_unitVec (v : E) : ‖v‖ • unitVec v = v := by
  by_cases h : v = 0
  · simp [h, unitVec]
  · rw [unitVec, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private lemma estimate (v w : E) (h : ‖w‖ ≤ ‖v‖) :
    ‖v - w‖ ≤ ‖v‖ - ‖w‖ + ‖w‖ * dist (unitVec v) (unitVec w) := by
  have he : v-w = (‖v‖-‖w‖) • unitVec v + ‖w‖ • (unitVec v-unitVec w) := by
    rw [sub_smul, smul_sub, smul_unitVec, smul_unitVec]; abel
  calc ‖v-w‖ = ‖(‖v‖-‖w‖) • unitVec v + ‖w‖ • (unitVec v-unitVec w)‖ := congrArg norm he
       _ ≤ ‖(‖v‖-‖w‖) • unitVec v‖ + ‖‖w‖ • (unitVec v-unitVec w)‖ := norm_add_le ..
       _ ≤ _ := by
         rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖w‖),
           Real.norm_of_nonneg (sub_nonneg.mpr h), dist_eq_norm_sub]
         gcongr
         exact (mul_le_mul_of_nonneg_left (norm_unitVec_le v) (sub_nonneg.mpr h)).trans_eq (mul_one _)

private lemma sep_unit_aux (v w : E) (R : ℝ) (_hrv : 2*R < ‖v‖) (hrw : 2*R < ‖w‖)
    (hwv : ‖w‖ ≤ ‖v‖) (hsep : ‖v‖ ≤ ‖v-w‖+R) : (1/2 : ℝ) ≤ dist (unitVec v) (unitVec w) := by
  by_contra! hn
  have h₁ := estimate v w hwv
  have h₂ := mul_le_mul_of_nonneg_left hn.le (norm_nonneg w)
  linarith

private lemma sep_unit (v w : E) (R : ℝ) (hrv : 2*R < ‖v‖) (hrw : 2*R < ‖w‖)
    (hsep : max ‖v‖ ‖w‖ ≤ ‖v-w‖+R) : (1/2 : ℝ) ≤ dist (unitVec v) (unitVec w) := by
  by_cases h : ‖w‖ ≤ ‖v‖
  · exact sep_unit_aux _ _ _ hrv hrw h ((le_max_left ..).trans hsep)
  · rw [dist_comm]
    apply sep_unit_aux _ _ _ hrw hrv (le_of_not_ge h)
    rw [norm_sub_rev]
    exact (le_max_right ..).trans hsep

/-- For pairwise separated centers, a ball meets O(1) balls of at least its own radius.
This only uses separation by the larger radius, not disjointness of the balls. -/
theorem larger_balls (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∃ K : ℕ, ∀ {ι : Type v} (s : Finset ι) (p : ι → E) (r : ι → ℝ) (a : E) (R : ℝ),
    0 < R → (∀ i ∈ s, R ≤ r i ∧ dist (p i) a ≤ R + r i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → max (r i) (r j) ≤ dist (p i) (p j)) → s.card ≤ K := by
  classical
  obtain ⟨K,pack⟩ := packing E 2
  refine ⟨K+K, ?_⟩
  intro ι s p r a R hR hs hd
  let near := s.filter fun i => dist (p i) a ≤ 2*R
  let far := s.filter fun i => ¬ dist (p i) a ≤ 2*R
  have hn : near.card ≤ K := by
    apply pack near p a R hR
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj hij
      have h := hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
      exact (hs i (Finset.mem_filter.mp hi).1).1.trans ((le_max_left ..).trans h)
  have hf : far.card ≤ K := by
    apply pack far (fun i => unitVec (p i - a)) 0 (1/2) (by norm_num)
    · intro i hi; rw [dist_zero_right]; norm_num; exact norm_unitVec_le _
    · intro i hi j hj hij
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_filter.mp hj
      apply sep_unit _ _ R
      · exact lt_of_not_ge (by rwa [← dist_eq_norm_sub])
      · exact lt_of_not_ge (by rwa [← dist_eq_norm_sub])
      · rw [←dist_eq_norm_sub, ←dist_eq_norm_sub, ←dist_eq_norm_sub, dist_sub_right]
        have hp := hd i hi₁ j hj₁ hij
        obtain ⟨_, hi'⟩ := hs i hi₁
        obtain ⟨_, hj'⟩ := hs j hj₁
        exact max_le (by linarith [le_max_left (r i) (r j)])
          (by linarith [le_max_right (r i) (r j)])
  simpa only [near, far, Finset.card_filter_add_card_filter_not] using add_le_add hn hf

/-- Trim a ball at its boundary to get precisely L nearest points, allowing ties. -/
private lemma nearest {X : Type*} [MetricSpace X] (S : Finset X) (a : X) (L : ℕ)
    (hL : 2 ≤ L) (hLS : L ≤ S.card) :
    ∃ W : Finset X, ∃ r : ℝ, W ⊆ S ∧ W.card = L ∧ 0 < r ∧
      (∀ b ∈ W, dist b a ≤ r) ∧ ∀ b ∈ S, dist b a < r → b ∈ W := by
  classical
  obtain ⟨W, hW, hm⟩ := Finset.exists_min_image (S.powersetCard L)
    (fun T => ∑ p ∈ T, dist p a) (Finset.powersetCard_nonempty.mpr hLS)
  obtain ⟨hWS,hcard⟩ := Finset.mem_powersetCard.mp hW
  have hw : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx,hmax⟩ := W.exists_max_image (fun p => dist p a) hw
  have hr : 0 < dist x a := by
    by_contra! hn
    have hle : W.card ≤ 1 := Finset.card_le_one.mpr fun b hb c hc => by
      have hb' : dist b a = 0 := le_antisymm ((hmax b hb).trans hn) dist_nonneg
      have hc' : dist c a = 0 := le_antisymm ((hmax c hc).trans hn) dist_nonneg
      exact (dist_eq_zero.mp hb').trans (dist_eq_zero.mp hc').symm
    omega
  refine ⟨W, dist x a, hWS, hcard, hr, hmax, ?_⟩
  intro b hb hba
  by_contra hn
  let T := insert b (W.erase x)
  have hbnot : b ∉ W.erase x := fun h => hn (Finset.mem_of_mem_erase h)
  have hT : T ∈ S.powersetCard L := by
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hb ((Finset.erase_subset ..).trans hWS), ?_⟩
    change (insert b (W.erase x)).card = L
    rw [Finset.card_insert_of_notMem hbnot, Finset.card_erase_of_mem hx]; omega
  have hsum := hm T hT
  rw [show T = insert b (W.erase x) from rfl, Finset.sum_insert hbnot,
    ← W.sum_erase_add (fun p => dist p a) hx] at hsum
  linarith

/-- Greedy covering by farthest-radius-first nearest-neighbour blocks. -/
private lemma cover_greedy {X : Type*} [MetricSpace X] (P : Finset X)
    (W : X → Finset X) (r : X → ℝ) (hr : ∀ a ∈ P, 0 < r a)
    (hnear : ∀ a ∈ P, ∀ b ∈ P, dist b a < r a → b ∈ W a) (S : Finset X) (hSP : S ⊆ P) :
    ∃ Q : Finset X, Q ⊆ S ∧ (∀ b ∈ S, ∃ a ∈ Q, b ∈ W a) ∧
      ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → max (r a) (r b) ≤ dist a b := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hs : S.Nonempty
  · obtain ⟨a,has,ham⟩ := S.exists_max_image r hs
    have hap := hSP has
    have hself : a ∈ W a := hnear a hap a hap (by simpa using hr a hap)
    let T := S \ W a
    have hT : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun he => by
      have ha : a ∈ T := he ▸ has
      exact (Finset.mem_sdiff.mp ha).2 hself⟩
    obtain ⟨Q,hQT,hcov,hsep⟩ := ih T hT (Finset.sdiff_subset.trans hSP)
    have hQS : Q ⊆ S := hQT.trans Finset.sdiff_subset
    refine ⟨insert a Q, Finset.insert_subset has hQS, ?_, ?_⟩
    · intro b hb
      by_cases h : b ∈ W a
      · exact ⟨a, Finset.mem_insert_self .., h⟩
      · obtain ⟨u, hu, hwu⟩ := hcov b (Finset.mem_sdiff.mpr ⟨hb,h⟩)
        exact ⟨u,Finset.mem_insert_of_mem hu,hwu⟩
    · have hax (b : X) (hb : b ∈ Q) : max (r a) (r b) ≤ dist a b := by
        rw [max_eq_left (ham _ (hQS hb)), dist_comm]
        exact le_of_not_gt fun h => (Finset.mem_sdiff.mp (hQT hb)).2 (hnear _ hap _ (hSP (hQS hb)) h)
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl|hiQ <;> rcases Finset.mem_insert.mp hj with rfl|hjQ
      · contradiction
      · exact hax _ hjQ
      · simpa only [max_comm (r i), dist_comm i] using hax _ hiQ
      · exact hsep _ hiQ _ hjQ hij
  · exact ⟨∅, by simp, by simp [Finset.not_nonempty_iff_eq_empty.mp hs], by simp⟩

/-- A nearest-neighbour partition remembers its centers and radii, making many different
source/target partitions usable with the same overlap constant. -/
structure Partition (P : Finset E) (L : ℕ) where
  centers : Finset E
  radius : E → ℝ
  owner : E → E
  centers_sub : centers ⊆ P
  owner_mem : ∀ p ∈ P, owner p ∈ centers
  radius_pos : ∀ c ∈ centers, 0 < radius c
  within : ∀ p ∈ P, dist p (owner p) ≤ radius (owner p)
  separated : ∀ c ∈ centers, ∀ c' ∈ centers, c ≠ c' →
    max (radius c) (radius c') ≤ dist c c'
  cell_card : by classical exact ∀ c ∈ centers, (P.filter (fun p => owner p = c)).card ≤ L

/-- O(n/L) cells of size at most L; no spatial spread or generic-position assumption.
The overlap of the resulting partitions is bounded by `partition_overlay` below. -/
theorem partitions (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∃ K : ℕ, ∀ (P : Finset E) (L : ℕ), 2 ≤ L → L ≤ P.card →
    ∃ A : Partition P L, A.centers.card * L ≤ K * P.card := by
  classical
  obtain ⟨K, area⟩ := larger_balls.{u,u} E
  refine ⟨K, ?_⟩
  intro P L hL hPL
  choose W r hw hc hr hfar hnear using fun a : E => nearest P a L hL hPL
  obtain ⟨Q,hQP,hcov,hsep⟩ := cover_greedy P W r (fun a _ => hr a) (fun a _ => hnear a) P Finset.Subset.rfl
  choose owner hQown hWown using fun p : P => hcov p p.2
  let o (p : E) := if hp : p ∈ P then owner ⟨p,hp⟩ else p
  have ho (p : E) (hp : p ∈ P) : o p = owner ⟨p,hp⟩ := dif_pos hp
  let A : Partition P L := {
    centers := Q
    radius := r
    owner := o
    centers_sub := hQP
    owner_mem := fun p hp => (ho _ hp) ▸ hQown _
    radius_pos := fun c _ => hr c
    within := fun p hp => (ho _ hp) ▸ hfar _ _ (hWown ⟨p,hp⟩)
    separated := hsep
    cell_card := by
      intro c _
      apply (Finset.card_le_card (t := W c) ?_).trans_eq (hc c)
      intro p hp
      obtain ⟨hpp,hpc⟩ := Finset.mem_filter.mp hp
      obtain rfl := hpc
      rw [ho p hpp]
      exact hWown ⟨p,hpp⟩ }
  refine ⟨A, ?_⟩
  change Q.card * L ≤ K * P.card
  have hsum : Q.card * L = ∑ b ∈ P, (Q.filter fun a => b ∈ W a).card := by
    calc
      _ = ∑ a ∈ Q, (P.filter fun b => b ∈ W a).card := by
        have hf (a : E) : (P.filter fun b => b ∈ W a) = W a := by
          ext b; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hw _ h,h⟩⟩
        simp [hf,hc]
      _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a b => b ∈ W a)
  rw [hsum]
  calc _ ≤ ∑ b ∈ P, K := Finset.sum_le_sum (fun b hb => ?_)
       _ = _ := by simp [Nat.mul_comm]
  let T := Q.filter fun a => b ∈ W a
  by_cases ht : T.Nonempty
  · obtain ⟨z,hz,hm⟩ := T.exists_min_image r ht
    apply area T id r b (r z) (hr _)
    · intro i hi
      obtain ⟨hiQ, hbw⟩ := Finset.mem_filter.mp hi
      obtain hfar' := hfar i b hbw
      simp only [id_eq, dist_comm i b]
      exact ⟨hm i hi, by linarith [hr z]⟩
    · intro i hi j hj hij
      exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
  · change T.card ≤ K
    simp [Finset.not_nonempty_iff_eq_empty.mp ht]

/-- Overlay cardinality is linear in the number of pieces, uniformly for every isometry.
`H` can be any collection of center-pairs with a matched point between the corresponding cells. -/
theorem partition_overlay (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∃ K : ℕ, ∀ {P P' : Finset E} {L L' : ℕ} (A : Partition P L) (B : Partition P' L')
      (g : E → E), Isometry g → ∀ H : Finset (E × E),
      (∀ h ∈ H, ∃ x ∈ P, g x ∈ P' ∧ A.owner x = h.1 ∧ B.owner (g x) = h.2) →
      H.card ≤ K * (A.centers.card + B.centers.card) := by
  classical
  obtain ⟨K, hK⟩ := larger_balls.{u,u} E
  refine ⟨K, ?_⟩
  intro P P' L L' A B g hg H hex
  have hbase {a b : E} (h : (a,b) ∈ H) : a ∈ A.centers ∧ b ∈ B.centers ∧
      dist (g a) b ≤ A.radius a + B.radius b := by
    obtain ⟨x,hx,hx',rfl,rfl⟩ := hex _ h
    refine ⟨A.owner_mem x hx,B.owner_mem _ hx', ?_⟩
    calc
      _ ≤ dist (g (A.owner x)) (g x) + dist (g x) (B.owner (g x)) := dist_triangle ..
      _ ≤ _ := by rw [hg.dist_eq, dist_comm (A.owner x)]; gcongr
                  · exact A.within _ hx
                  · exact B.within _ hx'
  let Left := H.filter fun p => A.radius p.1 ≤ B.radius p.2
  let Right := H.filter fun p => ¬ A.radius p.1 ≤ B.radius p.2
  have hL : Left.card ≤ A.centers.card * K := by
    rw [Finset.card_eq_sum_card_fiberwise (t := A.centers) (f := Prod.fst)
      (fun p hp => (hbase (Finset.mem_filter.mp hp).1).1)]
    calc
      _ ≤ ∑ _ ∈ A.centers, K := Finset.sum_le_sum (fun i hi => ?_)
      _ = _ := by simp
    let F := Left.filter fun p => p.1 = i
    have hF : Set.InjOn Prod.snd (F : Set (E × E)) := by
      rintro ⟨a,b⟩ hp ⟨a',b'⟩ hp' hb
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm) hb
    rw [← Finset.card_image_of_injOn hF]
    have hh (j : E) (hj : j ∈ F.image Prod.snd) : (i,j) ∈ H ∧ A.radius i ≤ B.radius j := by
      obtain ⟨⟨i',j⟩,hp,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hp',rfl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mp hp'
    apply hK (F.image Prod.snd) id B.radius (g i) (A.radius i) (A.radius_pos _ hi)
    · intro j hj
      obtain ⟨hp,hr⟩ := hh _ hj
      exact ⟨hr, (dist_comm j (g i)) ▸ (hbase hp).2.2⟩
    · intro j hj k hk hne
      exact B.separated _ (hbase (hh _ hj).1).2.1 _ (hbase (hh _ hk).1).2.1 hne
  have hR : Right.card ≤ B.centers.card * K := by
    rw [Finset.card_eq_sum_card_fiberwise (t := B.centers) (f := Prod.snd)
      (fun p hp => (hbase (Finset.mem_filter.mp hp).1).2.1)]
    calc
      _ ≤ ∑ _ ∈ B.centers, K := Finset.sum_le_sum (fun i hi => ?_)
      _ = _ := by simp
    let F := Right.filter fun p => p.2 = i
    have hF : Set.InjOn Prod.fst (F : Set (E × E)) := by
      rintro ⟨a,b⟩ hp ⟨a',b'⟩ hp' ha
      exact Prod.ext ha ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm)
    rw [← Finset.card_image_of_injOn hF]
    have hh (j : E) (hj : j ∈ F.image Prod.fst) : (j,i) ∈ H ∧ ¬ A.radius j ≤ B.radius i := by
      obtain ⟨⟨j,i'⟩,hp,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hp',rfl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mp hp'
    apply hK (F.image Prod.fst) g A.radius i (B.radius i) (B.radius_pos _ hi)
    · intro j hj
      obtain ⟨hp,hr⟩ := hh _ hj
      exact ⟨le_of_not_ge hr, (hbase hp).2.2.trans_eq (add_comm ..)⟩
    · intro j hj k hk hne
      rw [hg.dist_eq]
      exact A.separated _ (hbase (hh _ hj).1).1 _ (hbase (hh _ hk).1).1 hne
  have hsum : Left.card + Right.card = H.card := Finset.card_filter_add_card_filter_not ..
  rw [← hsum, Nat.mul_add, Nat.mul_comm K, Nat.mul_comm K]
  exact add_le_add hL hR

end
end Erdos1083.FatOverlay
