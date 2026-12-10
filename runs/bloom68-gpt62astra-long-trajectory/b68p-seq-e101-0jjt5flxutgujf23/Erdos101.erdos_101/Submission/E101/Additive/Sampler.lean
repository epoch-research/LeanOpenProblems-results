import Submission.E101.Additive.SamplerBox

/-! # The physical conclusion of the terminal sampler

A true pencil is the two-space of the *physical* vectors. Pair uniqueness
in an abstract graph cannot substitute for distinct true pencils. No rank
or cap condition is imposed on unmarked cells.
-/
noncomputable section
open Finset Submodule Module Matrix
open scoped Classical
namespace E101.Terminal.Sampler

abbrev Col := Fin 3 → ℝ

def pencil (w : Col × Col) := span ℝ (Set.range ![w.1,w.2])

/-- Exactly the physical rank information used by sampling. -/
structure TruePencils {t : ℝ} {k n : ℕ} (T : Table Col t k n) : Prop where
  rank_two : ∀ w ∈ T.cells, LinearIndependent ℝ ![w.1,w.2]
  distinct : (T.cells : Set (Col × Col)).InjOn pencil

private theorem independent_starts {t : ℝ} {k n : ℕ} {T : Table Col t k n} (H : TruePencils T)
    {B : Finset ℝ} {s u g : Col} (hg : g ≠ 0) (hm : 1 < (patch T B s u g).card) :
    LinearIndependent ℝ ![s,u,g] := by
  let P := span ℝ (Set.range ![s,u,g])
  by_contra bad
  have dim : finrank ℝ P ≤ 2 := by
    rw [linearIndependent_iff_card_le_finrank_span] at bad
    change ¬ Fintype.card (Fin 3) ≤ finrank ℝ P at bad
    simp only [Fintype.card_fin] at bad; omega
  have hs : s ∈ P := subset_span ⟨0,rfl⟩
  have hu : u ∈ P := subset_span ⟨1,rfl⟩
  have hd : g ∈ P := subset_span ⟨2,rfl⟩
  let loc (w : ℝ × ℝ) := (s+w.1 • g,u+w.2 • g)
  have same w (hw : w ∈ patch T B s u g) : pencil (loc w) = P := by
    apply eq_of_le_of_finrank_le
    · apply span_le.mpr (Set.range_subset_iff.mpr ?_)
      intro i; fin_cases i
      · exact P.add_mem hs (P.smul_mem _ hd)
      · exact P.add_mem hu (P.smul_mem _ hd)
    · unfold pencil; rw [finrank_span_eq_card (H.rank_two (loc w) (mem_patch.mp hw).2)]; exact dim
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hm
  have e : loc a = loc b := H.distinct (mem_patch.mp ha).2 (mem_patch.mp hb).2 ((same a ha).trans (same b hb).symm)
  exact ne (Prod.ext (smul_left_injective ℝ hg (add_left_cancel (congrArg Prod.fst e)))
    (smul_left_injective ℝ hg (add_left_cancel (congrArg Prod.snd e))))

/-- An actual frame, not a formal affine identification of the indices. -/
structure Frame (s u g : Col) where
  toPhysical : Col ≃ₗ[ℝ] Col
  read : ∀ p q z : ℝ, toPhysical ![p,q,z] = p • s + q • u + z • g

private def frameOf {s u g : Col} (li : LinearIndependent ℝ ![s,u,g]) : Frame s u g where
  toPhysical := LinearEquiv.ofInjectiveOfFinrankEq (Fintype.linearCombination ℝ ![s,u,g])
    (linearIndependent_iff_injective_fintypeLinearCombination.mp li) rfl
  read p q z := by
    change (∑ i : Fin 3, (![p,q,z] i) • (![s,u,g] i)) = _
    simp [Fin.sum_univ_succ,add_assoc]

/-- All four normal levels are read in *one* physical chart, on assigned cells. -/
theorem Frame.rows {t : ℝ} {k n : ℕ} {T : Table Col t k n} {B : Finset ℝ} {s u g : Col}
    (F : Frame s u g) {i j : ℝ} (h : (i,j) ∈ patch T B s u g) :
    let a := F.toPhysical ![1,0,i]; let b := F.toPhysical ![0,1,j]
    (a,b) ∈ T.cells ∧ F.toPhysical ![1,1,i+j] = a+b ∧ a+b ∈ T.C ∧
      F.toPhysical ![1,t,i+t*j] = a+t • b ∧ a+t • b ∈ T.D := by
  simp only [F.read,one_smul,zero_smul,add_zero,zero_add]
  have hc := (mem_patch.mp h).2
  exact ⟨hc,by rw [add_smul]; abel,(T.laws _ hc).1,by rw [add_smul,mul_smul,smul_add]; abel,(T.laws _ hc).2⟩

/-- The station covector `[x:y:-1]` after this physical change of basis. -/
def Frame.station {s u g : Col} (F : Frame s u g) (x y : ℝ) : Col →ₗ[ℝ] ℝ :=
  ((x • (LinearMap.proj 0 : Col →ₗ[ℝ] ℝ) + y • LinearMap.proj 1) - LinearMap.proj 2).comp
    F.toPhysical.symm.toLinearMap

theorem Frame.station_wire {s u g : Col} (F : Frame s u g) (x y p q z : ℝ) :
    F.station x y (F.toPhysical ![p,q,z]) = x*p+y*q-z := by simp [Frame.station]

/-- The four actual station equations, in the same affine chart. -/
theorem Frame.station_equations {s u g : Col} (F : Frame s u g) (x y i j t : ℝ) :
    (F.station x y (F.toPhysical ![1,0,i]) = 0 ↔ x=i) ∧
    (F.station x y (F.toPhysical ![0,1,j]) = 0 ↔ y=j) ∧
    (F.station x y (F.toPhysical ![1,1,i+j]) = 0 ↔ x+y=i+j) ∧
    (F.station x y (F.toPhysical ![1,t,i+t*j]) = 0 ↔ x+t*y=i+t*j) := by
  simp only [F.station_wire,mul_one,mul_zero,add_zero,zero_add,sub_eq_zero,mul_comm y t,and_self]

/-- **Terminal coefficient-box sampler.** Put `d=deg(minpoly t)`. For every
positive side `L`, crop size at least `cropSize k d L` gives an assigned
patch of scalar pairs of density at least `1/boxCost k d`. Its direction
is physically nonzero and the two offsets and direction form a frame.
For very small boxes one original row can already meet the density goal. -/
theorem normal_box {t : ℝ} (ht : t ≠ 0) (_alg : IsIntegral ℚ t) {k n : ℕ} (hk : 0 < k)
    (L : ℕ) (hL : 0 < L) (T : Table Col t k n) (H : TruePencils T)
    (large : cropSize k (minpoly ℚ t).natDegree L ≤ n) :
    let d := (minpoly ℚ t).natDegree
    ∃ s u g : Col, g ≠ 0 ∧ Nonempty (Frame s u g) ∧
      (L^d)^2 ≤ boxCost k d * (patch T (powerBox t d L) s u g).card := by
  let d := (minpoly ℚ t).natDegree
  let B := powerBox t d L
  obtain ⟨s,u,g,hg,mass⟩ := dense_box ht hk d L hL T large
  rw [powerBox_card] at mass
  by_cases two : 1 < (patch T B s u g).card
  · exact ⟨s,u,g,hg,⟨frameOf (independent_starts H hg two)⟩,mass⟩
  have small := mass.trans (Nat.mul_le_mul_left (boxCost k d) (Nat.le_of_not_gt two))
  have hn : 0 < n := (Nat.succ_pos _).trans_le large
  obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos hn hn).trans_le T.mass))
  obtain ⟨v,hv⟩ := exists_linearIndependent_snoc_of_lt_finrank (H.rank_two _ hab) (by simp [Col])
  have idv : Fin.snoc ![a,b] v = ![a,b,v] := by funext i; fin_cases i <;> rfl
  rw [idv] at hv
  have zero : (0 : ℝ) ∈ B := by
    refine mem_image.mpr ⟨fun _ => (⟨0,hL⟩ : Fin L),mem_univ _,?_⟩; simp [digit]
  have pos : 0 < (patch T B a b v).card := card_pos.mpr ⟨(0,0),mem_patch.mpr
    ⟨mk_mem_product zero zero,by simpa using hab⟩⟩
  exact ⟨a,b,v,hv.ne_zero 2,⟨frameOf hv⟩,small.trans (Nat.mul_le_mul_left _ pos)⟩

end E101.Terminal.Sampler
