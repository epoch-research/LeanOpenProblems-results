import Submission.Wire

/-!
# No triangle of connected interfaces

At a common center of three pairwise links, two links block the same side
of the unit circle at almost every angle. Thus the two remaining colors
label the patches of the circle. A label boundary persists at successive
vertices of a regular hexagon. At one of those vertices the blocking holds,
but two neighboring patches of opposite labels can force both remaining
colors to be absent on that side.
-/

open Set Filter Topology
noncomputable section
namespace HN
namespace Tri

variable {S : Cover} {x : ℂ} {a b c d e : C}

/-- At most `n` exceptional angles on each closed semicircle. -/
private def Mostly (n : ℕ) (Q : ℝ → Prop) : Prop :=
  ∀ t : ℝ, ∃ E : Set ℝ, E.Finite ∧ E.ncard ≤ n ∧ ∀ u ∈ Icc t (t+3), u ∉ E → Q u

/-- Two different zeros of a wire's wave in a closed semicircle must be
antipodal, and at least one of those two angles has a hit. -/
private lemma mostly_good (W : Wire S x a b) : Mostly 1 W.Good := by
  intro t
  let E := {u | u ∈ Icc t (t+3) ∧ ¬ W.Good u}
  have zero {u : ℝ} (hu : u ∈ E) : ∃ n : ℤ, u = W.phase + n * 3 :=
    wave_eq_zero.mp (by_contra fun hn => hu.2 (W.good hn))
  have clash {u v : ℝ} (hu : u ∈ E) (hv : v ∈ E) (h : u < v) : False := by
    obtain ⟨m,hm⟩ := zero hu
    obtain ⟨n,hn⟩ := zero hv
    have hmn : m < n := by exact_mod_cast (show (m : ℝ) < n by linarith)
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt hmn
    have he : v = u+3 := by linarith [hu.1.1,hv.1.2]
    rcases W.hit_flip u with hit | hit
    · exact hu.2 ⟨_,hit⟩
    · rw [← he] at hit
      exact hv.2 ⟨_,hit⟩
  have hs : E.Subsingleton := fun _ hu _ hv =>
    le_antisymm (le_of_not_gt (clash hv hu)) (le_of_not_gt (clash hu hv))
  exact ⟨E,hs.finite,(ncard_le_one hs.finite).mpr hs,
    fun u hu h => by_contra fun hn => h ⟨hu,hn⟩⟩

private def family (d e : C) : Set (Set C) := {A | d ∈ A ∨ e ∈ A}

private def OneSide (S : Cover) (x : ℂ) (F : Set (Set C)) (t : ℝ) : Prop :=
  ∃ k, ∀ᶠ z in 𝓝 (rim x t), Side k z x → pal S z ∈ F

private lemma majority (u v w : Bool) :
    ∃ k, (u = k ∨ w = k) ∧ (u = k ∨ v = k) ∧ (v = k ∨ w = k) := by
  cases u <;> cases v <;> cases w <;> decide

/-- On the majority side all three colors incident to the links are excluded. -/
private lemma block (P : Paint S) (out : ∀ i, i ∉ ({a,b,c} : Set C) ↔ i = d ∨ i = e)
    {W₁ : Wire S x a b} {W₂ : Wire S x b c} {W₃ : Wire S x c a} {t : ℝ}
    (h₁ : W₁.Good t) (h₂ : W₂.Good t) (h₃ : W₃.Good t) :
    OneSide S x (family d e) t := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  obtain ⟨w,hw⟩ := h₃
  obtain ⟨k,ha,hb,hc⟩ := majority u v w
  refine ⟨k,?_⟩
  filter_upwards [W₁.block P hu,W₂.block P hv,W₃.block P hw] with z h₁ h₂ h₃ hk
  obtain ⟨i,hi⟩ := P.covers z
  have hn : i ∉ ({a,b,c} : Set C) := by
    simp only [mem_insert_iff,mem_singleton_iff]
    grind
  rcases (out i).mp hn with rfl | rfl
  · exact Or.inl hi
  · exact Or.inr hi

private lemma mostly_block (P : Paint S) (out : ∀ i, i ∉ ({a,b,c} : Set C) ↔ i = d ∨ i = e)
    (W₁ : Wire S x a b) (W₂ : Wire S x b c) (W₃ : Wire S x c a) :
    Mostly 3 (OneSide S x (family d e)) := by
  intro t
  obtain ⟨E₁,f₁,n₁,h₁⟩ := mostly_good W₁ t
  obtain ⟨E₂,f₂,n₂,h₂⟩ := mostly_good W₂ t
  obtain ⟨E₃,f₃,n₃,h₃⟩ := mostly_good W₃ t
  refine ⟨E₁ ∪ E₂ ∪ E₃,(f₁.union f₂).union f₃,?_,?_⟩
  · exact (ncard_union_le _ _).trans (Nat.add_le_add
      ((ncard_union_le _ _).trans (Nat.add_le_add n₁ n₂)) n₃)
  · intro u hu hn
    simp only [mem_union,not_or] at hn
    exact block P out (h₁ u hu hn.1.1) (h₂ u hu hn.1.2) (h₃ u hu hn.2)

/-- Constancy on a patch lets us avoid the exceptional directions before
approaching the circle from the blocked side. -/
private lemma center (P : Paint S) (h : Mostly 3 (OneSide S x (family d e))) :
    x ∈ Bin.centers S (family d e) := by
  intro t ht
  obtain ⟨E,hE,_,hgood⟩ := h (t-1)
  have hn : ∀ᶠ u in 𝓝 t, u ∈ Icc (t-1) (t-1+3) := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨u,hu,hi,he⟩ := (hE.countable.dense_compl ℝ).inter_nhds_nonempty (hn.and ht)
  obtain ⟨k,hk⟩ := hgood u hi hu
  obtain ⟨z,hz,hp,hsub⟩ := ((freq_side k (dist_rim x u)).and_eventually
    (hk.and (P.shrink (rim x u)))).exists
  rw [← he]
  exact Or.imp (fun h => hsub h) (fun h => hsub h) (hp hz)

private lemma compatible (d e : C) : ∃ f, Bin.Compatible (family d e) f := by
  classical
  refine ⟨fun A => decide (d ∈ A),?_⟩
  intro A B hA hB hd
  rcases hA with ha | ha
  · simp [ha,disjoint_left.mp hd ha]
  · have hb := Or.resolve_right hB (disjoint_left.mp hd ha)
    simp [hb,disjoint_left.mp hd.symm hb]

/-- Move the second turn just past or just before `t+2`. Since the center
`x` is at `t+3` on the circle about `rim x t`, this puts the sum of the two
turns on the prescribed side of the original circle. -/
private lemma patch_side (P : Paint S) (x : ℂ) (t : ℝ) (k : Bool)
    {R : ℝ → Prop} (h : ∀ᶠ r in 𝓝 (t+2), R r) :
    ∃ r, Patch S x r ∧ Side k (rim (rim x t) r) x ∧ R r := by
  have he : rim (rim x t) (t+3) = x := by simp [rim]
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  cases k
  · obtain ⟨r,pr,hr,hr'⟩ := (P.patch_dense x).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (max_lt hl (show t+1 < t+2 by linarith)))
    obtain ⟨hlr,hr₁⟩ := max_lt_iff.mp hr
    refine ⟨r,pr,?_,hsub ⟨hlr,hr'.trans hu⟩⟩
    have hd := dist_rim_gt (x := rim x t) (s := r) (t := t+3)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
    rwa [he] at hd
  · obtain ⟨r,pr,hr,hr'⟩ := (P.patch_dense x).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_min hu (show t+2 < t+3 by linarith)))
    obtain ⟨hru,hr₃⟩ := lt_min_iff.mp hr'
    refine ⟨r,pr,?_,hsub ⟨hl.trans hr,hru⟩⟩
    have hd := dist_rim_lt (x := rim x t) (s := r) (t := t+3)
      (by rw [abs_lt]; constructor <;> linarith)
    rwa [he] at hd

variable {F : Set (Set C)} {f : Set C → Bool}

/-- A label boundary at `t` is incompatible with a one-sided restriction
to the family at `t+1`. Pick a patch at `r` near `t+2` giving the desired
side, then a patch at `s` even closer to `t` with the opposite label. Their
common unit neighbor cannot have a label different from both. -/
private lemma no_next (P : Paint S) (hf : Bin.Compatible F f) (hx : x ∈ Bin.centers S F)
    {t : ℝ} (ht : Bin.Boundary S f x t) (h : OneSide S x F (t+1)) : False := by
  obtain ⟨k,hk⟩ := h
  have hv : ∀ᶠ z in 𝓝 (rim x (t+1)), dist z x ∈ Ioo 0 2 :=
    (isOpen_Ioo.preimage (show Continuous (fun z => dist z x) by fun_prop)).eventually_mem
      (by norm_num)
  have hn := eventually_eventually_nhds.mpr (hv.and hk)
  rw [← Bin.rim_step] at hn
  obtain ⟨r,pr,hr,hnr⟩ := patch_side P x t k
    ((continuous_rim (rim x t)).continuousAt.eventually hn)
  have hnear : ∀ᶠ z in 𝓝 (rim (rim x t) r), dist z x ∈ Ioo 0 2 ∧ pal S z ∈ F := by
    filter_upwards [hr.near,hnr] with z hz hz'
    exact ⟨hz'.1,hz'.2 hz⟩
  have hc : ContinuousAt (fun s => rim (rim x s) r) t := by unfold rim; fun_prop
  obtain ⟨s,⟨ps,ls⟩,⟨hp,hl⟩,hz⟩ :=
    ((mem_closure_iff_frequently.mp (ht (!(f (pal S (rim x r)))))).and_eventually
      (hc.eventually hnear)).exists
  have hd : dist (rim (rim x s) r) (rim x r) = 1 := by
    rw [show rim (rim x s) r = rim (rim x r) s from add_right_comm _ _ _,dist_rim]
  have h₁ := hf (hx s ps) hz (P.patch_disjoint ps (dist_rim _ _) hp hl)
  have h₂ := hf (hx r pr) hz (P.patch_disjoint pr hd hp hl)
  exact h₁ (ls.trans (Bool.eq_not_iff.mpr h₂.symm).symm)

/-- The successors of four consecutive boundary angles cannot all be
exceptional on a single closed semicircle. -/
private lemma impossible (P : Paint S) (hf : Bin.Compatible F f) (hx : x ∈ Bin.centers S F)
    (h : Mostly 3 (OneSide S x F)) : False := by
  obtain ⟨t,ht⟩ := Bin.exists_gap P hf hx
  obtain ⟨E,hE,hn,hgood⟩ := h (t+1)
  have bad {u : ℝ} (hu : Bin.Boundary S f x u) (hl : t ≤ u) (hr : u ≤ t+3) : u+1 ∈ E :=
    by_contra fun he => no_next P hf hx hu (hgood _ ⟨by linarith,by linarith⟩ he)
  have ht₁ := (Bin.boundary_step P hf hx _).mpr ht.1
  have ht₂ := (Bin.boundary_step P hf hx _).mpr ht₁
  have ht₃ := (Bin.boundary_step P hf hx _).mpr ht₂
  apply hn.not_gt
  apply (three_lt_ncard_iff hE).mpr
  refine ⟨_,_,_,_,bad ht.1 le_rfl ?_,bad ht₁ ?_ ?_,bad ht₂ ?_ ?_,bad ht₃ ?_ ?_,
    ?_,?_,?_,?_,?_,?_⟩ <;> linarith

end Tri

/-- Three distinct colors cannot be pairwise linked at the same point. -/
theorem no_triangle {S : Cover} (P : Paint S) (x : ℂ) (a b c : C)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (h1 : link S x a b) (h2 : link S x b c) (h3 : link S x c a) : False := by
  obtain ⟨d,e,_,hout⟩ := two_remaining ab bc ac
  have h := Tri.mostly_block P hout h1.wire h2.wire h3.wire
  obtain ⟨f,hf⟩ := Tri.compatible d e
  exact Tri.impossible P hf (Tri.center P h) h

end HN
