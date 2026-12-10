import Submission.E97Interface

/-! Finite tensor product of the fill sites, together with all their one-coordinate centers. -/

namespace E97D
namespace ProductSites

variable {n : ℕ} {c : ℝ} {dst : Fin n → Fin 4 → Fin n}

abbrev Tuple (n : ℕ) := Fin 4 → Fin n × Fin 4
abbrev Word (n : ℕ) := Fin 4 → E97Label n

def filled (v : Tuple n) : Word n := fun j ↦ Sum.inr (v j)

def erased (v : Tuple n) (j : Fin 4) (i : Fin n) : Word n :=
  Function.update (filled v) j (anc i)

inductive Legal {n : ℕ} : Word n → Prop
  | fill (v : Tuple n) : Legal (filled v)
  | erase (v : Tuple n) (j : Fin 4) (i : Fin n) : Legal (erased v j i)

abbrev Site (n : ℕ) := {a : Word n // Legal a}

noncomputable def multiplier (c : ℝ) (w : Word n) : ℝ := by
  classical
  exact if ∃ j i, w j = anc i then -c else 1

private lemma multiplier_filled (v : Tuple n) : multiplier c (filled v) = 1 := by
  classical
  simp [multiplier, filled, anc]

private lemma multiplier_erased (v : Tuple n) (j : Fin 4) (i : Fin n) : multiplier c (erased v j i) = -c := by
  classical
  apply if_pos
  exact ⟨j, i, by simp [erased]⟩

private lemma multiplier_cases (w : Word n) : multiplier c w = 1 ∨ multiplier c w = -c := by
  classical
  unfold multiplier
  split_ifs <;> simp

noncomputable def pro (f : FourFactors n c dst) (w : Word n) : ℂ := ∏ j, (f.f j).z (w j)
noncomputable def off (f : FourFactors n c dst) (w : Word n) (j : Fin 4) : ℂ :=
  ∏ k ∈ Finset.univ.erase j, (f.f k).z (w k)
noncomputable def site (f : FourFactors n c dst) (w : Site n) : ℂ := (multiplier c w.1 : ℂ) * pro f w.1

private lemma pro_ne (f : FourFactors n c dst) (w : Word n) : pro f w ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ (f.f j).zne _)

private lemma off_ne (f : FourFactors n c dst) (w : Word n) (j : Fin 4) : off f w j ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun k _ ↦ (f.f k).zne _)

private lemma pro_split (f : FourFactors n c dst) (w : Word n) (j : Fin 4) :
    pro f w = (f.f j).z (w j) * off f w j :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

private lemma off_congr (f : FourFactors n c dst) (v w : Word n) (j : Fin 4)
    (h : ∀ k, k ≠ j → v k = w k) : off f v j = off f w j := by
  apply Finset.prod_congr rfl
  intro k hk
  rw [h k (Finset.ne_of_mem_erase hk)]

private lemma pro_erased (f : FourFactors n c dst) (v : Tuple n) (j : Fin 4) (i : Fin n) :
    pro f (erased v j i) = (f.f j).z (anc i) * off f (filled v) j := by
  rw [pro_split f _ j]
  simp only [erased, Function.update_self]
  rw [off_congr f _ (filled v) j fun k hk ↦ Function.update_of_ne hk ..]

private lemma pro_set (f : FourFactors n c dst) (v : Tuple n) (j : Fin 4) (i : Fin n) (s : Fin 4) :
    pro f (filled (Function.update v j (i,s))) =
      (f.f j).z (fil i s) * off f (filled v) j := by
  rw [pro_split f _ j]
  rw [off_congr f _ (filled v) j (by intro k hk; simp [filled, Function.update_of_ne hk])]
  simp [filled, fil]

private lemma filled_site (f : FourFactors n c dst) (v : Tuple n) :
    site f ⟨filled v, Legal.fill _⟩ = pro f (filled v) := by
  simp [site, multiplier_filled]

private lemma erased_site (f : FourFactors n c dst) (v : Tuple n) (j : Fin 4) (i : Fin n) :
    site f ⟨erased v j i, Legal.erase ..⟩ = - (c : ℂ) *
      ((f.f j).z (anc i) * off f (filled v) j) := by
  simp [site, multiplier_erased, pro_erased]

theorem site_ne (f : FourFactors n c dst) (hc : 0 < c) (w : Site n) : site f w ≠ 0 := by
  have hm : multiplier c w.1 ≠ 0 := by
    rcases multiplier_cases (c := c) w.1 with h|h
    · rw [h]; exact one_ne_zero
    · rw [h]; exact neg_ne_zero.mpr hc.ne'
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hm) (pro_ne f w.1)

theorem site_sep (f : FourFactors n c dst) (hc : 0 < c) (w v : Site n) (h : w ≠ v) :
    (site f v / site f w).re < 1 := by
  have h1 := f.support w.1 v.1 (fun eq ↦ h (Subtype.ext eq))
  have h0 := f.crosspos w.1 v.1
  change (pro f v.1 / pro f w.1).re < 1 at h1
  change 0 < (pro f v.1 / pro f w.1).re at h0
  have hc' : c ≠ 0 := ne_of_gt hc
  rw [site, site, mul_div_mul_comm, ← Complex.ofReal_div, Complex.re_ofReal_mul]
  rcases multiplier_cases (c := c) v.1 with v1|v1 <;>
    rcases multiplier_cases (c := c) w.1 with w1|w1 <;> rw [v1,w1]
  · simpa using h1
  · exact (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg one_pos (neg_neg_of_pos hc)) h0).trans zero_lt_one
  · exact (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hc) one_pos) h0).trans zero_lt_one
  · simpa [hc'] using h1

private def fromFill (v : Tuple n) (dst : Fin n → Fin 4 → Fin n) (k : Fin 4) : Site n :=
  ⟨erased v k (dst (v k).1 (v k).2), Legal.erase ..⟩

private def fromErase (v : Tuple n) (k : Fin 4) (i : Fin n) (s : Fin 4) : Site n :=
  ⟨filled (Function.update v k (i,s)), Legal.fill _⟩

private lemma fromFill_inj (v : Tuple n) : Function.Injective (fromFill v dst) := by
  intro j k h
  by_contra hne
  have e := congrFun (congrArg Subtype.val h) j
  change Function.update (filled v) j _ j = Function.update (filled v) k _ j at e
  simp [Function.update_of_ne hne, filled, anc] at e

private lemma fromErase_inj (v : Tuple n) (k : Fin 4) (i : Fin n) : Function.Injective (fromErase v k i) := by
  intro s t h
  have e := congrFun (congrArg Subtype.val h) k
  change Sum.inr (Function.update v k (i,s) k) = (Sum.inr (Function.update v k (i,t) k) : E97Label n) at e
  simpa using e

theorem site_witness (f : FourFactors n c dst) (hc : 0 < c) (w : Site n) :
    ∃ t : Fin 4 → Site n, Function.Injective t ∧ ∃ r : ℝ, 0 < r ∧
      ∀ s, ‖site f w - site f (t s)‖ = r := by
  rcases w with ⟨w,hw⟩
  cases hw with
  | fill v =>
    refine ⟨fromFill v dst, fromFill_inj v, (1+c) * ‖pro f (filled v)‖, ?_, ?_⟩
    · exact mul_pos (by linarith) (norm_pos_iff.mpr (pro_ne _ _))
    intro s
    change ‖site f ⟨filled v,_⟩ - site f ⟨erased v s _, _⟩‖ = _
    rw [filled_site, erased_site, pro_split f _ s]
    have eqn := (f.f s).inverse (v s).1 (v s).2
    change ‖(f.f s).z ((filled v) s) + (c:ℂ) * (f.f s).z (anc (dst (v s).1 (v s).2))‖ = _ at eqn
    have alg (a b d : ℂ) : a*d - -(c:ℂ)*(b*d) = (a+(c:ℂ)*b)*d := by ring
    rw [alg, norm_mul, eqn, norm_mul, mul_assoc]
    rfl
  | erase v j i =>
    refine ⟨fromErase v j i, fromErase_inj v j i, (f.f j).R i * ‖off f (filled v) j‖, ?_, ?_⟩
    · exact mul_pos ((f.f j).Rpos i) (norm_pos_iff.mpr (off_ne _ _ _))
    intro s
    change ‖site f ⟨erased v j i,_⟩ - site f ⟨filled (Function.update v j (i,s)), _⟩‖ = _
    rw [norm_sub_rev, filled_site, erased_site, pro_set]
    have alg (a b d : ℂ) : a*d - -(c:ℂ)*(b*d) = (a + (c:ℂ)*b)*d := by ring
    rw [alg, norm_mul, (f.f j).direct i s]

theorem site_nonempty (hn : 0 < n) : Nonempty (Site n) := by
  let v : Tuple n := fun _ ↦ (⟨0,hn⟩,0)
  exact ⟨⟨filled v, Legal.fill _⟩⟩

end ProductSites
end E97D
